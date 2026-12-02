//! `--codegraph-out <DIR>`: verdicts in the store format the lance-graph Codegraph reads.
//!
//! Two files are written, both tab-separated with a `#version` and a `#schema` line:
//!
//! - `<crate>.proofs.tsv`, one row per local `exec` and `proof` function, with columns
//!   `verdict spec mode def_path file start end`.
//!   - `verdict` is `FAILED` when any query for the function failed, `ASSUMED` for an
//!     `external_body` function (its spec is trusted, not proven), `VERIFIED` when queries were
//!     sent and none failed, and `UNCHECKED` when no query was sent (for example a function
//!     outside `--verify-function`).
//!   - `spec` is `SPEC` when the function states a `requires`, `ensures` or `returns` clause and
//!     `NO_SPEC` otherwise. A function without a spec verifies trivially, so `VERIFIED` says
//!     nothing about it beyond the absence of panics and overflow.
//!   - `def_path` is the path rustc prints for the function (`def_path_str`).
//!   - `file start end` is the function item's byte span, with the file relative to the current
//!     directory. A function outside the current directory, or without a real source file, gets
//!     `- - -`: an absolute path would make the same input produce different files on two
//!     machines.
//! - `<crate>.files.tsv`, columns `path fnv64`: the FNV-1a 64 digest of the bytes of every file a
//!   row names, so a reader can tell whether the source it holds is the source that was verified.
//!
//! `spec` functions get no row: they are definitions, not obligations.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Write;
use std::path::PathBuf;

use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, LOCAL_CRATE};
use rustc_span::{FileName, SourceFileHash};
use vir::ast::{Fun, Krate, Mode, Path};

/// One local exec or proof function, as collected on the rustc thread.
pub struct CodegraphFn {
    pub fun: Fun,
    pub mode: Mode,
    pub has_spec: bool,
    pub assumed: bool,
    pub def_path: String,
    pub site: Option<(String, u32, u32)>,
}

/// The local crate and its functions.
pub struct CodegraphCrate {
    pub dir: String,
    /// The directory every site path is relative to.
    pub root: PathBuf,
    pub krate: String,
    pub fns: Vec<CodegraphFn>,
    /// For every file a site names: rustc's hash of the bytes it compiled, taken before any
    /// normalization, so the output can be refused when the file on disk has changed since.
    pub sources: BTreeMap<String, SourceFileHash>,
}

pub(crate) fn collect<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_ids: &HashMap<Path, DefId>,
    krate: &Krate,
    dir: &str,
    root: Option<&str>,
) -> CodegraphCrate {
    let root = match root {
        Some(r) => std::path::absolute(r).ok(),
        None => std::env::current_dir().ok(),
    };
    let mut fns = Vec::new();
    let mut sources = BTreeMap::new();
    for function in krate.functions.iter() {
        let f = &function.x;
        if f.mode == Mode::Spec {
            continue;
        }
        let Some(def_id) = def_ids.get(&f.name.path) else { continue };
        let Some(local) = def_id.as_local() else { continue };
        let has_spec = !f.require.is_empty()
            || !f.ensure.0.is_empty()
            || !f.ensure.1.is_empty()
            || f.returns.is_some();
        fns.push(CodegraphFn {
            fun: f.name.clone(),
            mode: f.mode,
            has_spec,
            assumed: f.attrs.is_external_body,
            def_path: tcx.def_path_str(*def_id),
            site: site(tcx, tcx.source_span(local), root.as_deref(), &mut sources),
        });
    }
    CodegraphCrate {
        dir: dir.to_owned(),
        root: root.unwrap_or_default(),
        krate: tcx.crate_name(LOCAL_CRATE).to_string(),
        fns,
        sources,
    }
}

/// The item's file, relative to `root`, and its byte span in the original file. rustc's
/// positions refer to the source after it strips a BOM and turns CRLF into LF;
/// `original_relative_byte_pos` maps them back to offsets in the bytes on disk. The file's
/// source hash is recorded in `sources`.
fn site<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: rustc_span::Span,
    root: Option<&std::path::Path>,
    sources: &mut BTreeMap<String, SourceFileHash>,
) -> Option<(String, u32, u32)> {
    if span.is_dummy() {
        return None;
    }
    let sm = tcx.sess.source_map();
    let lo = sm.lookup_byte_offset(span.lo());
    let hi = sm.lookup_byte_offset(span.hi());
    if !std::sync::Arc::ptr_eq(&lo.sf, &hi.sf) {
        return None;
    }
    let FileName::Real(real) = &lo.sf.name else { return None };
    let path: PathBuf = real.local_path()?.to_path_buf();
    let path = std::path::absolute(&path).ok()?;
    let path = path.strip_prefix(root?).ok()?;
    let path = path.to_str()?.replace('\\', "/");
    let start = lo.sf.original_relative_byte_pos(span.lo()).0;
    let end = lo.sf.original_relative_byte_pos(span.hi()).0;
    sources.insert(path.clone(), lo.sf.src_hash);
    Some((path, start, end))
}

fn fnv1a(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// The `verdict` column of a function.
pub fn verdict(f: &CodegraphFn, fails: &HashSet<Fun>, checked: &HashSet<Fun>) -> &'static str {
    if fails.contains(&f.fun) {
        "FAILED"
    } else if f.assumed {
        "ASSUMED"
    } else if checked.contains(&f.fun) {
        "VERIFIED"
    } else {
        "UNCHECKED"
    }
}

/// Write `<crate>.proofs.tsv` and `<crate>.files.tsv` into the requested directory. Every file
/// a site names is read first and checked against the hash of the bytes rustc compiled; if any
/// has changed since, nothing is written, so a digest never vouches for code that was not
/// verified.
pub fn write(
    c: &CodegraphCrate,
    fails: &HashSet<Fun>,
    checked: &HashSet<Fun>,
) -> std::io::Result<()> {
    let mut digests = Vec::new();
    for (file, hash) in &c.sources {
        let bytes = std::fs::read(c.root.join(file))?;
        let unchanged = std::str::from_utf8(&bytes).is_ok_and(|s| hash.matches(s));
        if !unchanged {
            return Err(std::io::Error::other(format!(
                "{file} changed on disk after it was verified"
            )));
        }
        digests.push((file, fnv1a(&bytes)));
    }
    let dir = std::path::Path::new(&c.dir);
    std::fs::create_dir_all(dir)?;
    let mut rows: Vec<(&CodegraphFn, &'static str)> =
        c.fns.iter().map(|f| (f, verdict(f, fails, checked))).collect();
    rows.sort_by(|(a, _), (b, _)| (&a.site, &a.def_path).cmp(&(&b.site, &b.def_path)));

    let mut out = Vec::new();
    writeln!(out, "#version 1")?;
    writeln!(out, "#schema verdict\tspec\tmode\tdef_path\tfile\tstart\tend")?;
    for (f, verdict) in &rows {
        let spec = if f.has_spec { "SPEC" } else { "NO_SPEC" };
        let mode = match f.mode {
            Mode::Exec => "exec",
            Mode::Proof => "proof",
            Mode::Spec => continue,
        };
        let site = match &f.site {
            Some((file, start, end)) => format!("{file}\t{start}\t{end}"),
            None => "-\t-\t-".to_owned(),
        };
        writeln!(out, "{verdict}\t{spec}\t{mode}\t{}\t{site}", f.def_path)?;
    }
    std::fs::write(dir.join(format!("{}.proofs.tsv", c.krate)), out)?;

    let mut out = Vec::new();
    writeln!(out, "#version 1")?;
    writeln!(out, "#schema path\tfnv64")?;
    for (file, digest) in &digests {
        writeln!(out, "{file}\t{digest:016x}")?;
    }
    std::fs::write(dir.join(format!("{}.files.tsv", c.krate)), out)
}
