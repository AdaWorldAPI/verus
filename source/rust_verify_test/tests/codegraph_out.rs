#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

/// The data rows of a written file, split into fields.
fn rows(text: &Option<String>) -> Vec<Vec<String>> {
    let text = text.as_ref().expect("file written");
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| l.split('\t').map(str::to_owned).collect())
        .collect()
}

/// `(verdict, spec, mode)` of the row whose def path is `def_path`.
fn row<'a>(rows: &'a [Vec<String>], def_path: &str) -> (&'a str, &'a str, &'a str) {
    let r = rows.iter().find(|r| r[3] == def_path).unwrap_or_else(|| panic!("no row {def_path}"));
    (&r[0], &r[1], &r[2])
}

test_verify_one_file_with_options! {
    // One function per verdict, in one crate, so each verdict is shown both firing on its
    // own function and staying silent on the others.
    #[test] test_codegraph_out_verdicts ["--codegraph-out"] => verus_code! {
        mod m {
            use vstd::prelude::*;
            pub open spec fn double(x: int) -> int { 2 * x }
            pub proof fn proved(x: int) ensures double(x) == x + x {}
            pub proof fn no_spec() {}
            pub proof fn fails() ensures false {} // FAILS
            #[verifier::external_body]
            pub fn assumed(x: u8) -> (r: u8) ensures r == x { x }
        }
    } => Err(err) => {
        assert_one_fails(err.clone());
        let out = err.codegraph_output.expect("--codegraph-out output");
        let rows = rows(&out.proofs);
        assert_eq!(row(&rows, "m::proved"), ("VERIFIED", "SPEC", "proof"));
        assert_eq!(row(&rows, "m::no_spec"), ("VERIFIED", "NO_SPEC", "proof"));
        assert_eq!(row(&rows, "m::fails"), ("FAILED", "SPEC", "proof"));
        assert_eq!(row(&rows, "m::assumed"), ("ASSUMED", "SPEC", "exec"));
        // A spec function is a definition, not an obligation: no row.
        assert!(rows.iter().all(|r| r[3] != "m::double"));
        // Every row has the seven columns and a site inside the test's own directory.
        assert!(rows.iter().all(|r| r.len() == 7 && !r[4].starts_with('/') && r[4] != "-"));
        let files = self::rows(&out.files);
        let sites: std::collections::BTreeSet<&str> = rows.iter().map(|r| r[4].as_str()).collect();
        let digested: std::collections::BTreeSet<&str> = files.iter().map(|f| f[0].as_str()).collect();
        assert_eq!(sites, digested);
        assert!(files.iter().all(|f| f[1].len() == 16));
    }
}

test_verify_one_file_with_options! {
    // A failed `by(bit_vector)` assertion is reported without a counterexample model. The
    // function must still read FAILED, beside a passing bit-vector proof that reads VERIFIED.
    #[test] test_codegraph_out_bit_vector_failure ["--codegraph-out"] => verus_code! {
        mod m {
            use vstd::prelude::*;
            pub proof fn bv_holds(x: u8) ensures x & 0 == 0 {
                assert(x & 0 == 0) by (bit_vector);
            }
            pub proof fn bv_fails(x: u8) {
                assert(x & 1 == 0) by (bit_vector); // FAILS
            }
        }
    } => Err(err) => {
        assert_one_fails(err.clone());
        let rows = rows(&err.codegraph_output.expect("--codegraph-out output").proofs);
        assert_eq!(row(&rows, "m::bv_holds"), ("VERIFIED", "SPEC", "proof"));
        assert_eq!(row(&rows, "m::bv_fails").0, "FAILED");
    }
}

test_verify_one_file_with_options! {
    // The JSON function breakdown reads the same failure set.
    #[test] test_json_bit_vector_failure_is_not_success ["--output-json", "--time"] => verus_code! {
        mod m {
            use vstd::prelude::*;
            pub proof fn bv_fails(x: u8) {
                assert(x & 1 == 0) by (bit_vector); // FAILS
            }
        }
    } => Err(err) => {
        assert_one_fails(err.clone());
        let json = err.json_output.unwrap();
        let modules = json["times-ms"]["smt"]["smt-run-module-times"].as_array().unwrap();
        let entry = modules
            .iter()
            .flat_map(|m| m["function-breakdown"].as_array().unwrap().iter())
            .find(|e| e["function"] == "test_crate::m::bv_fails")
            .expect("bv_fails in the breakdown");
        assert_eq!(entry["success"], false);
    }
}

test_verify_one_file_with_options! {
    // Functions outside `--verify-only-module` were never sent to the prover.
    #[test] test_codegraph_out_unchecked ["--codegraph-out", "--verify-only-module good"] => verus_code! {
        mod good { pub proof fn ok() ensures true {} }
        mod bad { pub proof fn contradiction() ensures false {} }
    } => Ok(res) => {
        let rows = rows(&res.codegraph_output.expect("--codegraph-out output").proofs);
        assert_eq!(row(&rows, "good::ok").0, "VERIFIED");
        assert_eq!(row(&rows, "bad::contradiction").0, "UNCHECKED");
    }
}

/// rustc normalizes CRLF to LF before it computes positions. The emitted span must be an offset
/// into the original file, so it must still cover the function when every line ends in CRLF.
#[test]
fn test_codegraph_out_spans_are_original_offsets_under_crlf() {
    let code = verus_code! {
        mod m {
            use vstd::prelude::*;
            pub proof fn early() ensures true {}
            pub proof fn middle() ensures true {}
            pub proof fn crlf_late() ensures true {}
        }
    }
    .replace('\n', "\r\n");
    let res = verify_one_file(
        "test_codegraph_out_spans_are_original_offsets_under_crlf",
        code,
        &["--codegraph-out"],
    )
    .expect("verifies");
    let out = res.codegraph_output.expect("--codegraph-out output");
    let rows = rows(&out.proofs);
    let r = rows.iter().find(|r| r[3] == "m::crlf_late").expect("row");
    let (start, end): (usize, usize) = (r[5].parse().unwrap(), r[6].parse().unwrap());
    let text = std::str::from_utf8(&out.entry_source[start..end]).expect("utf-8 span");
    assert!(text.starts_with("pub proof fn crlf_late"), "span covers {text:?}");
    assert!(text.ends_with('}'), "span covers {text:?}");
}
