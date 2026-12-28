# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | Independent reader of the certificates serialized in the Lean library. | Section 7 | used by `compute.py` |
| `paper/certificates/check_base.py` | Check the stored base certificates for q = 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31 (Proposition 16). | not named in the text | not run for this page |
| `paper/certificates/check_witnesses.py` | Exhaustive witness search below the sharpened threshold P*(q) for q = 3, 5, 7, 11 and 13 (matching all five pure-kernel primes of Theorem 4). | not named in the text | not run for this page |
| `paper/certificates/check_witnesses_full.c` | Full-range witness search below the sharpened threshold P*(q), for one odd prime q per run. | not named in the text | not run for this page |
| `paper/certificates/run_witnesses_full.sh` | Full-range witness search of Proposition 16 below P*(q) for all ten values of q. | not named in the text | not run for this page |
| `paper/certificates/wq_base2.py` | Base certificate for W_q: positive words for r, 1/r (primes r <= y) and 1. | not named in the text | not run for this page |
| `paper/compute.py` | Reconstruct thresholds, witnesses, base identities and positivity bounds. | Section 7 | 22 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/replay_inputs/check_base.py` | Check the stored base certificates for q = 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31 (Proposition 16). | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Thm. 5: assuming (W) and the C-verified witness ranges of Prop. 16, W_q = T_q for q in {17, 19, 23, 29, 31} | Conditional Lean proof with an external certificate. Assuming (W), CaraianiSemigroup.theorem5_further_primes_of_witnesses unconditionally proves all five base certificates (y(17) = 89, y(19) = 79, y(23) = 229, y(29) = 503, y(31) = 599) in the Lean 4 pure kernel (baseCert_q17 to baseCert_q31, cross-checked by certificates/check_base.py) and reduces Conjectures 2.1-2.2 to five explicit sharpened witness-range hypotheses verified by the deterministic C search certificates/run_witnesses_full.sh (Proposition 16). | `paper/certificates/check_base.py`, not run for this page; `certificates/check_base.out` is what it printed in an earlier run (independent Python cross-check of all ten base certificates for Proposition 16 (all ten are also unconditionally proved in Lean 4))<br>`paper/certificates/run_witnesses_full.sh`, not run for this page; `certificates/check_witnesses_full.out` is what it printed in an earlier run (full-range sharpened C witness search for Theorem 5 and Proposition 16 (and cross-check of Theorem 4)) |
| Prop. 16: for q = 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, the base certificates stored with the paper pass their checker, and the odd primes below P^\*(q) other than q that lack a P-witness or an I-witness are exactly those of Table 1 | The full claim relies on a certificate. Checked by four programs in the paper folder, whose outputs are pinned by SHA-256: check_base.py (all ten base certificates), check_witnesses.py (Python search below P^\*(q) for q = 3, 5, 7, 11, 13), run_witnesses_full.sh (C search below P^\*(q) for all ten q) and certificate.py (an independent reader of the base certificates and witness trees serialized in the Lean sources). For q = 17, 19, 23, 29 and 31 the statement that no prime p with y(q) < p < P^\*(q) lacks a witness is not proved in Lean and rests on the C search alone. In Lean 4, baseCert_q3 to baseCert_q31 prove all ten base memberships in the pure kernel, and witnessRange_q3_sharp to witnessRange_q13_sharp prove that every prime p with y(q) < p < P^\*(q), p != q, has both witnesses for q <= 13. table1_q3 to table1_q13 prove the exception lists below P^\*(q), and table1_q17 to table1_q31 prove them up to y(q). The claim is counted by its programs. | `paper/certificates/check_base.py`, not run for this page; `certificates/check_base.out` is what it printed in an earlier run (independent Python cross-check of all ten base certificates for Proposition 16 (all ten are also unconditionally proved in Lean 4))<br>`paper/certificates/check_witnesses.py`, not run for this page; `certificates/check_witnesses.out` is what it printed in an earlier run (Python replay of the sharpened witness search below P^\*(q) for q = 3, 5, 7, 11 and 13)<br>`paper/certificates/run_witnesses_full.sh`, not run for this page; `certificates/check_witnesses_full.out` is what it printed in an earlier run (full-range sharpened C witness search for Theorem 5 and Proposition 16 (and cross-check of Theorem 4))<br>`paper/certificate.py` (independent reader that parses the Lean base certificates and witness trees from the .lean sources and rechecks them from the definitions of Section 1) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `certificates/check_base.out`, `certificates/check_witnesses.out`, `certificates/check_witnesses_full.out`.
They need Python 3 and numpy.
The programs in C need a C compiler.


A folder that the paper names is here inside `paper/`: `certificates/` is `paper/certificates/`.

To run the witness search of Proposition 16 again for all ten values of q, go to `paper/` and start `sh certificates/run_witnesses_full.sh`. It compiles `certificates/check_witnesses_full.c` and prints the ten lines of `certificates/check_witnesses_full.out`.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6175bc7c87564debdd61792839d946600b8cf07309014621cc38afa11235facc`; of this copy: `23359fcff9302106a0e3bfb448c89befb4b238de73c978be9407370313ed73c1`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
