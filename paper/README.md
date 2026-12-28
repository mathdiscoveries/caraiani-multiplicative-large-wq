# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | Independent reader of the certificates serialized in the Lean library. | not named in the text | used by `compute.py` |
| `paper/certificates/check_base.py` | Check the stored base certificates for q = 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31 (Proposition 15). | not named in the text | not run for this page |
| `paper/certificates/check_witnesses.py` | Exhaustive witness search below the sharpened threshold P*(q) for q = 3, 5, 7, 11 and 13 (matching all five pure-kernel primes of Theorem 4). | not named in the text | not run for this page |
| `paper/compute.py` | Reconstruct thresholds, witnesses, base identities and positivity bounds. | not named in the text | 4 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/replay_inputs/check_base.py` | Check the stored base certificates for q = 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31 (Proposition 15). | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 5: assuming (W) and the C-verified witness ranges of Prop. 16, W_q = T_q for q in {17, 19, 23, 29, 31} | in Lean, from a hypothesis that the program checks | `paper/certificates/check_base.py`, not run for this page; no record of its output lies beside it, `run_witnesses_full.sh`, not in this folder |
| Prop. 16: for q = 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, the base certificates stored with the paper pass their checker, and the odd primes below P^*(q) other than q that lack a P-witness or an I-witness are exactly those of Table 1 | by the program, not in Lean | `paper/certificates/check_base.py`, not run for this page; no record of its output lies beside it, `paper/certificates/check_witnesses.py`, not run for this page; `certificates/check_witnesses.out` is what it printed in an earlier run, `run_witnesses_full.sh`, not in this folder, `paper/certificate.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `certificates/check_witnesses.out`.
They need Python 3 and no other package.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `compute.py`, `certificate.py` and the search for all recorded witnesses ran in full and gave the recorded numbers again. Theorem 5, for q = 17, 19, 23, 29 and 31, combines a Lean proof with these witnesses; the witness search is not proved in Lean.
- To run the full witness search yourself: `cc -O2 -o check certificates/check_witnesses_full.c`, then `./check q` for each of the ten values of q. `certificates/check_witnesses_full.out` holds our output, in the order of q.

These files belong to the edition 2026-12-24-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `certificate.py`: only comments differ. SHA-256 of the original: `7b3a3dc9129b2bafacd27a965209adde4e8be4fe58dbfe414643de27bc00ed8f`; of this copy: `1e7b6b79fdc8ab38be111637c1f8c30ce82ccfa28454f785c48624fa83a7b6c2`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6175bc7c87564debdd61792839d946600b8cf07309014621cc38afa11235facc`; of this copy: `23359fcff9302106a0e3bfb448c89befb4b238de73c978be9407370313ed73c1`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
