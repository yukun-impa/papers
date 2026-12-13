# Bounds on the threshold of one-dimensional long-range percolation at σ = 1/2

Yukun Zhao, December 2026. Contact: zhaoyukun1999@gmail.com

This folder holds the paper *Improved bounds on the threshold of one-dimensional
long-range percolation at σ = 1/2* (`main.pdf`, source `main.tex`) and the files needed
to check its computations (`anc/`).

## Results

Bond percolation on the integers, where sites at distance r are joined with probability
C r^(-3/2), independently. Let C_c be the critical value of C.

- **Upper bound:** C_c ≤ 0.404961, i.e. there is an infinite cluster with positive
  probability at C = 0.404961. The previous explicit bound was 0.5501 (Amit, arXiv:2610.11872).
  The proof is a reweighted block version of a second-moment argument, finished by an exact
  finite certificate at block size 11.
- **Lower bound:** C_c ≥ 0.22862, i.e. no infinite cluster for C ≤ 0.22862. Schulman's
  classical bound is 1/(2ζ(3/2)) ≈ 0.1913. The proof bounds the expected number of shortest
  open paths with a finite-memory transfer matrix (161,109 states), finished by an exact
  positive-vector certificate.
- **Machine-checked bound:** C_c ≤ 11/25, with a proof checked in the Lean proof assistant
  (described in Section 6 of the paper).

For comparison, Monte Carlo simulation (Gori et al., 2017) puts C_c near 0.2548.

## Checking the computations

Requirements: Python 3 with numpy, scipy and mpmath; a C compiler for the b = 11 kernel.
All commands run from `anc/`. `anc/README.txt` lists the expected output.

| What | Command | Time |
|---|---|---|
| Upper bound, b = 8 (exact) | `python3 -I exact-verifier/reweighted_selection.py verify reweighted-selection-b8-04230.json` | seconds |
| Upper bound, b = 10 (exact) | `python3 -I exact-verifier/reweighted_selection.py verify reweighted-selection-b10-04101.json` | ~9 min |
| Upper bound, b = 11 (exact, headline) | `cd exact-verifier/checker && python3 -E -s -B check.py ../../reweighted-selection-b11-0404961.json.xz` | ~3 min, 4 cores |
| Upper bound, floating-point recheck | `python3 recheck_reweighted.py reweighted-selection-b11-0404961.json.xz 1024` | minutes |
| Lower bound (exact) | `python3 certify_geodesic.py 22862/100000 12` | ~1 min |
| Lower bound, floating-point spectral radius | `python3 recheck_geodesic.py 0.22862 12` | ~1 min |

The exact checks pass with contraction ratios ≤ 0.999989967031 (b = 11) and
≤ 0.999880920777 (lower bound). Both fail, as they should, just above the stated values
(0.4229 for b = 8 run at a lower C, 0.2287 for the lower bound).

SHA-256 of the uncompressed b = 11 certificate:
`7c48cb952719bf97e7924419b72e5cca1458204488ee3a7f580122dc7f6bf435`

## Status

This is a preprint. It has not been peer reviewed. AI tools were used to search for the
certificates, to help develop the proofs and the Lean formalization, and to help draft the
paper; the author takes responsibility for the content.

## License

Copyright © 2026 Yukun Zhao. Licensed under CC BY 4.0; see [`LICENSE`](../LICENSE) at the
repository root.
