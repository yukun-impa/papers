# Improved bounds on the threshold of one-dimensional long-range percolation at σ = 1/2

Yukun Zhao · December 2026 · zhaoyukun1999@gmail.com

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification guide](anc/README.txt)

For independent bonds on the integers, two sites at distance r are joined with
probability C r^(-3/2). We prove that the critical amplitude satisfies

**0.229026 ≤ C_c ≤ 0.3932.**

- At **C = 0.3932** the origin belongs to an infinite cluster with positive
  probability. The second-moment proof uses blocks of 13 sites. The component
  weights depend on the internal partition and on whether the incoming step
  crosses one block or more. The verifier checks 27,644,437 partitions and
  all 8,191 rows of the transfer matrix.
- For **C ≤ 0.229026** the origin's cluster is almost surely finite. We count
  shortest open paths, using a memory of previous vertices to rule out
  shortcuts. The radius-16 check covers 299,549 states after reflection.

For comparison, [Amit (2026), Table 1](https://arxiv.org/html/2610.11872v2#S2.T1)
gives an upper bound of 0.5501. Gori et al. (2017) estimate C_c near 0.2548
by Monte Carlo simulation.

## Reproduce both bounds

Use Python 3.10 or newer. The upper check also needs `g++` with C++17 and
`unsigned __int128` support. Both commands use the Python standard library.
Run from this folder.

```sh
python3 -I -B anc/incoming/verify.py
python3 -I -B anc/verify_geodesic_16.py
```

The upper check gives a maximum row ratio of at most **0.999878496843**.
The lower check gives a ratio of at most
**57249871514735823 / 57250000000000000**. Each is strictly below one.

The [verification guide](anc/README.txt) also describes a second exact check
directly at 0.229026, the single-table certificates in Table 1, and optional
numerical comparisons. The earlier 11-site certificate gives 0.404961.

## Status

This is a preprint and has not been peer reviewed. The two bounds above rely
on the proofs in Sections 2–5 and reproducible integer computations. Section 6
reports a separate proof of the weaker upper bound C_c ≤ 11/25 in Lean 4.
The Lean development is outside this folder.

AI tools were used to search for the certificates, help develop the proofs and
Lean formalization, and help draft the paper. The author takes responsibility
for the content.

## License

Copyright © 2026 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
