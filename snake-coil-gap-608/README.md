# A sharper constant-density gap for snakes and coils in the hypercube

Yukun Zhao · December 30, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean theorem](anc/AutoMath/SnakeGap608Core.lean)

For every binary n-cube with n ≥ 2, an induced path or cycle of z distinct vertices satisfies

    n z + 1216 (n − 1) z ≤ 608 n 2^n + 10 n.

The asymptotic maximum vertex count normalized by half the cube is at most
1216/1217. The [December 14 paper by Byrnes, Harley and Spinu](https://arxiv.org/abs/2612.22880v1)
established the existence of a constant-density gap and the proof strategy,
with bound 5472/5473. This result sharpens the constant, expanding the gap
from one by approximately 4.50. It does not claim the tightest finite bound
at every dimension or optimality. The finite inequality is machine-checked;
the limsup corollary is an elementary deduction in the paper.

## Reproduce

Install Lean 4.37.0-rc2 (e.g. via elan), or put that version on PATH, and run:

    sh anc/check.sh

The script builds the nine included modules in a fresh temporary cache and
prints the exact theorem and its axiom dependencies. No Mathlib is needed.
Source files are byte-identical to the checked revision
`1910180cd07ce6da7420aaf19fc40fb5663fc7fa`.
A fresh rebuild with Lean 4.37.0-rc2 succeeded on December 30, 2026;
the only axioms are propext, Classical.choice and Quot.sound.
Ordinary deprecation and linter warnings from preserved source may appear.

To check the distributed files:

    sha256sum -c SHA256SUMS

Rebuild the PDF using a standard LaTeX distribution:

    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

This is a preprint, not peer reviewed. AI systems developed the proofs and
assisted with verification and writing. Copyright © 2026 Yukun Zhao.
Licensed under [CC BY 4.0](../LICENSE).
