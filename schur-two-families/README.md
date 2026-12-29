# Two-value summands in two infinite families of generalized Schur numbers

Yukun Zhao · December 29, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean theorem](anc/AutoMath/SchurTwoFamilies.lean)

## Result

Colour the integers from 1 to n with three colours. For b in {4,6} and u ≥ b,
the smallest n forcing a monochromatic sum with 3, b−1 or u−1 summands in
the respective colours is (3b−1)u−1 even if the summands may use at most two
different values. Repetitions are allowed and the target is counted separately.

The unrestricted values were established by [Yong](https://github.com/jerryj6/book-ramsey-schur/blob/074c6b5778b2b3901baba4551ae01e837e656887/paper/Schur_AhmedSchaal.tex).
The contribution here is preservation of the threshold under the support
restriction for both infinite families, with appropriate prior credit for
the lower bounds and the b=u=4 boundary.

## Reproduce

With Lean 4.37.0-rc2 available through elan or on PATH, run from this folder:

    sh anc/check.sh

All 19 local modules are included, and no Mathlib installation is required.
The script compiles in a temporary directory and prints the exact theorem and
its axiom dependencies. The sources are identical to the checked proof
revision; the intended axiom dependencies are propext, Classical.choice
and Quot.sound only.

Rebuild the PDF with a standard LaTeX installation:

    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

This is a preprint, not peer reviewed. AI systems developed the proofs and
assisted with verification and writing. Copyright © 2026 Yukun Zhao.
Licensed under [CC BY 4.0](../LICENSE).
