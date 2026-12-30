# A certified lower bound of 0.33 for the entropy of maximal independent sets on the triangular lattice

Yukun Zhao · December 30, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean theorem](anc/AutoMath/TriangularStripNineMain.lean)

## Result

The number P(N) of different N × N Boolean patterns extendible to a maximal independent set of the entire triangular lattice satisfies

    P(N)^10000 ≥ 2^(3300 N²)   for N ≥ 10^11.

This implies topological entropy at least 0.33 bits per site, compared with 0.3233 in [Barg, Kashyap and Wang, arXiv:2602.18310v3, Proposition 4.4](https://arxiv.org/abs/2602.18310v3). Earlier arXiv versions print different numerical values; the full ISIT conference text was not accessible, and we do not assert priority relative to that version.

The proof uses a certified weighted nine-column strip transfer, an iterated Cauchy–Schwarz inequality, a completion-fibre bound, and a packing of whole patches using shear-corrected offsets. Lean verifies the eventual finite counting statement with cutoff 10^11. The entropy limit itself is deduced in the paper, outside the Lean declaration.

## Reproduce

With the pinned Lean 4.37.0-rc2 toolchain available through elan or on PATH, run from this folder:

    sh anc/check.sh

All 33 local imports are included, with their original paths intact. They are byte-identical to the checked source revision aa60509b0dafa733afce2cac95706b86c37c5e9a. The script compiles in a fresh temporary directory with no Mathlib installation or inherited local build files and prints the exact theorem and its axiom dependencies. The intended axiom dependencies are propext, Classical.choice and Quot.sound.

To verify the packaged file hashes:

    sha256sum -c SHA256SUMS

Rebuild the PDF with a standard LaTeX installation:

    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

This is a preprint, not peer reviewed. AI systems developed the proofs and assisted with verification and writing. Copyright © 2026 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
