# Exact redundancy for Hamming-weight correction with five asymmetric errors

Yukun Zhao · December 30, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean theorem](anc/AutoMath/AsymmetricWeightFive.lean)

## Result

For a systematic binary encoder, with separate fixed directional error
budgets summing to five, the minimum parity length for Hamming-weight
recovery is 11 for message lengths 4 and 5 and 12 for every length at
least 6. This is a distance result for arbitrary systematic parity
maps, not just linear or weight-indexed maps. It concerns recovery of
the Hamming weight, not recovery of the full message.

The 12-bit periodic construction and the general 11-bit lower bound
are already given or implied by [Hareesh and Rajan](https://arxiv.org/abs/2612.37558v1).
Our contribution relative to the accessible literature is the short
11-bit construction and the impossibility of 11 bits at length 6.
The two recent Jung notes are cited from their accessible public
abstracts, with full-text availability and priority limitations
explicitly stated in the manuscript.

## Reproduce

Install Lean using elan (the pinned version is in [anc/lean-toolchain](anc/lean-toolchain)).
With network access for the pinned Mathlib dependencies, run:

    sh anc/check.sh
    python3 anc/check_tables.py

The default Lean workflow uses the included Lake manifest to acquire
the pinned dependencies, builds the supplied modules, and prints the
precise theorem statement and axiom dependencies. Alternatively, with
the pinned dependencies already compiled, set LEAN_PATH to their
library directories and use the same script, which recompiles the
three proof modules in a temporary directory.

The local proof files are verbatim from the checked revision
6852f597f4a16df361b2eadb50139bc48da30184. Mathlib revision
0c200c9b54fe785fbaeea52be8f47c60245788bc is fixed by the manifest.
The declaration AutoMath.AsymmetricWeightFive.solution depends only
on propext, Classical.choice, and Quot.sound.

Verify package integrity with:

    sha256sum -c SHA256SUMS

Rebuild the PDF with a standard LaTeX installation:

    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

This is a preprint, not peer reviewed. AI systems developed the
arguments and formal proofs and assisted with independent checking
and writing. Copyright © 2026 Yukun Zhao. Licensed under
[CC BY 4.0](../LICENSE).
