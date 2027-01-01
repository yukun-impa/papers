# Optimal list recolouring of outerplanar graphs

Yukun Zhao · January 1, 2027

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean root theorem](anc/AutoMath/OuterplanarRecolouring.lean)

For every finite simple outerplanar graph with n vertices and maximum matching size μ, every list assignment with |L(v)| ≥ degree(v)+2, and every pair of proper list colourings, the two colourings can be joined by at most n+μ single-vertex moves. This proves the outerplanar case of the List Conjecture in [Cambie, Cames van Batenburg and Cranston, §8.1(3)](https://arxiv.org/html/2204.07928v3#S8.SS1). The known ordinary lower bound (their Proposition 3(3)), together with the upper bound, yields the exact ordinary diameter for every k ≥ Δ+2. The result for arbitrary lists is an upper bound only; it does not claim a lower bound for each assignment.

The December 24 result [Cames van Batenburg, Lemma 4](https://arxiv.org/html/2612.41364v1#S3) uses the stronger degree-dependent list size max(degree+2,2degree−1) for general graphs. The theorem here requires degree+2 even at vertices of arbitrarily large degree, restricted to outerplanar graphs.

## Reproduction

The sources are pinned to checked revision `e91a6e4daeeb606ab7e9d22f2c0b9fff258574af`. Lean 4.37.0-rc2 and pinned Mathlib dependencies are required. See the accompanying ancillary guide for exact replay commands.

Check declarations `AutoMath.OuterplanarRecolouring.listBoundAtMaximum` and `AutoMath.OuterplanarRecolouring.solution`, including their axiom dependencies. The original audit and an independent clean replay passed, with only `propext`, `Classical.choice`, and `Quot.sound`.

The finite palette in the Lean statement suffices for arbitrary lists by selecting finite sublists containing both endpoint colours and the required number of allowed colours, then relabelling their union.

Build the PDF using a standard LaTeX installation:

    lualatex -halt-on-error -no-shell-escape main.tex
    lualatex -halt-on-error -no-shell-escape main.tex

The work is a preprint, not peer reviewed. AI systems developed the proof and assisted with verification and writing. Copyright © 2027 Yukun Zhao.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/check.sh` ([replay receipt](anc/lean-replay.txt), [source checksums](anc/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
