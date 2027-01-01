# Switching homomorphisms of recursively glued quadrilateral disks into signed Paley plus

Yukun Zhao, January 1, 2027. Every signing of each finite graph formed by hubs, opposite-corner splits, simple eight-step annuli, and final whole-rim gluing admits a switching homomorphism to the loopless signed Paley plus graph on 10 vertices. Not a proof for all signed planar graphs, nor a minimum-target assertion.

The exact formal theorem AutoMath.SignedPaleyDisks.solution is from checked revision 84dc483d404ebde4820ca0b2957bba52f5fcaf3e. See main.tex and the accompanying Lean sources and replication guide. AI-assisted preprint; not peer reviewed.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/check.sh` ([replay receipt](anc/lean-replay.txt), [source checksums](anc/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
