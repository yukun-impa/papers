# Distinct-column Zarankiewicz maxima on eight rows at widths 66–77

Yukun Zhao, January 1, 2027. The maximum weight of legal simple Boolean matrices on eight labelled rows at widths 66 through 77 equals 298, 302, 305, 309, 313, 317, 320, 324, 328, 331, 335, 339, respectively. For widths 68–75 only 68, 72 and 75 admit a maximizer having a column of weight at most three. Every width-74 weight-328 minimum-weight-four maximum has at least 20 distinct three-face exchanges to width-76 maxima, counting fixed row labels and ignoring column order; the bound is attained.

Formal declarations AutoMath.ZarankiewiczK44Eight.simple_exact_66_75 and simple_late_small_iff at checked revision d26e7f735db7f89f7575faf371610c79acf09042, and simple_exact_76_77 at 455e27f8d4ac2b477e23532f6a579a1572486fa5. See main.tex, accompanying Lean source and replication guide. Restricted distinct-column problem only; no result for ordinary repeated-column matrix maxima or general widths. This is an AI-assisted preprint, not peer reviewed.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/zarankiewicz-k44-simple-66-to-75/check.sh` ([replay receipt](anc/zarankiewicz-k44-simple-66-to-75/lean-replay.txt), [source checksums](anc/zarankiewicz-k44-simple-66-to-75/SHA256SUMS))
- `sh anc/zarankiewicz-k44-simple-76-77/check.sh` ([replay receipt](anc/zarankiewicz-k44-simple-76-77/lean-replay.txt), [source checksums](anc/zarankiewicz-k44-simple-76-77/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
