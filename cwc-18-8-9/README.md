# Complementary-pair restrictions in binary constant-weight codes of length eighteen

Yukun Zhao · January 1, 2027

[Paper](main.pdf) · [LaTeX](main.tex)

This is a restricted structural result. Any binary constant-weight code of parameters (18,8,9) containing eleven disjoint complementary-tail pairs in its 10 section at some ordered coordinate pair has at most 48 words. The twelve-pair theorem also charges three words per extra and characterizes equality. These theorems do not improve the unrestricted interval 48–58 or classify equality codes.

References: [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html), [Kim–Toan, arXiv:1212.3467](https://arxiv.org/abs/1212.3467), [Östergård's Golay result](https://doi.org/10.1007/s10623-018-0532-z). A focused source check on January 1 found the same baseline interval, and did not identify the two precise restricted complementary-pair statements; this is not a proof of priority.

## Formal verification

The following are the exact original reviewed revisions and declarations (not claims of a new build of the consolidated release package). Lean 4.37.0-rc2 and Mathlib; the proof source and replay instructions are supplied separately in the formal appendix.

- Theorem 1 (`cwc-18-8-9-eleven-pairs`), reviewed revision `f1ff50cb4117facb826473922f0a890f5646da0f`:
  - `AutoMath.Cwc1889ElevenBinary.eleven_pairs`
- Theorem 2 (`cwc-18-8-9-twelve-pairs`), reviewed revision `c3001b3f5de8eca4c06ddcac34f5191345041ee6`:
  - `AutoMath.Cwc1889Twelve.twelve_pairs`

The prose is a mathematical outline; the complete proofs, including finite enumerations, are the Lean formalizations. Results were found using AI tools, machine-checked in Lean 4 and Mathlib, and AI assisted proof verification and writing. This is a preprint, not peer reviewed.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/cwc-18-8-9-eleven-pairs/check.sh` ([replay receipt](anc/cwc-18-8-9-eleven-pairs/lean-replay.txt), [source checksums](anc/cwc-18-8-9-eleven-pairs/SHA256SUMS))
- `sh anc/cwc-18-8-9-twelve-pairs/check.sh` ([replay receipt](anc/cwc-18-8-9-twelve-pairs/lean-replay.txt), [source checksums](anc/cwc-18-8-9-twelve-pairs/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
