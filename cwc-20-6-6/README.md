# A local upper bound for length-twenty constant-weight codes retaining an affine section

Yukun Zhao · January 1, 2027

[Paper](main.pdf) · [LaTeX](main.tex)

The 104-head bound (at most eight missing blocks) extends the 105-head theorem (at most seven missing). The fixed-fixture corollary specifies the exact 112 empty-tail rows of the published baseline encoded in the formal source. No claim beyond the prescribed section-neighbourhood is made: the unrestricted interval remains 232–276, and no new code is constructed.

References: [Brouwer–Shearer–Sloane–Smith 1990](https://neilsloane.com/doc/Me153.pdf), [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html), [public baseline generators](https://aeb.win.tue.nl/codes/cwc/d6/i20.6). A focused source check on January 1 corroborated the interval and explicitly located the baseline generator fixture; it did not identify the precise 104/105-retention statement. This is not a proof of priority. The encoded fixture data in Lean specify the exact coordinate convention used.

## Formal verification

The following are the exact original reviewed revisions and declarations (not claims of a new build of the consolidated release package). Lean 4.37.0-rc2 and Mathlib; the proof source and replay instructions are supplied separately in the formal appendix.

- Corollary 3 (`cwc-20-6-6-fixture-105`), reviewed revision `4271f34fd2b08daa140fe4d4c9d9c9df0134f25b`:
  - `AutoMath.Cwc2066Fixture.fixture_bound`
- Theorem 1 (`cwc-20-6-6-section-105`), reviewed revision `188c9337471d405563b22166aad7939db10471c8`:
  - `AutoMath.Cwc2066SectionBound.section_bound`
- Theorem 2 (`cwc-20-6-6-section-104`), reviewed revision `6628d0c103975fba2a0c920fec7ed317ddca3295`:
  - `AutoMath.Cwc2066Section104.section_bound_104`

The prose is a mathematical outline; the complete proofs, including finite enumerations, are the Lean formalizations. Results were found using AI tools, machine-checked in Lean 4 and Mathlib, and AI assisted proof verification and writing. This is a preprint, not peer reviewed.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/cwc-20-6-6-fixture-105/check.sh` ([replay receipt](anc/cwc-20-6-6-fixture-105/lean-replay.txt), [source checksums](anc/cwc-20-6-6-fixture-105/SHA256SUMS))
- `sh anc/cwc-20-6-6-section-104/check.sh` ([replay receipt](anc/cwc-20-6-6-section-104/lean-replay.txt), [source checksums](anc/cwc-20-6-6-section-104/SHA256SUMS))
- `sh anc/cwc-20-6-6-section-105/check.sh` ([replay receipt](anc/cwc-20-6-6-section-105/lean-replay.txt), [source checksums](anc/cwc-20-6-6-section-105/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
