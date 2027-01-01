# Ordered multiplicities and two-value solutions in generalized Schur problems

Yukun Zhao · January 1, 2027

This manuscript consolidates seven related theorems: four results for short arities (3,3), two for short arities (3,5), and one for short arities (3,6). It extends rather than replaces the previous two-value Schur number preprint.

- Fixed permitted green multiplicities force uniformly for arities (3,3,M) precisely when the set contains 1 and meets {2,3}; a collection of test boards is complete exactly when it contains M=4.
- Explicit modular constructions prove avoidance for special infinite arithmetic progressions of M, including a set {2,8,10} that forces at M=13 but fails for arbitrarily large M.
- For (3,5,M), avoiding green coefficients {1,2,5} for M≥13 forces four green triples in the same colouring. If coefficient 4 is omitted, complete test-board collections are exactly those containing 6 and at least one M≥13.
- The (3,6,u−1) family has sharp threshold 20u−1 even with at most two distinct summand values. The unrestricted numerical threshold was reported by Tyler B. Hughes; we claim the support restriction, not discovery of that numerical value.

Repetitions are allowed, including the case of one distinct summand value; the target is not included when counting summand values. For ordered restrictions, the coefficient counts copies of the larger value. The principal results do not settle other arity families, the full pointwise multiplicity classification, or thresholds when exactly two different values are required.

## Verify

- Run python3 check_witnesses.py to verify the explicit finite colour words, their green coefficient sets, the two short-colour residue tables, and the prefix/suffix arithmetic table. This is a small independent diagnostic; it does not check the SAT/RUP forcing refutations.
- The formal proof, with its finite and uniform parametric refutations, is in the accompanying Lean source tree. Use the reproduction instructions with the pinned Lean toolchain; the target declarations are given in the paper and in the following table.

| Result | Principal Lean declaration | Checked revision |
|---|---|---|
| Uniform (3,3,M) | AutoMath.Schur44U.Ordered.uniform_iff | a8d6457dcc5b3e2407d70ed12d91cdfaac26b7d0 |
| Test sets (3,3,M) | AutoMath.Schur44U.Ordered.green_tests_iff | 2edc143d1dd0053b220ebcb572d27f5dd8f7940c |
| Modulo 18 | AutoMath.Schur44U.Ordered.Residues.obstruction | 8eb1d8d61cd1b1f9f0435297fb1721e142d2fc45 |
| Modulo 8 contrast | AutoMath.Schur44U.Ordered.Eight.contrast | 4c2044e17218c0450cec83cb105f85da17d09040 |
| (3,5,M) rigidity | AutoMath.Schur46U.Rigidity.four_hits | a9736297090eed656143da0b4d4791b95c778aa8 |
| (3,5,M) test sets omitting 4 | AutoMath.Schur46U.GreenSets.green_tests_complete_iff | 07d93c5350df39819e4485f1598c2c6ca01e1570 |
| (3,6,u−1) two-value threshold | AutoMath.Schur47U.schur47_two_iff | 87fce3b2392d1fcf610a68adb00968dfcfb57417 |

The source statements and their earlier independent Lean audits were checked against the pinned commits. AI systems were used to discover results and assist verification, review, and exposition. This preprint is not peer reviewed.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/schur-4-4-u-contrast/check.sh` ([replay receipt](anc/schur-4-4-u-contrast/lean-replay.txt), [source checksums](anc/schur-4-4-u-contrast/SHA256SUMS))
- `sh anc/schur-4-4-u-ordered/check.sh` ([replay receipt](anc/schur-4-4-u-ordered/lean-replay.txt), [source checksums](anc/schur-4-4-u-ordered/SHA256SUMS))
- `sh anc/schur-4-4-u-residues/check.sh` ([replay receipt](anc/schur-4-4-u-residues/lean-replay.txt), [source checksums](anc/schur-4-4-u-residues/SHA256SUMS))
- `sh anc/schur-4-4-u-tests/check.sh` ([replay receipt](anc/schur-4-4-u-tests/lean-replay.txt), [source checksums](anc/schur-4-4-u-tests/SHA256SUMS))
- `sh anc/schur-4-6-u-rigidity/check.sh` ([replay receipt](anc/schur-4-6-u-rigidity/lean-replay.txt), [source checksums](anc/schur-4-6-u-rigidity/SHA256SUMS))
- `sh anc/schur-4-6-u-tests/check.sh` ([replay receipt](anc/schur-4-6-u-tests/lean-replay.txt), [source checksums](anc/schur-4-6-u-tests/SHA256SUMS))
- `sh anc/schur-4-7-u-two/check.sh` ([replay receipt](anc/schur-4-7-u-two/lean-replay.txt), [source checksums](anc/schur-4-7-u-two/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
