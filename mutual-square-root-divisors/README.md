# Prime-factor restrictions on mutual square-root divisors

Yukun Zhao · January 2027 · Preprint manuscript

For n > 1, A(n) consists of the positive a < n such that n divides a²−1 and a divides n²−1. This paper consolidates five formal results about Cherukupally's conjectured bound of three:

1. |A(n)| ≤ 3 when n/gcd(n,4) has at most three distinct prime factors.
2. |A(n)| ≤ 4 for odd n with exactly four distinct prime factors, with arbitrary positive exponents. The four-prime bound is not known sharp.
3. |A(n)| ≤ 3 if n=cM≥2²³c⁴⁸ and M is odd and has at most three distinct prime factors (no restriction on gcd(c,M)).
4. For odd n with interior a, a positive prime power among gcd(n,a−1), gcd(n,a+1) implies A(n)={1,a,n−1}.
5. For even n with interior a, put d=gcd(n,4), m=n/d. A positive prime power among gcd(m,(a+1)/(d/2)), gcd(m,(a−1)/(d/2)) implies the same exact ordered list.

The unrestricted conjecture is not resolved. The manuscript credits Cherukupally's [original paper](https://arxiv.org/abs/2603.17434v2), Tzanakis and Voutier's [near-square obstruction](https://arxiv.org/abs/2106.04523v4), the [reported finite search through 10³²](https://gist.github.com/3blanketdog/bc6e009021070a581411f12db5145b8a), and overlapping [Open Math Agents developments](https://github.com/lefttosolve2/open-math-agents/tree/428c9fb617a7900d7635996ce220262421d81100). The auxiliary index-two result is proved in the accompanying formal dependency chain and outlined in the text, not claimed as a priority result.

[Read the preprint](main.pdf) · [LaTeX source](main.tex). The five named Lean declarations are listed in the manuscript. For reproducibility and exact source revisions, see the accompanying ancillary proof files.

AI tools assisted the discovery, development, formal verification and writing. This is a preprint, not peer reviewed.

## Build the PDF

From this paper's directory, with [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic@0.17.0) installed, run:

    tectonic --untrusted --keep-logs main.tex

This command builds `main.pdf` without permitting untrusted TeX features.


## Reproduction

[Read the paper](main.pdf) · [LaTeX source](main.tex).

Each checked source revision is packaged independently with its pinned toolchain and Mathlib dependency manifest, complete local transitive proof sources, exact theorem audit, and source hashes. Run the appropriate command from this paper folder:

- `sh anc/square-roots-of-unity-cofactor/check.sh` ([replay receipt](anc/square-roots-of-unity-cofactor/lean-replay.txt), [source checksums](anc/square-roots-of-unity-cofactor/SHA256SUMS))
- `sh anc/square-roots-of-unity-even-prime-power-gcd/check.sh` ([replay receipt](anc/square-roots-of-unity-even-prime-power-gcd/lean-replay.txt), [source checksums](anc/square-roots-of-unity-even-prime-power-gcd/SHA256SUMS))
- `sh anc/square-roots-of-unity-four-primes/check.sh` ([replay receipt](anc/square-roots-of-unity-four-primes/lean-replay.txt), [source checksums](anc/square-roots-of-unity-four-primes/SHA256SUMS))
- `sh anc/square-roots-of-unity-prime-power-gcd/check.sh` ([replay receipt](anc/square-roots-of-unity-prime-power-gcd/lean-replay.txt), [source checksums](anc/square-roots-of-unity-prime-power-gcd/SHA256SUMS))
- `sh anc/square-roots-of-unity-prime-support/check.sh` ([replay receipt](anc/square-roots-of-unity-prime-support/lean-replay.txt), [source checksums](anc/square-roots-of-unity-prime-support/SHA256SUMS))

Rebuild the paper with Tectonic 0.17.0: `tectonic --untrusted main.tex`.

Copyright © 2027 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
