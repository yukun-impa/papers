# Cyclic Ramsey numbers of nested matchings and monotone paths

Yukun Zhao · December 16, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean proof](anc/Main.lean)

## Result

For every $k\ge 3$ and $b\ge 5$, the least number of cyclically ordered
vertices forcing a red nested matching of $k$ edges or a blue clockwise
path on $b$ vertices is

$$
R_{\mathrm{cyc}}(\mathrm{NM}_{2k},\mathrm{MP}_b)
=\begin{cases}
k(b-1)+1 & k\text{ odd},\\
(k-1)(b-1)+2 & k\text{ even}.
\end{cases}
$$

This establishes [Bašić et al., Conjecture 4.32](https://arxiv.org/pdf/2604.16188#page=15)
in the stated range. The upper bounds match the constructions of
[Kucheriya, Petr and Yan, Proposition 3.9](https://arxiv.org/pdf/2611.08375#page=13).
The general four-vertex path case remains outside this theorem.

## Proof guide

[`CyclicRamsey.exact`](anc/Main.lean) combines the forcing and avoidance
statements at consecutive orders. The definitions of a
[clockwise path](anc/AutoMath/CyclicNestedSixCore.lean) and
[a nested matching](anc/AutoMath/CyclicNestedOdd.lean) allow rotation of the host.

| Range | Argument | Lean source |
|---|---|---|
| Odd $k$ | Two cuts bound the combined frequency of four path lengths | [CyclicNestedOddAll](anc/AutoMath/CyclicNestedOddAll.lean) |
| Even $k$, $b\ge7$ | Short intervals containing half a matching must meet in a common vertex | [CyclicNestedEvenWindow](anc/AutoMath/CyclicNestedEvenWindow.lean) |
| Even $k$, $b=5,6$ | Moving the omitted vertex forces incompatible intervals | [CyclicNestedEvenSmall](anc/AutoMath/CyclicNestedEvenSmall.lean) |

## Reproducing the paper

Run the following from this directory with Lean 4.37.0-rc2 available through
[elan](https://github.com/leanprover/elan) or on your PATH. The version is
pinned in [`anc/lean-toolchain`](anc/lean-toolchain). Only Lean's built-in
libraries and the included files are required.

```sh
sh anc/check.sh
```

The script builds the modules in a temporary directory and then runs
[`anc/Main.lean`](anc/Main.lean). A successful run exits with code 0 and
lists only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies
of the main results.

To rebuild the PDF with a LaTeX installation that includes `amsart`,
`geometry`, `booktabs` and `hyperref`, run

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Status and license

This preprint has not been peer reviewed. AI systems developed the arguments
and Lean formalizations and assisted with checking and writing the paper.

Copyright © 2026 Yukun Zhao. Licensed under [CC BY 4.0](../LICENSE).
