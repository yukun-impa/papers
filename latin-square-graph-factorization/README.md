# Exact matrix product factorizations of Latin square graphs

Yukun Zhao · December 16, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](anc/Main.lean)

## Result

Join two distinct cells of a Latin square $L$ if they share a row, column or
symbol. For every order $m\ge 2$, this graph's adjacency matrix is the
ordinary product of two simple-graph adjacency matrices on the same cells
if and only if there are fixed-point-free involutions $f,g,e$ satisfying

$$
L(f(r),g(c))=e(L(r,c)).
$$

For an abelian addition table this is equivalent to having two distinct
elements of order two. Whenever $m\ge4$ is divisible by four, the tables
of $C_m$ and $C_2\times C_{m/2}$ give graphs with the same strongly regular
parameters and opposite factorization answers.

This answers the parameter question in
[Bose et al., Open Problem 4](https://arxiv.org/pdf/2612.22408#page=24)
at unbounded orders. A [concurrent preprint](https://projectdiderot.com/papers/61ddd90c-3538-4d69-a32b-85f076e47826)
gives a separate pair on 36 vertices. The classification here is for Latin
square graphs, a subclass of strongly regular graphs at orders $m\ge3$.

## Proof guide

- [Definitions](anc/AutoMath/LatinSquareMPFDefs.lean) and [ordinary adjacency products](anc/AutoMath/QuadrangleMPF.lean)
- [The line-counting argument](anc/AutoMath/LatinSquareMPFFactor.lean) and [the criterion from order seven](anc/AutoMath/LatinSquareMPFSeven.lean)
- [All orders from two and the abelian corollary](anc/AutoMath/LatinSquareMPFSmall.lean)
- [The abelian group argument](anc/AutoMath/LatinAbelianMPF.lean) and [the unbounded family of pairs](anc/AutoMath/LatinCyclicMPF.lean)

At order four, [Lean checks the finite obstruction](anc/AutoMath/LatinSquareMPFFourCheck.lean)
by kernel evaluation. The optional command `python3 anc/latin_four.py`
regenerates the four lists `D1`, `J1`, `D3` and `J3` using the Python
standard library. The Lean proof checks the lists independently of Python.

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
