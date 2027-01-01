# The sharp cutoff for monochromatic progressions of three squares under completely multiplicative signs

Yukun Zhao · January 2027

[Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Exact independent verifier](verify.py)

For every completely multiplicative sign function s on the positive integers,
with s(1)=+1, there exist integers 1 ≤ x < z < y ≤ 2369 satisfying
x² + y² = 2z² and s(x)=s(z)=s(y). The bound is sharp: the displayed assignment
of negative signs to 83 primes defines a global multiplicative sign function
avoiding all hits with y ≤ 2368.

This refers to the colour of each root, not the square itself. Either common
sign is allowed. It does not settle unrestricted 2-colourings or the sharp
cutoff when all three signs must be positive. The problem relates to
[Gyarmati and Ruzsa](https://doi.org/10.4064/aa155-1-11) and
[Frantzikinakis, Klurman and Moreira](https://arxiv.org/abs/2309.10636v5),
Problem 1. The sharp cutoff is for a different equation than
[Eliahou et al.](https://arxiv.org/abs/1605.00859v2), Proposition 4.1.

## Reproduce the finite certificates

From this directory:

    python3 -I verify.py

No third-party package or network access is needed. The upper check
reconstructs 348 clauses from the 56 forcing triples and uses a terminating
exact DPLL recurrence. The lower check factors the integers, reconstructs
all sign bits from the 83 negative primes, and enumerates all 1,778
progressions through 2368. It independently confirms coverage by 696
parameter pairs. Expected final line: PASS.

## Lean proof

The main declaration is AutoMath.GyarmatiRuzsaSigns.solution, of type
AutoMath.Statements.GyarmatiRuzsaSigns. The source closure consists of four
local modules (GyarmatiRuzsaSigns, GyarmatiRuzsaSignsReduction,
GyarmatiRuzsaSignsUpper and Statements.GyarmatiRuzsaSigns).
The theorem was checked with Lean 4.37.0-rc2 and Mathlib; its axiom
dependencies are propext, Classical.choice and Quot.sound only.

Run the pinned Lean replay with:

    sh anc/check.sh

The [reproduction guide](anc/REPRO.md) and [fresh compilation log](anc/lean-replay.txt) accompany the source package. The original proof revision is
4181c1facbfbe4c0cd23abce5e4aadf8bfa71aa8.

## Rebuild PDF

Using Tectonic 0.17.0:

    tectonic --untrusted --keep-logs main.tex

With a standard LaTeX installation, alternatively run:

    pdflatex -no-shell-escape -halt-on-error main.tex
    pdflatex -no-shell-escape -halt-on-error main.tex

AI tools found the results and also assisted with verification and writing.
The main proof was machine-checked in Lean 4 + Mathlib. This is a preprint,
not peer reviewed. Copyright © 2027 Yukun Zhao. CC BY 4.0.
