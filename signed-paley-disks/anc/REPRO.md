# Reproduction

Lean 4 and Mathlib are pinned in the included files. Run sh check.sh with the pinned toolchain. By default the script uses Lake to obtain and compile the external dependencies. An existing external-only compiled dependency directory can instead be supplied via LEAN_PATH. The AutoMath modules are compiled into a fresh temporary directory. The final command prints the exact audited declarations and their axioms; only propext, Classical.choice, and Quot.sound are expected.

Checked source revision: 84dc483d404ebde4820ca0b2957bba52f5fcaf3e
