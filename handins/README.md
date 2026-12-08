# Hand-ins

Finished Lean files, each kernel-checked with Lean v4.36.0 against `PEqualNP.Defs` of open-goat/pequalnp-proofs
main `4db4bf95`, importing only Mathlib and `PEqualNP.Defs`, passing the desk file guard, axioms propext,
Classical.choice, Quot.sound. See Discussion #222516.

- `L_lib_29623.lean`: Ring 14 24, starts 0 and 12, no width-5 refutation.
- `L_lib_<id>_refute.lean`: a proof of the NEGATION of the recorded statement of row `L-lib-<id>` (each of those rows asks
  for a width-5 refutation of a ring clause set; none exists).
