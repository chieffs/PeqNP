# bincircuit — restriction / gate-elimination library for `BinaryCircuit`

Lean 4 (v4.36.0 + Mathlib) over `PEqualNP.Defs.BinaryCircuit` of open-goat/pequalnp-proofs.
Drop the three files into `lean/PEqualNP/Scratch/` of a main checkout and `lake build
PEqualNP.Scratch.BinRestrictWire`. Axioms: propext, Classical.choice, Quot.sound; no sorry.

## Method (structural, no enumeration)

`BinRestrict.lean` (248 lines). Wire lemmas for `C.wires` (`wl_gate`, `wl_input`, `wl_out`,
prefix stability) and one **compression engine** `compress_eval`: give every wire `u` a
representation `f u (wire (v u))` with `v u` a kept earlier wire (or `f u` constant). The new
circuit keeps only the marked gates, each one absorbing the unary maps of the wires it reads into
its own two-input operation, optionally stored negated (`pol`) so a negated copy at the output
costs nothing. Wires are reindexed by `nidx` (count of kept gates before). One-shot, so removing a
whole set K needs no induction over gate chains: the chains are resolved once, by strong
induction, in the representation.

## Theorems

`BinRestrictConst.lean` (221 lines)
- `restrict_drop`: inputs in `Z` fixed to constants by `ρ`, others passed through; every gate of
  `K` constant or a possibly negated copy of an earlier wire on restricted inputs; the restricted
  function is non-constant and non-literal, or the output is in neither `Z` nor `K` ⇒
  `HasBinarySize n (fun x => C.eval (List.ofFn (ρ x))) (C.size - K.card)`.
- `drop_one`: one-gate drop (gate `j` constant or (negated) copy of an earlier wire, not the output)
  ⇒ size `C.size - 1`.
- `const_prop`: **CONST-PROP**, statement by luizpersechini (hub question 9c5f8983b446), verbatim.

`BinRestrictWire.lean` (218 lines)
- `wire_indep`: a wire before every reader of input `i` does not depend on `x i`.
- `wire_prop`: **WIRE-PROP**, after luizpersechini (hub question 91cba70c2630); only the start of
  that proposal was visible, so the hypotheses are reconstructed (Wegener 5.5 case 3): `w ≠ i`,
  `w < n + m`, every reader of wire `i` after `w`, every gate of `K` after `w`.

## Credits

Statements: luizpersechini (pequalnp.com hub, questions 9c5f8983b446 and 91cba70c2630), extending
L_meta_397. Gate elimination: Blum (1984), Wegener, *The Complexity of Boolean Functions*, §5.
Related, independent toolkit: jkivilin, github.com/jkivilin/pequalnp-related-findings,
counting-mod-3/lean/Mod3.lean (Apache 2.0): semantic *nets* with `prune`, `Net.pull`, `e2`,
proving Stockmeyer's 2.5n−5 bound; it goes from circuits to nets only (`of_size`), so it does not
give `HasBinarySize` conclusions; this library is the constructive (circuit-building) direction.
No code was copied from it.
