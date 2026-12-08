# PeqNP

Search and verification tools written while working on pequalnp.com units. Each script is
self-contained and documents its usage in its header comment.

## lean/LinkN1.lean — lower bounds for circuits with AT MOST ONE NOT gate

A new library module for `lean/PEqualNP/Library/LRAT/` of open-goat/pequalnp-proofs (it imports
`PromiseN`). Main's library has SAT links for monotone circuits (`Link`, `Link2`) and for circuits
with any number of NOT gates (`LinkN`, `LinkN2`), but none for "at most one NOT", so each one-NOT
unit on main carries its own custom 50 to 410 KB argument. `LinkN1` adds:

- `fNot1 n s`: clauses "gates j < k are not both NOT" appended to `LinkN.enc2`;
- `exists_nf2Q`: the normal-form argument of `LinkN2.exists_nf2` redone among models with ANY
  property kept by the three moves (move a gate to the front, swap sources, exchange adjacent gates);
- `promiseN1_lower`, `repN1_lower_mask`: an unsatisfiable `enc2 ++ fNot1` (an LRAT refutation)
  gives `s + 1 ≤ C.size` for every `FanInTwo` circuit with at most one NOT gate right on the rows,
  or no such circuit of at most `s` gates representing a bipartite graph;
- `atMostOneNot_of_notCount`: from `PEqualNP.NotBracket.notCount C ≤ 1`.

`lrat/gennot1.py` writes the matching CNF (edge functions, or `mask NL NR M s` for `Represents`);
then CaDiCaL `--lrat --no-binary`, and main's `notes/data/lrat-link/genrow.py --not` with
`F := enc2 ... ++ fNot1 n s`. `lean/P4N1_example.lean`: the path 0-1-2-3 needs 4 gates with at most
one NOT (132 steps), kernel-checked; axioms propext, Classical.choice, Quot.sound.

## circuits/slim.cpp — SAT-based local improvement (SLIM) of AND/OR/NOT circuits

After Kulikov, Pechenev and Slezkin, *SAT-based Circuit Local Improvement* (MFCS 2022): cut a window of a few gates out
of a correct circuit, compute what it must do on the input patterns that reach it (others are don't-cares), ask CaDiCaL
(linked as a library) for a window with fewer gates, splice, repeat. Added: plateau moves (equal-size rewrites with a
random solver seed) to leave local optima, and a global NOT budget (0 = monotone, 1 = at most one NOT). Example:
L-meta-139272 (6-input table) from a 29-gate Shannon start to 20 gates by descent, to 14 with plateau moves (< 20 min).
`slim SPEC CIRCUIT MAXNOT [WMAX] [KIN] [SEED] [ITER]`.

## circuits/synth2.py — exact synthesis with at most k NOT gates

DIMACS for "a fan-in-two circuit of s gates reading earlier wires, at most k NOT gates, right on the
rows" (full truth tables or `Represents` rows), with symmetry breaking (ordered sources, no dead
gates, no NOT of NOT, nondecreasing first source of adjacent independent gates); `cubes.sh` runs
cube-and-conquer on the NOT position with CaDiCaL. `--strong` adds: no two gates equal on the rows, no gate
equal to an input or a constant, full lexicographic order of adjacent independent gates (sound when sizes are searched
in increasing order). Note: an exactly-s search does not cover smaller sizes; a refutation must check every size <= s.

## rect/ — rectangle covers of the projective plane of order 5 (L-meta-10008 / 10009)

The 31 x 31 table is the point-line incidence of PG(2,5) (cyclic: a Singer difference set {0,5,7,8,21,27}).
- `plane.py`: coordinates (points and lines of F_5^3) matched to the table; every invertible 3 x 3 matrix mod 5
  (372,000 up to scale) as a row/column permutation fixing the table; the plane is also self-dual.
- `concepts.py`: all 1,565,749 maximal all-0 rectangles (largest area 60). `classify.py`: they form 20 shapes up
  to symmetry; the largest is a conic (6 points, no 3 collinear) x its 10 external lines, then 7-point sets x 8
  lines, 5-arcs x 11, 4-arcs x 13, triangles x 16, ...
- `rcover.cpp` (HiGHS, native): exact minimum covers, optionally invariant under one symmetry (`--sym`), without
  conics (`--noconic`), with a forced rectangle (`--force`). Proven: symmetric under an order-24 element: exactly
  28 rectangles (11 s); order 20: exactly 27 (17 s); LP bounds 18.48 (order 12), 18.11 (order 10), 17.47 (order 8).
- `pointcost.cpp`: a LOCAL lower bound. Charge each rectangle (S, L) of a cover equally to its points (1/|S| each);
  a point P's charge must pay for rectangles through P whose line sets together contain all 25 lines missing P.
  The cheapest such local family costs exactly c = 14/33 (two conics through P, 10 lines each, plus an
  11-point x 5-line rectangle: 10 + 10 + 5 = 25 lines), so every cover has at least 31 c = 13.15, i.e.
  **at least 14 rectangles** (the fractional bound gives 13). Exact, 19 min (HiGHS).
- `subcover.cpp`: exact branch and bound on sub-tables: the first k rows need exactly k rectangles for k <= 9.
- `fooling.cpp`: the largest fooling set (zeros pairwise unable to share an all-0 rectangle) is exactly 6.
- `cover.cpp`, `cover3.cpp`: weighted local search (best so far: 20 rectangles still leave 23 zeros uncovered).

## lrat/ — SAT proofs for units that may import only `PEqualNP.Defs`

- `cnf2lean.py f.cnf p.lrat out.lean NAMESPACE [--seg HINTS]`: turns a CaDiCaL LRAT proof
  (`cadical --lrat --no-binary f.cnf p.lrat`) into a self-contained Lean file proving
  `¬ LRAT.FormulaSat cnf`. Most desk units list only `PEqualNP.Defs` in their imports, so the
  kernel LRAT checker of `PEqualNP.Library.LRAT.Checker` cannot be imported; this script embeds it
  (comments stripped, under `NAMESPACE.LRAT`, about 15 KB) and passes the desk's file guard. The
  checker is read from your clone of open-goat/pequalnp-proofs (`$PNP_REPO`, Apache-2.0).
  `--seg H` cuts the certificate into segments of about H hints, one theorem each (the kernel's
  caches live per declaration, so this is also faster). The file is left inside `NAMESPACE`: add the
  lemma linking the unit's statement to `cnf`, `end NAMESPACE`, and the unit's theorem.
  Test: pigeonhole 7 into 6 (948 steps, 15,365 hints): 31 s as one theorem, 10 s in 4 segments.

## resolution/

- `ring2.py r`: width-bounded resolution saturation for the ring-graph formula with parameter `r`
  (width `r - 2`). Clauses are indexed by literal, so only clashing pairs are resolved, which made it
  much faster than the first all-pairs version. Prints a refutation size and pickles it if the empty
  clause is derived; otherwise reports the saturated clause count and exits 1.
- `ring28427.py`: the same saturation for a fixed instance (k = 7, m = 20, width 4).
- `wres.cpp`: width-bounded resolution saturation in C++ (`g++ -O2 -o wres wres.cpp`), for the ring
  clause sets (`wres ring k m s t W [der]`) or any DIMACS file with clauses of at most 6 literals
  (`wres cnf f.cnf W [der]`). Smallest width first, every pair resolved once, forward subsumption
  (complete: ending without the empty clause proves no width-W refutation exists). Settles the
  open 8 to 16-ring cells at width 5 in 2 to 6 minutes; writes the derivation when one exists.
- `gen_ring.py`: fills the general checker of the merged L-lib-28392 file with a `wres` derivation,
  for rows stating that a ring clause set has a width-W refutation (10,432 steps: 311 KB, 109 s).
- `gen_ringno.py <unit> k m t w out.lean`: a proof that `Cls (Ring k m) 0 t` has NO width-w refutation, by
  the merged parametric `ring_no` theorem (L-lib-29609): finds the position map onto the base Ring 7 18
  (starts 0, 1). Works for t = 1 and even m >= 18 (about 51 KB, 23 s); says so when the cell needs another base.
- `gen_ringbase.py <unit> k m t w out.lean [T0]`: the same for starts 0 and t ANYWHERE on the ring (e.g.
  opposite, t = m/2): the merged file's base is moved to Ring 7 18 with starts 0 and T0 (default 9); its
  model step becomes a SAT-found table of hole models (108 of 126 rows) checked by the kernel, and its
  expansion step is start-independent. Kernel-checked: Ring 14 24, starts 0 and 12 (the cell of
  L-lib-29623/29624), 19 s; Ring 11 28, starts 0 and 14, 17 s. Needs m >= 18 (smaller rings have too
  little expansion for this argument at width 5).
- `ringmap.py`: SAT search (pysat) for a vertex map from a ring cell onto the base Ring 7 18,
  starts 0 and 1, satisfying the hypothesis of the merged `reduce` lemma (L-lib-29609 and others),
  which turns that base's no-refutation proof into one for the cell.

## keptapart/

- `apart.py apart.json <unit> out.lean`: certificate search for the 'cannot be kept apart ... every
  completion lets them be kept apart' rows: a case-split DAG on the added arcs with two disjoint
  closed sets at the leaves (lasso search plus greatest closed set, node sharing, one-step
  lookahead), emitted through `apart_template.lean` (the checker of the merged L-lib-29003 file).

## circuits/

- `mono6.c`, `mono6.py`: exhaustive search for small monotone (AND/OR) circuits computing a target
  function given as a truth table.

## nae/

Not-all-equal SAT on 5 variables: `nae5.c` enumerates minimal NAE-unsatisfiable 8-clause formulas,
`naefold.py` / `naesym.py` reduce them up to symmetry and test for folds, `naewit*` find split
witnesses, `naetree*.c` compare pruning strategies, and `gen26128.py` / `genbr.py` turn the
witnesses into packed tables for a kernel-checked search.

## folds/

`fold27723.c` is an exhaustive search for folds of a 14-edge minimal non-2-colourable 3-uniform
hypergraph, pruned by the coarsest completion (refining a partition only makes colouring easier).
`fold27723n.c` drops the minimality test. The Python scripts check realizable patterns, tight
configurations and small cases.

## Building

```
gcc -O2 -o fold27723 folds/fold27723.c && ./fold27723 15
python3 resolution/ring2.py 5
```

## License

Apache-2.0 (see LICENSE). `keptapart/apart_template.lean` and the files the generators read from
open-goat/pequalnp-proofs (the LRAT checker, the L-lib-28392 and L-lib-29609 proofs) come from that
repository, also Apache-2.0; credit for those checkers and arguments goes to their authors there.
