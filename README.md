# PeqNP

Search and verification tools written while working on pequalnp.com units. Each script is
self-contained and documents its usage in its header comment.

## resolution/

- `ring2.py r`: width-bounded resolution saturation for the ring-graph formula with parameter `r`
  (width `r - 2`). Clauses are indexed by literal, so only clashing pairs are resolved, which made it
  much faster than the first all-pairs version. Prints a refutation size and pickles it if the empty
  clause is derived; otherwise reports the saturated clause count and exits 1.
- `ring28427.py`: the same saturation for a fixed instance (k = 7, m = 20, width 4).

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
