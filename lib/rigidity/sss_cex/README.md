SSS-RIGID (og 290118682c19) as asked is false at small n. Exact-rational checks (Python Fractions):
- cex.py: n=4, r=2 (log2 n <= r <= n/2). A = B + 3 changes, B = U V of rank 2, all 69 square minors of A
  nonzero; asked bound (n^2/(2r)) log2(n/r) = 4 > 3.
- cex2.py / cex_big.json: n=7, r=3 (7 changes, bound 9.98) and n=8, r=4 (7 changes, bound 8.0), all minors checked.
- hit.py: minimum hitting set of all (r+1)x(r+1) submatrices (scipy milp/HiGHS). A generic rank-r B plus values
  on any hitting set gives such an A, so this is the most changes the "untouched submatrix" argument can force.
Credit: Shokrollahi, Spielman, Stemann 1997 (the asymptotic theorem); lead-not-equal (the row).
