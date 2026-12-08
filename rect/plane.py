"""PG(2,5) in coordinates, matched to the cyclic 31x31 table of L-meta-10008/10009; its collineations
(PGL(3,5), order 372000) as row/column permutations of the table.  Library + self-test."""
import itertools, random
q = 5
ROWS = [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
N = 31
M = [[(ROWS[i] >> j) & 1 for j in range(N)] for i in range(N)]      # M[i][j] = 1: row i incident with column j
def norm(v):
    for c in v:
        if c % q:
            inv = pow(c, q - 2, q); return tuple(x * inv % q for x in v)
PTS = sorted({norm(v) for v in itertools.product(range(q), repeat=3) if any(v)})
pid = {p: i for i, p in enumerate(PTS)}
dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % q
# lines are also normalized vectors (dual); point p on line l iff p.l = 0
INC = [[int(dot(p, l) == 0) for l in PTS] for p in PTS]
# rows of M play 'points' or 'lines'? find a bijection rows->coordinate points, cols->coordinate lines
def find_iso():
    # backtracking with incidence-preserving partial maps
    rowmap, colmap = {}, {}
    rows_order = list(range(N))
    used_p, used_l = set(), set()
    def consistent(i, p):
        for i2, p2 in rowmap.items():
            pass
        return True
    # build via a frame: rows are points. two rows share exactly one column.
    # greedy: map row 0 to point 0, then extend by propagation over columns.
    import sys
    sys.setrecursionlimit(10000)
    rows_of_col = [[i for i in range(N) if M[i][j]] for j in range(N)]
    cols_of_row = [[j for j in range(N) if M[i][j]] for i in range(N)]
    pts_of_line = [[a for a in range(N) if INC[a][b]] for b in range(N)]
    lines_of_pt = [[b for b in range(N) if INC[a][b]] for a in range(N)]
    def ok():
        for i, a in rowmap.items():
            for j, b in colmap.items():
                if M[i][j] != INC[a][b]: return False
        return True
    def rec():
        if len(rowmap) == N and len(colmap) == N: return True
        # pick an unmapped column with most mapped rows (or row)
        best = None
        for j in range(N):
            if j in colmap: continue
            k = sum(1 for i in rows_of_col[j] if i in rowmap)
            if best is None or k > best[0]: best = (k, 'c', j)
        for i in range(N):
            if i in rowmap: continue
            k = sum(1 for j in cols_of_row[i] if j in colmap)
            if best is None or k > best[0]: best = (k, 'r', i)
        _, kind, x = best
        if kind == 'c':
            for b in range(N):
                if b in used_l: continue
                colmap[x] = b; used_l.add(b)
                if all(M[i][x] == INC[a][b] for i, a in rowmap.items()) and rec(): return True
                del colmap[x]; used_l.discard(b)
        else:
            for a in range(N):
                if a in used_p: continue
                rowmap[x] = a; used_p.add(a)
                if all(M[x][j] == INC[a][b] for j, b in colmap.items()) and rec(): return True
                del rowmap[x]; used_p.discard(a)
        return False
    assert rec()
    return [rowmap[i] for i in range(N)], [colmap[j] for j in range(N)]
R2P, C2L = find_iso()
P2R = {a: i for i, a in enumerate(R2P)}; L2C = {b: j for j, b in enumerate(C2L)}
def mat_mul_vec(A, v): return tuple(sum(A[r][c] * v[c] for c in range(3)) % q for r in range(3))
def det(A):
    return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0]) + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])) % q
def inv_T(A):
    # lines transform by the inverse transpose: l -> (A^-1)^T l
    d = det(A); di = pow(d, q - 2, q)
    cof = [[((A[(r+1)%3][(c+1)%3]*A[(r+2)%3][(c+2)%3] - A[(r+1)%3][(c+2)%3]*A[(r+2)%3][(c+1)%3]) * di) % q for c in range(3)] for r in range(3)]
    return cof   # cofactor matrix / det = (A^-1)^T
def perm_of(A):
    """row permutation and column permutation of the table induced by the matrix A"""
    B = inv_T(A)
    rp = [P2R[pid[norm(mat_mul_vec(A, PTS[R2P[i]]))]] for i in range(N)]
    cp = [L2C[pid[norm(mat_mul_vec(B, PTS[C2L[j]]))]] for j in range(N)]
    return rp, cp
def is_aut(rp, cp): return all(M[rp[i]][cp[j]] == M[i][j] for i in range(N) for j in range(N))
if __name__ == '__main__':
    random.seed(1)
    ok = 0
    for _ in range(200):
        A = [[random.randrange(q) for _ in range(3)] for _ in range(3)]
        if det(A) == 0: continue
        rp, cp = perm_of(A); ok += is_aut(rp, cp)
    print('isomorphism found; random matrices giving table automorphisms:', ok)
    print('transpose is also a symmetry (the plane is self-dual)?', any(all(M[i][j] == M[(a*j+b)%N][(a*i+b)%N] for i in range(N) for j in range(N)) for a in range(1, N) for b in range(N)))
