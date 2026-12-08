"""All maximal all-0 rectangles (A rows, B cols) of the 31x31 table: formal concepts of the 'zero' relation,
by Close-by-One. Prints count and area histogram; saves those with area >= MIN.  usage: concepts.py MIN out.json"""
import sys, json
ROWS = [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
n = 31; FULL = (1 << n) - 1
Z = [FULL & ~r for r in ROWS]                    # zero columns of each row
colZ = [sum(1 << i for i in range(n) if Z[i] >> j & 1) for j in range(n)]   # zero rows of each column
MIN = int(sys.argv[1])
def cols_of(A):
    B = FULL
    a = A
    while a:
        b = a & -a; B &= Z[b.bit_length() - 1]; a ^= b
    return B
def rows_of(B):
    A = FULL
    b = B
    while b:
        x = b & -b; A &= colZ[x.bit_length() - 1]; b ^= x
    return A
pc = lambda x: bin(x).count('1')
out, hist = [], {}
def cbo(A, B, y):
    ar = pc(A) * pc(B)
    hist[ar] = hist.get(ar, 0) + 1
    if ar >= MIN: out.append((A, B))
    for j in range(y, n):
        if A >> j & 1: continue
        B2 = B & Z[j]
        if not B2: continue
        A2 = rows_of(B2)
        if (A2 & ((1 << j) - 1)) != (A & ((1 << j) - 1)): continue   # canonicity
        cbo(A2, B2, j + 1)
sys.setrecursionlimit(10000)
cbo(rows_of(FULL), FULL, 0)
print('concepts', sum(hist.values()), 'max area', max(hist), 'kept', len(out))
print(sorted(hist.items())[-15:])
json.dump(out, open(sys.argv[2], 'w'))
