import itertools, random, math
from fractions import Fraction as Fr
def det(M):
    M=[[Fr(x) for x in r] for r in M]; n=len(M); d=Fr(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return Fr(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
def allminors(A,n):
    for k in range(1,n+1):
        for R in itertools.combinations(range(n),k):
            for C in itertools.combinations(range(n),k):
                if det([[A[i][j] for j in C] for i in R])==0: return False
    return True
def rank(M):
    M=[[Fr(x) for x in r] for r in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        p=next((r for r in range(rk,rows) if M[r][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for r in range(rows):
            if r!=rk and M[r][c]!=0:
                f=M[r][c]/M[rk][c]; M[r]=[a-f*b for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
import sys
n,r=4,2; E=[(0,0),(1,1),(2,2)]
random.seed(1)
for trial in range(1000):
    U=[[random.randint(1,4) for _ in range(r)] for _ in range(n)]
    V=[[random.randint(1,4) for _ in range(n)] for _ in range(r)]
    B=[[sum(U[i][t]*V[t][j] for t in range(r)) for j in range(n)] for i in range(n)]
    A=[row[:] for row in B]
    for (i,j) in E: A[i][j]+=random.randint(1,5)
    if allminors(A,n):
        print("U",U); print("V",V); print("B",B); print("A",A); print("rankB",rank(B),"changes",sum(A[i][j]!=B[i][j] for i in range(n) for j in range(n)))
        print("claimed bound", n*n/(2*r)*math.log2(n/r)); break
