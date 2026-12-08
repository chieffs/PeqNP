import itertools, random, math, numpy as np, json
from scipy.optimize import milp, LinearConstraint, Bounds
exec(open('cex.py').read().split('import sys')[0])
def pattern(n,t):
    rows=[]
    for R in itertools.combinations(range(n),t):
        for C in itertools.combinations(range(n),t):
            v=np.zeros(n*n)
            for i in R:
                for j in C: v[i*n+j]=1
            rows.append(v)
    res=milp(c=np.ones(n*n),constraints=LinearConstraint(np.array(rows),lb=1),integrality=np.ones(n*n),bounds=Bounds(0,1))
    return [(k//n,k%n) for k in range(n*n) if res.x[k]>0.5]
out={}
for n,r in [(7,3),(8,4)]:
    E=pattern(n,r+1); random.seed(7)
    for trial in range(50):
        U=[[random.randint(1,9) for _ in range(r)] for _ in range(n)]
        V=[[random.randint(1,9) for _ in range(n)] for _ in range(r)]
        B=[[sum(U[i][t]*V[t][j] for t in range(r)) for j in range(n)] for i in range(n)]
        A=[row[:] for row in B]
        for (i,j) in E: A[i][j]+=random.randint(1,30)
        if allminors(A,n) and rank(B)<=r:
            ch=sum(A[i][j]!=B[i][j] for i in range(n) for j in range(n))
            print(n,r,"trial",trial,"changes",ch,"claim",round(n*n/(2*r)*math.log2(n/r),2),"E",E,flush=True)
            out[f"{n},{r}"]={"A":A,"B":B,"U":U,"V":V,"E":E}; break
    else: print(n,r,"no success")
json.dump(out,open('cex_big.json','w'))
