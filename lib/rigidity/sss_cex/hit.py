import itertools, math, sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def h(n,t,tl=60):
    rows=[]
    for R in itertools.combinations(range(n),t):
        for C in itertools.combinations(range(n),t):
            v=np.zeros(n*n)
            for i in R:
                for j in C: v[i*n+j]=1
            rows.append(v)
    A=np.array(rows)
    res=milp(c=np.ones(n*n),constraints=LinearConstraint(A,lb=1),integrality=np.ones(n*n),bounds=Bounds(0,1),options={"time_limit":tl,"disp":False})
    return res.fun, res.status, (res.mip_dual_bound if hasattr(res,'mip_dual_bound') else None)
for n,r in [(4,2),(5,3),(6,3),(7,3),(8,3),(8,4)]:
    if math.log2(n)<=r<=n/2:
        v=h(n,r+1); print(n,r,"hit",v,"claim",round(n*n/(2*r)*math.log2(n/r),2),flush=True)
