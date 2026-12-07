import sys
T=4427711
pts=[(i,j) for i in range(6) for j in range(i,6)]
IN=[sum(1<<p for p,(i,j) in enumerate(pts) if k in (i,j)) for k in range(6)]
tgt=sum(1<<p for p,(i,j) in enumerate(pts) if (T>>(6*i+j))&1)
K=int(sys.argv[1])
def dfs(ws,gates):
    if tgt in ws: return gates
    if len(gates)==K: return None
    n=len(ws); seen=set(ws)
    for a in range(n):
        for b in range(a+1,n):
            for op,v in (('and',ws[a]&ws[b]),('or',ws[a]|ws[b])):
                if v in seen: continue
                r=dfs(ws+[v],gates+[(op,a,b)])
                if r: return r
    return None
r=dfs(IN,[]); print(r, 'out wire', None if not r else 5+len(r))
