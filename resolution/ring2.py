import sys
from collections import defaultdict
r=int(sys.argv[1]); k=r; m=2*r; W=r-2
N=[]
for v in range(k*m):
    l=[(v//m)*m+(v%m+1)%m]
    if (v%m)%2==0 and v//m+1<k: l.append(v+m)
    if (v%m)%2==1 and 1<=v//m: l.append(v-m)
    N.append(l)
F=[frozenset({(0,True)}),frozenset({(1,False)})]
F+=[frozenset({(w,False)}|{(y,True) for y in N[w]}) for w in range(len(N))]
F+=[frozenset({(w,True)}|{(y,False) for y in N[w]}) for w in range(len(N))]
known={}; idx=defaultdict(list)
def add(c,p):
    if c in known: return False
    known[c]=p
    for l in c: idx[l].append(c)
    return True
for c in F: add(c,None)
queue=list(known)
qi=0
while qi<len(queue) and frozenset() not in known:
    a=queue[qi]; qi+=1
    for (x,s) in a:
        for b in list(idx[(x,not s)]):
            pos,neg=(a,b) if s else (b,a)
            c=(pos-{(x,True)})|(neg-{(x,False)})
            if len(c)>W or c in known: continue
            if any((y,not t) in c for (y,t) in c): continue
            add(c,(pos,neg,x)); queue.append(c)
    if qi%20000==0: print('processed',qi,'known',len(known),flush=True)
if frozenset() not in known: print('saturated, no refutation at width',W,'clauses',len(known),flush=True); sys.exit(1)
need=[]; seen=set()
st=[(frozenset(),0)]
while st:
    c,ph=st.pop()
    if ph==0:
        if c in seen: continue
        seen.add(c); st.append((c,1)); p=known[c]
        if p: st.append((p[1],0)); st.append((p[0],0))
    else: need.append(c)
print('REFUTATION width',W,'steps',sum(1 for c in need if known[c]),flush=True)
import pickle; pickle.dump((N,F,known,need),open('ring%d.pkl'%r,'wb'))
