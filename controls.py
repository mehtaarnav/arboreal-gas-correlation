"""Exact small-graph controls: edge enumeration vs partition DP."""
from collections import defaultdict
from fractions import Fraction
from random import Random
from math import prod

def controls(m,n,r,c,s,z,x,y):
    def weight(i,j):
        if (i,j) in ((0,0),(1,1)): return 1
        if i==0: return s[j]
        if j==1 and i>=2: return z[i-2]
        return r[i-1]*c[j]
    edges=[(i,m+j,1 if (i,j)==(0,0) else 2 if (i,j)==(1,1) else 0,weight(i,j))
           for i in range(m) for j in range(n)]
    counts=[0]*4
    def walk(k,labels,cls,w):
        if k==len(edges):
            counts[cls]+=w
            return
        i,j,mark,v=edges[k]
        walk(k+1,labels,cls,w)
        if labels[i]!=labels[j]:
            a,b=labels[i],labels[j]
            walk(k+1,tuple(a if t==b else t for t in labels),cls|mark,w*v)
    walk(0,tuple(range(m+n)),0,1)
    initial=frozenset(frozenset([i]) for i in range(m))
    dp={(initial,0):1}
    for j in range(n):
        nxt=defaultdict(int)
        for (p,cls),v in dp.items():
            for mask in range(1<<m):
                S={i for i in range(m) if mask>>i&1}
                touched=[b for b in p if b&S]
                if any(len(b&S)>1 for b in touched): continue
                p2=(p-frozenset(touched))|frozenset([frozenset().union(*touched)]) if touched else p
                flags=(1 if j==0 and 0 in S else 0)|(2 if j==1 and 1 in S else 0)
                nxt[p2,cls|flags]+=v*prod(weight(i,j) for i in S)
        dp=nxt
    assert counts==[sum(v for (_,k),v in dp.items() if k==cls) for cls in range(4)]
    A,B,C,D=counts
    R=B*C-A*D
    lower=s[1]*r[0]*c[0]*prod((1+s[j]+c[j]*sum(r))**2 for j in range(2,n))
    assert R>=lower>0
    Z=A+x*B+y*C+x*y*D
    cov=Fraction(-x*y*R,Z*Z)
    assert cov<0
    return R,lower,cov

if __name__=='__main__':
    rng=Random(63)
    cases=0
    for m in range(2,6):
        for n in (2,3):
            for _ in range(6):
                r=[rng.randint(1,7) for _ in range(m-1)]
                c=[rng.randint(1,7) for _ in range(n)]
                s=[rng.randint(1,7) for _ in range(n)]
                z=[rng.randint(1,11) for _ in range(m-2)]
                controls(m,n,r,c,s,z,rng.randint(1,7),rng.randint(1,7))
                cases+=1
    R,L,cov=controls(5,4,[2,3,5,7],[1,2,3,5],[11,13,17,19],[31,37,41],23,29)
    print(f'PASS {cases+1} exact controls; m=5 n=4: R={R}, lower={L}, covariance={cov}')
