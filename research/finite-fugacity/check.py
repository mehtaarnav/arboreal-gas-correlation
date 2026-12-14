"""Exact finite-fugacity checks; standard library only.

Guo's connected-subgraph witness is used through matroid duality (the
complements are independent sets of a cographic matroid, NOT graph forests).
"""
from fractions import Fraction as Q
from itertools import combinations


def sectors(n, edges, w, connected=False):
    """All inclusion sums by exact superset zeta transform.
    w are integer numerator weights with per-edge denominator supplied as pairs.
    Common denominator omitted. connected=True accepts cyclic connected sets.
    """
    m=len(edges); a=[0]*(1<<m)
    for mask in range(1<<m):
        root=list(range(n)); count=n; val=1; cycle=False
        def find(u):
            while root[u]!=u: u=root[u]
            return u
        for i,(u,v) in enumerate(edges):
            if mask>>i&1:
                val*=w[i][0]; u,v=find(u),find(v)
                if u==v: cycle=True
                else: root[u]=v; count-=1
            else: val*=w[i][1]
        if (count==1 if connected else not cycle): a[mask]=val
    if connected: a.reverse() # complement gives independent sets of dual
    for i in range(m):
        step=1<<i
        for start in range(0,len(a),2*step):
            for j in range(start,start+step): a[j]+=a[j+step]
    return a


def covnum(a,i,j,one=0,zero=0):
    """Numerator of conditional covariance, inclusion/exclusion for zero mask."""
    def z(mask):
        return sum((-1)**s.bit_count()*a[mask|one|s]
                   for s in submasks(zero))
    x,y=1<<i,1<<j
    return z(x|y)*z(0)-z(x)*z(y)


def submasks(mask):
    s=mask
    while True:
        yield s
        if not s: return
        s=(s-1)&mask


def report(a,m,e,f,rank):
    # Mark-exclusive sectors under the original weights, which cancel in odds.
    E,F=1<<e,1<<f; D=a[E|F]; B=a[E]-D; C=a[F]-D
    A=a[0]-B-C-D
    theta=Q(A*D,B*C)-1
    print('odds excess:', float(theta))
    cond_bad=[]; other_bad=[]; spectral_fail=[]; bounds=[]
    p=[]; cross=Q(0)
    for g in range(m):
        if g in (e,f): continue
        G=1<<g
        for i,j,k in [(e,f,g),(e,g,f),(f,g,e)]:
            for state in [0,1]:
                if covnum(a,i,j,one=(1<<k) if state else 0,zero=0 if state else (1<<k))>0:
                    cond_bad.append((i,j,k,state))
        if covnum(a,e,g)>=0 or covnum(a,f,g)>=0: other_bad.append(g)
        q=Q(a[G]-a[G|E]-a[G|F]+a[G|E|F],A)
        b=Q(a[G|E]-a[G|E|F],B); c=Q(a[G|F]-a[G|E|F],C)
        if q:
            x=1-b/q; y=1-c/q
            assert 0<=x<=1 and 0<=y<=1 or theta<=0 or cond_bad
            # Principal 3x3 determinant (K_ef=-theta).
            det=1-theta*theta-x*x-y*y-2*theta*x*y
            if det<0: spectral_fail.append(g)
            if theta>0 and q<1:
                cross+=q*(x+y)
                bounds.append(q/(2-q))
                if not cond_bad: assert theta<=q*x*y/(1-q)
        p.append(q)
    print('conditional positive covariances in marked triples:',cond_bad)
    print('background edges not strictly negative to both marks:',other_bad)
    print('negative 3x3 normalized Hessian determinants:',spectral_fail)
    if theta>0 and not cond_bad:
        assert not other_bad and not spectral_fail
        assert theta<=min(bounds)
        s=sum(p)
        assert s<=rank
        assert theta<=s/(2*(m-2)-s)
        print('minimum per-edge bound:',float(min(bounds)))
        print('rank/sum bound:',float(s/(2*(m-2)-s)))
        gs=[g for g in range(m) if g not in (e,f)]
        def bg_pair(i,j):
            G=(1<<i)|(1<<j)
            return Q(a[G]-a[G|E]-a[G|F]+a[G|E|F],A)
        var=s+2*sum(bg_pair(i,j) for i,j in combinations(gs,2))-s*s
        h=s-var
        assert cross*cross<=2*(1-theta)*h
        rational=h/(h+8*sum(q*(1-q) for q in p)**2)
        assert theta<=rational
        print('combined rational bound:',float(rational))
    print('marginal covariance:',float(Q(covnum(a,e,f),a[0]**2)))


def main():
    # 0,1,2 = u1,u2,u3; 3,4,5 = w1,w2,w3; 6=x,7=y.
    edges=[(i,j) for i in range(3) for j in range(3,6)]
    edges += [(6,2),(6,0),(6,1),(7,3),(7,4),(7,5),(0,1),(6,7)]
    weights=[(1,100)]*10+[(1,10000)]*5+[(1,100),(1,10000)]
    a=sectors(8,edges,weights,connected=True)
    assert covnum(a,15,16)>0
    report(a,17,15,16,10)
    # Forest controls, integer/rational weights; all marked pairs must be safe.
    e4=list(combinations(range(4),2)); b=sectors(4,e4,[(i+1,2) for i in range(6)])
    assert all(covnum(b,i,j)<=0 for i,j in combinations(range(6),2))
    print('weighted K4 forest control: PASS')


if __name__=='__main__': main()
