"""Exact arithmetic for ownership and surplus. No external dependencies."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

def formulas(d,A,t,u):
    d,A,t,u=map(Q,(d,A,t,u))
    assert 0<d<A<4*d and 0<=t<=1 and 0<=u<=1
    h=A-d
    X=2*h/3
    w=2*h/5
    a=t*d/2+u*h
    q=t/8-3*u/2
    F=lambda x: a*x+q*x*x
    W=lambda x: h*x-5*x*x/4
    DF=lambda x: a+2*q*x
    assert DF(X)==t*(A+2*d)/6-u*h
    assert DF(w)==t*(A+4*d)/10-u*h/5
    if a==0:
        assert t==u==q==0
    m= -a/(2*q) if DF(X)<0 else X
    assert 0<m<=X
    for x in {Q(0),w,m,X,(w+m)/2,X/2}:
        p=d+x/2
        s=p
        c=2*d-p
        P=A-x
        U=lambda z: 2*d*z-z*z/2
        cs=U(c)-p*c-(U(d)-d*d)
        B=p*s-s*s/2-d*d/2
        T=(P-p)*x
        assert c>0 and P>=p and s-c==x
        assert B==d*x/2+x*x/8 and T==h*x-3*x*x/2
        assert F(x)==t*B+u*T
        assert W(x)==cs+B+T==U(c)-U(d)-(s*s-d*d)/2+P*x
        assert W(x)<=W(w) and F(x)<=F(m)
        assert A*x-x*x/2-P*x==x*x/2
        assert ((h-5*x/2)*DF(x)<0)==((a>0 and min(m,w)<x<max(m,w)) or (x==X and DF(X)>0))
    return X,w,m,F

def audit(d,A,b,eta,delta,theta,L,counters):
    d,A,b,eta,delta,theta,L=map(Q,(d,A,b,eta,delta,theta,L))
    a=A-d/2
    X=2*(A-d)/3
    F=lambda x:a*x-11*x*x/8
    H=lambda x:theta*x*x/2-eta*F(x)
    assert 0<=b<X and F(X)>F(b) and 0<theta<1 and delta>0 and eta>=0
    K=L-eta*delta
    M=max(Q(0),H(b))
    N=max(H(b),H(X))
    C=N-M
    y=Q(11,7)
    costR=Q(2,9)
    constant=-eta*(y-costR-delta)
    U=lambda x,R: theta*x*x/2+L*R-eta*(y+F(x)-costR-(1-R)*delta)
    candidates={'R0':U(Q(0),1),'Rb':U(b,1),'Db':U(b,0),'DX':U(X,0)}
    assert max(candidates.values())==constant+max(M+K,N)
    for i in range(1,6):
        r=b*i/6
        z=b+(X-b)*i/6
        assert F(r)<=F(b)<F(z)
        assert U(z,0)<max(candidates['Db'],candidates['DX'])
        if b: assert U(r,1)<max(candidates['R0'],candidates['Rb'])
    for openD in (True,False):
        winners={k[0] for k,v in candidates.items() if v==max(candidates.values()) and not(openD and k=='Db')}
        assert ('R' in winners)==(K>=C)
        assert ('D' in winners)==(K<=C and (not openD or H(X)>=H(b)))
        assert bool(winners)==(not openD or H(X)>=H(b) or K>=C)
        assert winners or K<0
        counters['open' if openD else 'closed',''.join(sorted(winners)) or 'no maximum']+=1
    return C

if __name__=='__main__':
    count=0
    counts=Counter()
    for d,A in [(Q(1),Q(1)+Q(k,5)) for k in range(1,15)]:
        for t,u in product([Q(i,6) for i in range(7)],repeat=2):
            formulas(d,A,t,u)
            count+=1
        X,w,m,F=formulas(d,A,1,1)
        for b,eta,delta,L in product([Q(k,5)*X for k in range(5)], [0,Q(1,10),Q(1,2),2], [Q(1,20),1],[0,Q(1,5),1]):
            if F(X)<=F(b): continue
            vals=[audit(d,A,b,eta,delta,Q(i,6),L,counts) for i in range(1,6)]
            for x,z in zip(vals,vals[1:]):
                assert x<=z and (not b or x<z)
    print('Ownership and surplus cases',count)
    for k,v in sorted(counts.items()): print(k,v)
    print('Exact checks passed')
