"""Enumerate all intersections of the four affine payoffs."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from independent import formulas

def envelope(X,b,F,delta,M):
    G,B=F(X),F(b)
    assert 0<=B<G and delta>0 and M>=0
    lines=[(M,Q(0)),(M+b*b,-B),(b*b,delta-B),(X*X,delta-G)]
    points={Q(0)}
    for (a,k),(c,j) in combinations(lines,2):
        if k!=j and (c-a)/(k-j)>=0: points.add((c-a)/(k-j))
    pts=sorted(points)
    tests=sorted(points|{(t+s)/2 for t,s in zip(pts,pts[1:])}|{pts[-1]+1})
    seq=[[],[]]
    for t in tests:
        vals=[a+t*k for a,k in lines]
        r=max(vals[:2])
        z=max(vals[2:])
        for priority in (False,True):
            actual={('R' if i<2 else 'D') for i,v in enumerate(vals)
                    if v==max(vals) and not (priority and i==2)}
            assert ('R' in actual)==(z<=r)
            assert ('D' in actual)==((max(r,vals[2])<=vals[3]) if priority else (r<=z))
            assert bool(not actual)==(priority and max(r,vals[3])<vals[2])
            label=''.join(sorted(actual)) or 'none'
            if not seq[priority] or seq[priority][-1]!=label: seq[priority].append(label)
    return seq

def has_DR(seq):
    return any(y=='D' and 'R' in seq[i+1:] for i,y in enumerate(seq))

def verify(d,A,b,delta,counts):
    X,_,_,F=formulas(d,A,1,1)
    B,G=F(b),F(X)
    if B>=G or delta<=0: return
    a=A-d/2
    u=b/(a-11*b/8)
    v=X/(a-11*X/8)
    z=(X*X-b*b)/(G-B)
    assert 0<=u<v<=z
    q0=X*X-b*b
    qu=X*X-u*(G-delta)
    qz=X*X-z*(G-delta)
    U=max(q0,qu)
    low=v*delta
    high=low+(v-u)*(G-delta)
    assert high==qu
    crit=sorted(set(x for x in (Q(0),b*b,q0,qu,qz,low,high) if x>=0))
    Ms=set(crit)|{(t+s)/2 for t,s in zip(crit,crit[1:])}|{crit[-1]+1}
    for M in Ms:
        for priority,seq in enumerate(envelope(X,b,F,delta,M)):
            actual=has_DR(seq)
            predicted=delta<G and M<U and (delta<B or M>qz or (priority and delta==B and M==qz))
            assert actual==bool(predicted),(d,A,b,delta,M,priority,seq)
            if low<M<high: assert actual
            pure=[s for s in seq if s in ('R','D')]
            changes=sum(x!=y for x,y in zip(pure,pure[1:]))
            assert changes<=(2 if priority else 3)
            if priority:
                assert not any(x=='D' and 'R' in pure[i+1:] and 'D' in pure[pure.index('R',i+1)+1:] for i,x in enumerate(pure))
            counts[priority,actual]+=1
    if G>delta:
        M=(low+high)/2
        for V in [Q(1,10**12),Q(1,2),Q(5)]:
            theta=min(Q(1,2),V/M)
            alpha=theta*M/(2*V)
            assert 0<theta<1 and 0<alpha<1 and alpha*V==theta*M/2
            for t,expected in [(u,'D'),(v,'R')]:
                eta=theta*t/2
                R=lambda x:theta*x*x/2+alpha*V-eta*F(x)
                D=lambda x:theta*x*x/2-eta*(F(x)-delta)
                if expected=='D': assert D(X)>max(D(b),R(b),R(Q(0)))
                else: assert R(Q(0))>max(D(b),D(X))

if __name__=='__main__':
    counts=Counter()
    for A in [Q(6,5),Q(8,5),Q(5,2),Q(15,4)]:
        X,_,_,F=formulas(1,A,1,1)
        for b in [X*Q(i,8) for i in range(8)]:
            B,G=F(b),F(X)
            for delta in {G/2,G,2*G,B/2,B,(G+B)/2,G-B}:
                verify(Q(1),A,b,delta,counts)
    for k,v in sorted(counts.items()): print('priority, D then R',k,v)
    X,_,_,F=formulas(1,Q(5,2),1,1)
    b=Q(1,4)
    for delta,M in [(Q(1,2),Q(19,20)),(Q(1,2),2),(F(b),b*b),(Q(1,2),Q(4,9))]:
        print('delta',delta,'M',M,'closed/open',envelope(X,b,F,delta,Q(M)))
    print('All checks passed')
