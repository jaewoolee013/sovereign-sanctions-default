"""Exact rational sensitivity check. Run with python3 -B checks/retention.py."""
from fractions import Fraction as F
d,A,X,theta,tau,delta,L=F(41,2),F(53,2),4,F(1,2),1,30,F(13,4)
def sequence(mu,b):
    k=tau*d/2+mu*(A-d)
    h=(tau-12*mu)/8
    H=lambda x:x*(k+h*x)
    S=lambda x:theta*x*x/2
    assert k>0 and k+2*h*X>0 and 0<b<X
    assert H(b)==27 and H(X)==43 and H(0)==0
    u=S(b)/H(b)
    z=(S(X)-S(b))/(H(X)-H(b))
    Q=lambda t:delta*t + max(S(b)-H(b)*t,S(X)-H(X)*t)-max(0,S(b)-H(b)*t)
    U=max(Q(0),Q(u))
    print("mu",mu,"b",b,"u",u,"z",z,"U",U,"U-L",U-L,"Q(z)",Q(z))
    assert Q(z)<L
    intercepts=[L,L+S(b),S(b),S(X)]
    slopes=[0,-H(b),delta-H(b),delta-H(X)]
    cutoffs=sorted({F(0)}|{(a-c)/(e-f) for a,f in zip(intercepts,slopes)
        for c,e in zip(intercepts,slopes) if e!=f and (a-c)/(e-f)>=0})
    tests=sorted(set(cutoffs+[t+(v-t)/2 for t,v in zip(cutoffs,cutoffs[1:])]+[cutoffs[-1]+1]))
    for priority in [False,True]:
        states=[]
        for t in tests:
            scores=[a+e*t for a,e in zip(intercepts,slopes)]
            top=max(scores)
            state=('R' if top in scores[:2] else '')+('D' if (top==scores[3] or
                  (not priority and top==scores[2])) else '')
            if state in ['R','D'] and (not states or states[-1]!=state):
                states.append(state)
        print("priority",priority,"sampled sole labels","".join(states))
        assert ('DR' in ''.join(states)) == (U>L)
    return U>L
assert sequence(F(1),F(2))
assert not sequence(F(19,180),F(5,2))
print('OK')
