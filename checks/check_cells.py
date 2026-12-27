"""Exact slack check for QR02.Oil.Cells. No external library required."""
from fractions import Fraction as Q

def f(x):
    return 65*x/4 - 11*x*x/8

def certify(negative=False):
    jobs = [
        (2,20,Q(31,10),'RDR', [(0,2),(Q(1,27),4),(1,0)]),
        (1,20,Q(2),'DRD', [(0,4),(Q(1,8),0),(1,1)]),
        (2,10,Q(2),'DR', [(0,4),(1,0)])]
    slacks=[]
    for b,delta,claim,word,choices in jobs:
        b=Q(b)
        assert 0 < claim/16 < 1
        if not negative:
            print('H,L', f(b)<=43-delta, delta<=f(b), 'word', word)
        for (eta,x),r in zip(choices,word):
            eta=Q(eta)
            def pay(x,r):
                x=Q(x)
                return x*x/4+(claim if r=='R' else 0)-eta*(1+f(x)+(delta if r=='R' else 0))
            opp = [pay(k,'D') for k in (b,4)] if r=='R' else [pay(k,'R') for k in (0,b)]
            slack = pay(x,r)-eta/100-max(opp)
            if negative:
                slack -= Q(1)
            if slack<=0:
                raise ValueError('certificate rejected')
            slacks.append(slack)
            print(f'  eta {eta}, witness {x}{r}, slack {slack}')
    print('min slack',min(slacks))
if __name__=='__main__':
    certify()
    try:
        certify(True)
    except ValueError:
        print('one-unit downward corruption rejected')
    else:
        raise RuntimeError('missing rejection')
