"""Exact-rational witness audit for QR02SwitchSharp / Examples / Zero / NoDebt.

These calculations use the same mathematical examples. For each
weight a single strictly feasible D or a feasible R beats the WHOLE opposite
closed branch. Its upper bound uses unmodified damage and cubic Bernstein
control values, split recursively over closed intervals as necessary.
Existence for all weights is a separate mathematical argument in Lean.
"""
from fractions import Fraction as F

E = F(1, 10**6)
# A row names a market, a coordinate of the threshold, the current cost
# difference, L, a word to check and weights. Index coordinates are
# export quantity x (linear), sqrt(x) (Bent), and export revenue (flat).
ROWS = [
  ("back3","lin",3,28,4,"RDRD",[0,F(1,10),F(1,2),2]),
  ("back2","lin",1,15,4,"DRD",[0,F(1,2),1]),
  ("back4","lin",3,20,4,"RDR",[0,F(1,10),1]),
  ("back5","lin",2,15,2,"DR",[0,1]),
  ("back6","lin",3,36,4,"RD",[0,1]),
  ("below","lin",3,37,4,"RD",[0,1]),
  ("noDebt","lin",3,1,0,"DR",[0,1]),
  ("b1","bent",F(1,2),F(3,4),F(1,4),"DRDR",[0,F(1,4),F(3,4),8]),
  ("b2","bent",F(1,2),1,F(2,5),"DRD",[0,F(1,4),2]),
  ("b3","bent",F(3,4),F(3,2),F(3,10),"RDR",[0,F(1,2),4]),
  ("b4","bent",F(3,4),2,F(3,10),"RD",[0,1]),
  ("f1","flat",F(1,2),1,F(3,2),"DRD",[0,1,3]),
  ("f2","flat",2,F(3,2),F(5,4),"RDR",[0,1,2]),
]
MARKETS = {
  "lin": (F(6), lambda u: u*(12-u), lambda u: 12-2*u),
  "bent": (F(1), lambda u: u*u*(4-u), lambda u: u*(8-3*u)),
  "flat": (F(3), lambda u: u, lambda u: F(1)),
}

def certify(name, kind, b, d, L, word, weights):
    b, d, L = map(F, (b,d,L))
    assert len(word) == len(weights)
    assert weights[0] >= 0 and all(x < y for x,y in zip(weights,weights[1:]))
    assert all(x != y for x,y in zip(word,word[1:]))
    cap, rho, drho = MARKETS[kind]
    a = 1 + rho(b)
    assert F(0) < b < cap and d > 0
    def damage(u):
        return u + max(0, min(E, a+E-u))**2/(2*E)

    smallest = None
    for label, eta in zip(word, weights):
        R, eta = label == "R", F(eta)
        def value(u, repay, adjusted):
            w = 1 + rho(u) + d*repay
            return 1 + u + L*repay - eta*(damage(w) if adjusted else w)

        options = [F(0),b] if R else [b+E/10,cap]
        best, witness = max((value(u,R,True),u) for u in options)
        assert (rho(witness) <= rho(b)) == R
        def gap(u):
            return best-value(u,not R,False)
        def prime(u):
            return eta*drho(u)-1

        def certificate(lo, hi, depth=0):
            v, w = gap(lo), gap(hi)
            if min(v,w) <= 0 or depth > 30:
                raise ValueError((name,label,eta,lo,hi,v,w))
            h = (hi-lo)/3
            m = min(v,v+h*prime(lo),w-h*prime(hi),w)
            if m > 0:
                return m, 1
            center=(lo+hi)/2
            p, c = certificate(lo,center,depth+1)
            q, e = certificate(center,hi,depth+1)
            return min(p,q), c+e

        slack, count = certificate(b,cap) if R else certificate(F(0),b)
        print(name,label,eta,"witness",witness,"slack>=",slack,"intervals",count)
        if smallest is None or slack < smallest:
            smallest=slack
    return smallest

if __name__=="__main__":
    margins=[certify(*params) for params in ROWS]
    print("PASS",len(ROWS),"economies",sum(len(x[-1]) for x in ROWS),"witnesses",
          "width",E,"least certified slack",min(margins))
    bad=list(ROWS[0])
    bad[-2]="DRDR"
    try:
        certify(*bad)
    except ValueError:
        print("NEGATIVE CONTROL rejected inverted back3 word")
    else:
        raise ValueError("deliberately wrong word passed")
