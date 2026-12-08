"""Compare composite lifting with full finite orbits and known-target witnesses."""
from collections import Counter
from itertools import product
from math import gcd
import json
import os
import platform
import random

from binary_zeros import prepare
from phase_cert import mul, power, reduced, verify
from small_prover import make
from ramified import decompose


def event(**fields):
    print("::orx:: "+json.dumps(fields),flush=True)


def check(a,b,x,y,m,stats):
    result = decompose(a,b,x,y,m)
    data = prepare(a,b,x,y,m)
    reference,_ = verify(data,make(data))
    seen = {}
    pattern = []
    state = (x%m,y%m)
    while state not in seen:
        seen[state] = len(pattern)
        pattern.append(state[0]==0)
        state = state[1],(a*state[0]+b*state[1])%m
    mu = seen[state]
    period = len(pattern)-mu
    if result.answer is not None:
        assert result.answer == reference
        stats["complete"] += 1
    else:
        stats["residual"] += 1
        _,alpha = reduced(data)
        c,v = alpha
        q = result.residual
        rx,ry = v%q,(c+b*v)%q
        r,d = result.relative_class
        assert period%d == 0
    for n in range(max(mu,data.cutoff)+period):
        want = pattern[n if n<mu else mu+(n-mu)%period]
        if result.answer is not None:
            got = result.answer.contains(n)
        elif n<data.cutoff:
            got = bool(data.mask>>n & 1)
        else:
            got = (n-data.cutoff)%d==r and rx==0
            rx,ry = ry,(a*rx+b*ry)%q
        assert want == got
    stats["lifts"] += result.lifts
    stats["nonunit_slopes"] += result.nonunit_slopes


def large_case():
    # Known phase in a ramified odd modulus, with nonzero discriminant mod q.
    h = 1000000007*1000000009
    m = h**16
    a,b = h-1,2
    target = (1<<750)+20261208
    inverse_t = (-b*pow(a,-1,m)%m,pow(a,-1,m))
    c,x = power(inverse_t,target,a,b,m)
    assert mul((c,x),power((0,1),target,a,b,m),a,b,m)==(1,0)
    result = decompose(a,b,x,c+b*x,m)
    assert result.answer.period==m and result.answer.residue==target
    return dict(bits=m.bit_length(),phase_bits=target.bit_length(),lifts=result.lifts)


if __name__=="__main__":
    stats = Counter()
    seed=20261208
    print(json.dumps(dict(seed=seed,python=platform.python_version(),platform=platform.platform(),commit=os.getenv("ORX_COMMIT"))))
    event(phase="exhaustive",step=0,of=10,unit="moduli")
    for m in range(1,11):
        for args in product(range(m),repeat=4):
            check(*args,m,stats)
        event(step=m,m={"tested":stats["complete"]+stats["residual"]})
    rng=random.Random(seed)
    moduli=[16,27,45,72,75,81,125,135,225,315]
    event(phase="mixed",step=0,of=len(moduli),unit="batches")
    for i,m in enumerate(moduli,1):
        for _ in range(80):
            check(*(rng.randrange(-m,m) for _ in range(4)),m,stats)
        event(step=i,m={"tested":stats["complete"]+stats["residual"]})
    event(phase="edges",step=0,of=3,unit="cases")
    for i,(x,y,expected) in enumerate([(0,1,75),(15,121,0)],1):
        res=decompose(-1,8,x,y,225)
        assert res.answer.period==expected and res.nonunit_slopes==1
        check(-1,8,x,y,225,stats)
        event(step=i)
    large=large_case()
    event(step=3,m={"tested":stats["complete"]+stats["residual"]+1})
    print(json.dumps(dict(summary=True,small=stats,large=large,mismatches=0)))
