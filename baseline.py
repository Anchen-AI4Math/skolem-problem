"""Cross-check dyadic isolation against integer scans, rank collapse, and large known indices."""
import json
import os
import platform
import random
from itertools import product
from time import perf_counter
from dyadic import decide, isolate, terms


def event(**fields):
    print("::orx:: "+json.dumps(fields),flush=True)


def check(a,v,n,stats,rng):
    seq = terms(a,v,n+1)
    zeros = {i for i,y in enumerate(seq) if y==0}
    answer = isolate(a,v,n)
    if answer.witness is None:
        assert zeros.issubset(answer.candidates)
        assert len(set(answer.candidates)) == len(answer.candidates)
        assert all(0<=i<=n for i in answer.candidates)
    else:
        assert answer.witness in zeros
    # Reproducible random stream; adversarial false candidates are checked below separately.
    assert decide(a,v,n,rng) == bool(zeros)
    stats["inputs"] += 1
    for key in ("mixed","rank_drops","fractional"):
        stats[key] += answer.stats[key]
    stats["terms"] += len(seq)


def large(rng):
    target = (1<<60)+43
    g = 256
    cases = []
    a,v = (-g*g,2*g),(-target,g*(1-target))
    ans = isolate(a,v,target)
    assert ans.witness is None and ans.candidates == (target,)
    assert decide(a,v,target,rng)
    cases.append(dict(kind="scaled double root",bits=target.bit_length(),**ans.stats))
    # (n-target)(1+2^n), with a mixed spectrum and an actual large zero.
    a = (-4,12,-13,6)
    v = tuple((n-target)*(1+2**n) for n in range(4))
    ans = isolate(a,v,target)
    assert ans.witness is None and ans.candidates == (target,) and ans.stats["mixed"]
    assert decide(a,v,target,rng)
    cases.append(dict(kind="mixed true zero",bits=target.bit_length(),**ans.stats))
    # n-target+2^n is strictly increasing and crosses zero between 89 and 90.
    target = (1<<90)+47
    a = (2,-5,4)
    v = tuple(n-target+2**n for n in range(3))
    assert 89+2**89<target<90+2**90
    ans = isolate(a,v,target)
    assert ans.witness is None and ans.candidates == (target,)
    assert not decide(a,v,target,rng)
    cases.append(dict(kind="mixed false candidate",bits=target.bit_length(),**ans.stats))
    return cases


if __name__=="__main__":
    seed = 20261208
    rng = random.Random(seed)
    verification_rng = random.Random(seed+1)
    print(json.dumps(dict(seed=seed,python=platform.python_version(),platform=platform.platform(),
                          commit=os.getenv("ORX_COMMIT"))))
    stats = dict(inputs=0,terms=0,rank_drops=0,fractional=0,mixed=0)
    event(phase="exhaustive",step=0,of=3,unit="coefficients")
    for i,a0 in enumerate((-1,0,1),1):
        for a1,x,y in product((-1,0,1),repeat=3):
            check((a0,a1),(x,y),48,stats,verification_rng)
        event(step=i,m={"tested":stats["inputs"]})
    event(phase="mixed",step=0,of=4,unit="orders")
    for d in range(1,5):
        for j in range(24):
            a = tuple(rng.randint(-4,4) for _ in range(d))
            v = tuple(rng.randint(-8,8) for _ in range(d))
            n = rng.choice((0,1,12,60,173))
            check(a,v,n,stats,verification_rng)
        event(step=d,m={"tested":stats["inputs"]})
    event(phase="structured",step=0,of=4,unit="batches")
    # Fractional slope both with and without rank loss.
    for a,v in [((2,0),(1,1)),((2,2),(1,3)),((2,1,-2),(5,-1,9)),
                ((-2,1,2),(1,4,4)),((0,0,0),(5,7,9))]:
        check(a,v,300,stats,verification_rng)
    event(step=1,m={"tested":stats["inputs"]})
    start = perf_counter()
    cases = large(verification_rng)
    for i in range(3):
        event(step=i+2,m={"tested":stats["inputs"]+i+1})
    print(json.dumps(dict(summary=True,small=stats,large=cases,large_seconds=perf_counter()-start,
                          mismatches=0)))

