import json
import os
import platform
import random
from collections import Counter
from itertools import product

from binary_zeros import prepare
from phase_cert import verify
from small_prover import make


def emit(**event):
    print("::orx:: "+json.dumps(event),flush=True)


def check(a,b,x,y,m):
    data = prepare(a,b,x,y,m)
    desc, reason = verify(data, make(data))
    seen = {}
    oracle = []
    state = x%m, y%m
    while state not in seen:
        seen[state] = len(oracle)
        oracle.append(state[0] == 0)
        state = state[1], (a*state[0]+b*state[1]) % m
    mu = seen[state]
    cycle = len(oracle)-mu
    assert not desc.period or cycle % desc.period == 0
    for n in range(max(mu,desc.cutoff)+cycle):
        assert desc.contains(n) == oracle[n if n < mu else mu+(n-mu)%cycle]
    return reason


if __name__ == "__main__":
    seed = 20261208
    rng = random.Random(seed)
    print(json.dumps(dict(seed=seed, exhaustive_max=10, python=platform.python_version(),
                          platform=platform.platform(), commit=os.getenv("ORX_COMMIT"))))
    counts = Counter()
    emit(phase="exhaustive", step=0, of=10, unit="moduli")
    for m in range(1,11):
        for args in product(range(m),repeat=4):
            counts[check(*args,m)] += 1
        emit(step=m,m={"checked":sum(counts.values())})
    moduli = [12,15,16,18,21,24,25,27,32,35,45,49,63,81,125]
    emit(phase="structured",step=0,of=len(moduli)+1,unit="batches")
    for i,m in enumerate(moduli,1):
        for _ in range(100):
            counts[check(*(rng.randrange(-m,m) for _ in range(4)),m)] += 1
        emit(step=i,m={"checked":sum(counts.values())})
    # Direct closed-form oracle u_n=n-target. Full orbit would have 2^128 terms.
    target = 2**126 + 12345
    data = prepare(-1,2,-target,1-target,2**128)
    cert = make(data)
    desc, reason = verify(data,cert)
    assert (desc.period,desc.residue)==(2**128,target)
    assert all(counts[key] for key in ("hit","singular_miss","prime_miss","lift_miss","crt_miss"))
    emit(step=len(moduli)+1,m={"checked":sum(counts.values())+1})
    print(json.dumps(dict(summary=True,oracle_instances=sum(counts.values()), outcomes=counts,
                          deep_exponent=128, deep_period=desc.period, deep_phase=desc.residue,
                          deep_certificate=cert, mismatches=0)))
