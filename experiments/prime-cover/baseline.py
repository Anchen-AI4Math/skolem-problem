"""Full-state orbit versus finite-precision progressions, including singular cubics."""
from collections import Counter
from itertools import product
from math import gcd, lcm
import json
import os
import platform
import random
from time import perf_counter
from tracemalloc import start, stop, get_traced_memory
from prime_cover import solve


def event(**fields):
    print("::orx:: "+json.dumps(fields),flush=True)


def check(coeff,initial,p,e,stats):
    q = p**e
    cover = solve(coeff,initial,p,e)
    state = tuple(x%q for x in initial)
    seen = {}
    hits = []
    while state not in seen:
        seen[state] = len(hits)
        hits.append(state[0]==0)
        state = state[1:] + (sum(x*y for x,y in zip(coeff,state))%q,)
    pre = seen[state]
    cycle = len(hits)-pre
    horizon = max(cover.cutoff,pre)+lcm(cycle,*(step for _,step in cover.classes))
    assert all((r-s)%gcd(h,k) for i,(r,h) in enumerate(cover.classes) for s,k in cover.classes[i+1:])
    expected = 0
    for n in range(horizon):
        want = hits[n if n<pre else pre+(n-pre)%cycle]
        assert cover.count(n,n+1) == want
        expected += want
    assert cover.count(0,horizon)==expected
    d = len(coeff)
    assert cover.peak_classes_per_branch <= max(1,(d-1 if p>d else 2*(d-1)))
    stats["inputs"] += 1
    stats["singular"] += coeff[0]%p==0
    stats["positions"] += horizon
    stats["max_branch_width"] = max(stats["max_branch_width"],cover.peak_classes_per_branch)


def delayed(s):
    odd = 3**(2*s+1)
    q = 3*odd
    coeff = (64+2*q,-84,21+q)
    initial = (-odd,9-odd,225-odd+q)
    before = solve(coeff,initial,3,2*s+1)
    after = solve(coeff,initial,3,2*s+2)
    assert before.cutoff == after.cutoff == 0
    assert before.classes == ((0,3**s),) and not after.classes
    return after.tree_nodes


def planted():
    p, e = 5, 72
    q = p**e
    g = 6
    indices = [5*((1<<60)+1),5*((1<<90)+2)]
    roots = [pow(g,n,q) for n in indices]
    coeff = (g**3,-(g+g*g+g**3),1+g+g*g)
    initial = tuple((g**i-roots[0])*(g**i-roots[1])%q for i in range(3))
    start()
    t = perf_counter()
    cover = solve(coeff,initial,p,e)
    seconds = perf_counter()-t
    _,peak = get_traced_memory()
    stop()
    expected = tuple((n,p**(e-3)) for n in indices)
    assert cover.classes == expected and cover.peak_classes_per_branch == 2
    return dict(precision=e,modulus_bits=q.bit_length(),largest_phase_bits=indices[1].bit_length(),
                classes=len(expected),tree_nodes=cover.tree_nodes,seconds=seconds,peak_python_bytes=peak)


if __name__=="__main__":
    seed = 20261208
    print(json.dumps(dict(seed=seed,python=platform.python_version(),platform=platform.platform(),
                          commit=os.getenv("ORX_COMMIT"))))
    stats = Counter()
    event(phase="exhaustive",step=0,of=3,unit="precisions")
    # All binary coefficient and state vectors of length 3, lifted as integers.
    for e in range(1,4):
        for vector in product(range(2),repeat=6):
            check(vector[:3],vector[3:],2,e,stats)
        event(step=e,m={"tested":stats["inputs"]})
    rng = random.Random(seed)
    configs = [(2,3,4),(3,2,3),(3,3,3),(5,2,3),(3,2,4),(2,4,1)]
    event(phase="mixed",step=0,of=len(configs),unit="batches")
    for i,(p,e,d) in enumerate(configs,1):
        for _ in range(24):
            values = [rng.randrange(-p**e,p**e+1) for _ in range(2*d)]
            check(values[:d],values[d:],p,e,stats)
        event(step=i,m={"tested":stats["inputs"]})
    event(phase="structured",step=0,of=5,unit="families")
    delayed_nodes = []
    for i,s in enumerate((1,2,5,16),1):
        delayed_nodes.append(delayed(s))
        event(step=i,m={"tested":stats["inputs"]+2*i})
    case = planted()
    event(step=5,m={"tested":stats["inputs"]+9})
    print(json.dumps(dict(summary=True,small=stats,delayed_nodes=delayed_nodes,
                          planted=case,mismatches=0)))

