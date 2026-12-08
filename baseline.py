"""Cross-check extraction, full answers and residual classes with finite-state oracles."""
from collections import Counter
from itertools import product
import json
import os
import platform
import random
from time import perf_counter
import tracemalloc

from binary_zeros import finish, prepare
from phase_cert import T, combine, mul, reduced
from ramified import decompose
from small_prover import factor
from smooth import solve


def event(**fields):
    print("::orx:: " + json.dumps(fields), flush=True)


def oracle_part(a, b, modulus, cutoff):
    selected = 1
    for p, e in factor(modulus):
        elt = T
        order = 1
        while elt[1]:
            elt = mul(elt, T, a, b, p)
            order += 1
        if all(prime <= cutoff for prime, _ in factor(order)):
            selected *= p**e
    return selected


def check(args, stats):
    a, b, x, y, m = args
    data = prepare(*args)
    full = finish(data)
    previous = decompose(*args)
    remaining = previous.residual
    for cutoff in (2, 3, 5):
        result = solve(*args, cutoff)
        stats["queries"] += 1
        if previous.answer is None:
            want = oracle_part(a, b, previous.residual, cutoff)
            assert result.extracted == want and result.residual * want == previous.residual
            assert remaining % result.residual == 0
            remaining = result.residual
        if result.answer is not None:
            assert result.answer == full
            stats[f"complete_S{cutoff}"] += 1
            if previous.answer is None:
                stats[f"newly_complete_S{cutoff}"] += 1
        else:
            q = result.residual
            c, v = reduced(data)[1]
            rest = finish(prepare(a, b, v, c + b*v, q))
            assert rest.cutoff == 0
            both = combine(result.relative_class, (rest.residue, rest.period)) if rest.period else None
            if both is None:
                assert full.period == 0
            else:
                r, d = both
                assert (full.period, full.residue) == (d, (r + data.cutoff) % d)


def edges():
    mixed = []
    for cutoff, expected in [(2, 25), (3, 25*49), (11, 25*49*23)]:
        m = 25*49*23
        res = solve(-2, 3, -3, -2, m, cutoff)
        assert res.extracted == expected and res.residual == m//expected
        assert (res.answer is not None) == (cutoff == 11)
        mixed.append([cutoff, res.extracted, res.residual])
    for m, pair in [(5,(0,4)), (17,(1,8)), (85,(0,0))]:
        res = solve(-2, 3, -35, -34, m, 2)
        assert (res.answer.residue, res.answer.period) == pair
    h = 1000000007 * 1000000009
    g = h - 1
    m = h**16
    target = (1 << 750) + 20261208
    k = pow(g, target, m)
    tracemalloc.start()
    start = perf_counter()
    res = solve(-g, g+1, 1-k, g-k, m, 2)
    duration = perf_counter() - start
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    assert (res.answer.residue, res.answer.period) == (target, 2*h**15)
    assert res.seed_modulus == h and res.residual == 1
    return dict(mixed=mixed, conflict_modulus=85, bits=m.bit_length(),
                phase_bits=target.bit_length(), trials=res.trials, lifts=res.smooth_lifts,
                seconds=duration, peak_python_bytes=peak)


if __name__ == "__main__":
    seed = 20261208
    print(json.dumps(dict(seed=seed, python=platform.python_version(),
                          platform=platform.platform(), commit=os.getenv("ORX_COMMIT"))))
    stats = Counter()
    event(phase="exhaustive", step=0, of=10, unit="moduli")
    for m in range(1,11):
        for a,b,x,y in product(range(m), repeat=4):
            check((a,b,x,y,m), stats)
        event(step=m, m={"tested":stats["queries"]})
    rng = random.Random(seed)
    moduli = (45,72,75,85,105,125,175,225,315,385)
    event(phase="mixed", step=0, of=len(moduli), unit="batches")
    for i,m in enumerate(moduli,1):
        for _ in range(60):
            check(tuple(rng.randrange(-m,m) for _ in range(4)) + (m,),stats)
        event(step=i,m={"tested":stats["queries"]})
    event(phase="edges",step=0,of=1,unit="suite")
    special = edges()
    event(step=1,m={"tested":stats["queries"]+7})
    print(json.dumps(dict(summary=True, small=stats, edges=special, mismatches=0)))

