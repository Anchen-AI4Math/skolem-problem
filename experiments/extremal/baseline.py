"""Test exact maximal projective order, classifier, and finite-window obstruction."""
import json
import os
import platform
from math import gcd
from time import perf_counter

from extremal import maximum_period, rank, sharp_coefficients
from phase_cert import T, power
from small_prover import factor


def event(**fields):
    print("::orx:: "+json.dumps(fields), flush=True)


def fib_windows():
    limit = 1023
    # Monotone search: once z(m)>N+1, m passes every smaller bound as well.
    least = [None] * (limit+1)
    covered = -1
    m = 0
    while covered < limit:
        m += 1
        z = rank(1,1,m)
        assert z <= 2*m
        right = min(limit,z-2)
        for n in range(covered+1,right+1):
            least[n] = m
            assert 2*m > n+1
        covered = max(covered,right)
    # Exact integers through N=32 provide an independent divisibility oracle.
    x, y = 1, 1
    values = []
    for n in range(33):
        values.append(x)
        x, y = y, x+y
        expected = next(j for j in range(1,least[n]+1) if all(v%j for v in values))
        assert expected == least[n]
    return {str(n):least[n] for n in (0,10,58,59,298,299,1023)}


def planted():
    s = 5**40 * 7**25
    m = 6*s
    a,b = sharp_coefficients(s)
    order = 2*m
    assert power(T,order,a,b,m)[1] == 0
    for p in (2,3,5,7):
        assert power(T,order//p,a,b,m)[1] != 0
    assert maximum_period(((2,1),(3,1),(5,40),(7,25))) == order
    return m.bit_length()


if __name__ == "__main__":
    print(json.dumps(dict(python=platform.python_version(), platform=platform.platform(),
                          commit=os.getenv("ORX_COMMIT"))))
    start = perf_counter()
    tested = 0
    equality = []
    largest = 128
    event(phase="extrema",step=0,of=largest,unit="moduli")
    for m in range(1,largest+1):
        best = 0
        for a in range(m):
            if gcd(a,m) == 1:
                for b in range(m):
                    best = max(best,rank(a,b,m))
                    tested += 1
        assert best == maximum_period(factor(m))
        assert best <= 2*m
        sharp = best == 2*m
        assert sharp == (m%6 == 0 and gcd(m//6,6) == 1)
        if sharp:
            equality.append(m)
            assert rank(*sharp_coefficients(m//6),m) == best
        if m%8 == 0:
            event(step=m,m={"tested":tested})
    event(phase="windows",step=0,of=1024,unit="windows")
    least = fib_windows()
    event(step=1024,m={"tested":tested})
    event(phase="witness",step=0,of=1,unit="orders")
    bits = planted()
    event(step=1,m={"tested":tested})
    print(json.dumps(dict(summary=True, pairs=tested, moduli=largest, equality=equality,
                          windows=1024, least_moduli=least, witness_bits=bits,
                          seconds=perf_counter()-start, mismatches=0)))

