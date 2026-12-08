"""Direct finite-ring and matrix audits of exceptional dyadic branching."""
from itertools import combinations
from math import gcd, lcm
from unittest.mock import patch
import json
import os
import platform

import dyadic
from prime_cover import identity
from slope_lattice import scaled_phases, slope


def event(**fields):
    print("::orx:: " + json.dumps(fields), flush=True)


def divmod_binary(a,b):
    q = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        q |= 1 << shift
        a ^= b << shift
    return q,a


def order_x(poly):
    val, degree, count = 1, poly.bit_length()-1, 0
    while True:
        val <<= 1
        if val >> degree:
            val ^= poly
        count += 1
        if val == 1:
            return count
        assert count < 1 << degree


def multiply_mod(x,y,poly):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x.bit_length() == poly.bit_length():
            x ^= poly
        y >>= 1
    return out


def pow_mod(x,n,poly):
    out = 1
    while n:
        if n & 1:
            out = multiply_mod(out,x,poly)
        x = multiply_mod(x,x,poly)
        n >>= 1
    return out


def frobenius_orbit(x,poly):
    vals = []
    val = x
    while val not in vals:
        vals.append(val)
        val = multiply_mod(val,val,poly)
    assert val == x
    return vals


def controls():
    # sin(2*pi*n/3)/sin(2*pi/3) plus a positive scaled cubic recurrence.
    cubic = dyadic.terms((1,1,0),(1,1,1),180)
    observed = [(0,1,-1)[n%3]+(v << n) for n,v in enumerate(cubic)]
    coeff,state,_ = dyadic.minimal(observed[:10],5)
    assert dyadic.terms(coeff,state,len(observed)) == observed
    assert min(observed)>0
    log = []
    original = dyadic.tail_matrix

    def traced(c,p,e,singular):
        value = original(c,p,e,singular)
        log.append((len(c),2*value[1]))
        return value

    with patch.object(dyadic,"tail_matrix",traced):
        output = dyadic.isolate(coeff,state,167,kernel="samples")
    assert log[:2] == [(5,6),(3,14)]
    assert output.witness is None and all(observed[n] for n in output.candidates)
    # Independently reconstruct the zero-mod-six phase before the second event.
    sub,ini,_ = dyadic.minimal(observed[:60:6],5)
    assert len(sub)==3 and slope(sub)==6
    sub2,_,_ = dyadic.minimal(scaled_phases(sub,ini,slope(sub))[0],3)
    step = 2*original(identity(3)[1:]+(sub2,),2,1,False)[1]
    assert step==14
    return dict(first_path=log[:2],layers=[2,3],stride=6*step,
                rank_drops=output.stats["rank_drops"],bound=167)


def main():
    print(json.dumps(dict(commit=os.getenv("ORX_COMMIT"),python=platform.python_version(),
                          platform=platform.platform(),seed=None)),flush=True)
    irreducibles = []
    orders = {}
    bins = []
    tested = 0
    event(phase="orders",step=0,of=12,unit="degrees")
    for m in range(1,13):
        excess = composite = equality = 0
        for f in range((1<<m)+1,1<<(m+1),2):
            n = order_x(f)
            rem, factors = f, []
            for g in irreducibles:
                if 2*(g.bit_length()-1) > rem.bit_length()-1:
                    break
                while True:
                    quo,rest = divmod_binary(rem,g)
                    if rest:
                        break
                    factors.append(g)
                    rem = quo
            if rem>1:
                factors.append(rem)
            if factors == [f]:
                irreducibles.append(f)
                orders[f] = n
            # Validate factor-based order independently against direct enumeration.
            maximal = max(factors.count(g) for g in set(factors))
            odd = lcm(*(orders[g] for g in factors))
            assert n == odd << (maximal-1).bit_length()
            if 2*n == 1<<m:
                equality += 1
            if 2*n > 1<<m:
                excess += 1
                composite += len(factors)>1
                deg = [g.bit_length()-1 for g in factors]
                assert maximal==1 and min(deg)>=2
                assert all(orders[g]==(1<<(g.bit_length()-1))-1 for g in factors)
                assert all(gcd(i,j)==1 for i,j in combinations(deg,2))
            tested += 1
        bins.append(dict(degree=m,exceptional=excess,composite=composite,equality=equality))
        event(step=m,m={"tested":tested})
    event(phase="frobenius",step=0,of=8,unit="degrees")
    powers = collapsed_primitive = same_orbit_bounds = 0
    for f in range(1,9):
        for poly in (g for g in irreducibles if g.bit_length()==f+1):
            alpha = divmod_binary(2,poly)[1]
            roots = frobenius_orbit(alpha,poly)
            assert len(roots)==f
            for stride in range(1,33):
                gamma = pow_mod(alpha,stride,poly)
                orbit = frobenius_orbit(gamma,poly)
                images = {pow_mod(z,stride,poly) for z in roots}
                assert images == set(orbit)
                ordgamma = orders[poly]//gcd(stride,orders[poly])
                if ordgamma == (1<<len(orbit))-1:
                    if len(images)==f:
                        assert ordgamma==orders[poly] and gcd(ordgamma,stride)==1
                    else:
                        collapsed_primitive += 1
                powers += 1
            if orders[poly]==(1<<f)-1:
                for j in range(1,f):
                    ratio = pow_mod(alpha,(1<<j)-1,poly)
                    expected = ((1<<f)-1)//((1<<gcd(f,j))-1)
                    assert pow_mod(ratio,expected,poly)==1
                    assert all(pow_mod(ratio,n,poly)!=1 for n in range(1,expected) if expected%n==0)
                    assert expected**2 > 1<<f
                    same_orbit_bounds += 1
        event(step=f,m={"tested":tested+powers})
    event(phase="path",step=0,of=1,unit="recurrences")
    path = controls()
    assert sum(row["composite"] for row in bins)>0 and collapsed_primitive>0
    event(step=1,m={"tested":tested+powers+1})
    print(json.dumps(dict(summary=True,companions=tested,by_degree=bins,powers=powers,
                          collapsed_primitive=collapsed_primitive,same_orbit_bounds=same_orbit_bounds,
                          path=path,mismatches=0)),flush=True)


if __name__ == "__main__":
    main()
