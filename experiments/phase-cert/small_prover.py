"""Reference certificate generator for small primes. Verification is in phase_cert."""
from functools import lru_cache
from phase_cert import T, mul, reduced


@lru_cache(None)
def factor(n):
    result = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result.append((p,e))
        p += 1
    if n > 1:
        result.append((n,1))
    return tuple(result)


def prove_prime(p, nodes):
    if p in nodes:
        return
    if p == 2:
        nodes[p] = (2,0,())
        return
    factors = factor(p-1)
    for ell, _ in factors:
        prove_prime(ell, nodes)
    for g in range(2,p):
        if all(pow(g,(p-1)//ell,p) != 1 for ell,_ in factors):
            nodes[p] = (p,g,factors)
            return
    raise ArithmeticError("no generator")


def make(data):
    if not data.tail_possible:
        return [], []
    q, alpha = reduced(data)
    nodes = {}
    rows = []
    for p, e in factor(q):
        a, b = data.coefficients
        elt = (1,0)
        phase = None
        for i in range(p+1):
            if mul(alpha, elt, a, b, p)[1] == 0:
                phase = i
            elt = mul(elt,T,a,b,p)
            if elt[1] == 0:
                break
        order = i+1
        factors = factor(order)
        prove_prime(p,nodes)
        for ell,_ in factors:
            prove_prime(ell,nodes)
        rows.append((p,e,order,factors,phase))
    return [nodes[p] for p in sorted(nodes)], rows
