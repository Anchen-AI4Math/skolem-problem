"""Disjoint modular zero classes of any integer recurrence at finite p-adic precision."""
from dataclasses import dataclass
from math import gcd, isqrt


def identity(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def matmul(a, b, m):
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) % m for col in cols) for row in a)


def matvec(a, v, m):
    return tuple(sum(x*y for x,y in zip(row,v)) % m for row in a)


def matpow(a, n, m):
    result = identity(len(a))
    while n:
        if n & 1:
            result = matmul(result, a, m)
        a = matmul(a, a, m)
        n //= 2
    return result


def linear(a, x, b, y, m):
    return tuple(tuple((a*v+b*w) % m for v,w in zip(row,other)) for row,other in zip(x,y))


def tail_matrix(c, p, e, singular):
    d, q = len(c), p**e
    unit = identity(d)
    base = matpow(c, d, p) if singular else unit
    h = 1
    product = matmul(base,c,p)
    while product != base:
        product = matmul(product,c,p)
        h += 1
    if not singular:
        return c, h, 0, unit
    # This starting lift commutes with c even before the idempotent refinement.
    proj = matpow(c, ((d+h-1)//h)*h, q)
    known = 1
    while known < e:
        square = matmul(proj,proj,q)
        proj = linear(3,square,-2,matmul(square,proj,q),q)
        known *= 2
    lifted = linear(1,matmul(c,proj,q),1,linear(1,unit,-1,proj,q),q)
    return lifted, h, d*e, proj


def interpolate(delta, state, p, e, b):
    """Compute the normalized-stride polynomial mod p^e in the monomial basis."""
    q = p**e
    out = [0]*(2*e)
    falling = [1]
    unit_factorial, valuation = 1, 0
    for j in range(2*e):
        coefficient = state[0] * pow(p,b*j-valuation,q) * pow(unit_factorial,-1,q) % q
        if coefficient:
            for i,term in enumerate(falling):
                out[i] = (out[i]+coefficient*term) % q
        state = matvec(delta,state,q)
        falling = [((falling[i-1] if i else 0) - j*(falling[i] if i<len(falling) else 0)) % q
                   for i in range(len(falling)+1)]
        multiplier = j+1
        while multiplier % p == 0:
            multiplier //= p
            valuation += 1
        unit_factorial = unit_factorial*multiplier % q
    return out


def evaluate(poly, x, m):
    result = 0
    for coeff in reversed(poly):
        result = (result*x + coeff) % m
    return result


def translate(poly, z, p, m):
    # Horner substitution x=z+p*y; discard trailing zero coefficients.
    result = []
    for coeff in reversed(poly):
        result = [((coeff if i==0 else p*result[i-1])
                   + (z*result[i] if i<len(result) else 0)) % m for i in range(len(result)+1)]
        while result and not result[-1]:
            result.pop()
    return result


def balls(poly,p,q):
    pending = [(poly,q,0,1)]
    result = []
    nodes = 0
    while pending:
        poly,modulus,offset,step = pending.pop()
        nodes += 1
        content = gcd(modulus,*poly)
        if content == modulus:
            result.append((offset,step))
            continue
        modulus //= content
        poly = [c//content for c in poly]
        while poly and not poly[-1]:
            poly.pop()
        for z in range(p):
            if evaluate(poly,z,p) == 0:
                child = translate(poly,z,p,modulus)
                pending.append((child,modulus,offset+step*z,step*p))
    return result,nodes


@dataclass(frozen=True)
class Cover:
    cutoff: int
    prefix: tuple
    classes: tuple
    stride: int
    peak_classes_per_branch: int
    tree_nodes: int

    def count(self, start, stop):
        """Count zero terms for start <= n < stop."""
        if not 0 <= start <= stop:
            raise ValueError("invalid interval")
        prefix = sum(start<=n<stop for n in self.prefix)
        lo = max(start,self.cutoff)
        if lo >= stop:
            return prefix
        return prefix + sum((stop-1-r)//period - (lo-1-r)//period for r,period in self.classes)


def solve(coefficients, initial, p, e):
    if p < 2 or any(p%i == 0 for i in range(2,isqrt(p)+1)) or e<1:
        raise ValueError("expected a prime p and positive precision e")
    d, q = len(coefficients), p**e
    if not d or len(initial) != d:
        raise ValueError("coefficient and initial vectors must have equal positive length")
    unit = identity(d)
    c = unit[1:] + (tuple(v%q for v in coefficients),)
    a,h,cutoff,proj = tail_matrix(c,p,e,coefficients[0]%p == 0)
    b = 2 if p == 2 else 1
    if p==2:
        h *= 2
    state = tuple(v%q for v in initial)
    prefix = []
    for n in range(cutoff):
        if state[0] == 0:
            prefix.append(n)
        state = matvec(c,state,q)
    # Use the stable projection at absolute index zero for precision certificates.
    state = matvec(proj,initial,q)
    scale = p**b
    diff = linear(1,matpow(a,h,q*scale),-1,unit,q*scale)
    if any(value%scale for row in diff for value in row):
        raise ArithmeticError("stride does not linearize the tail")
    delta = tuple(tuple(value//scale for value in row) for row in diff)
    classes = []
    peak = nodes = 0
    for r in range(h):
        local,visited = balls(interpolate(delta,state,p,e,b),p,q)
        peak = max(peak,len(local))
        nodes += visited
        for offset,step in local:
            period = h*step
            classes.append(((r+h*offset)%period,period))
        state = matvec(a,state,q)
    return Cover(cutoff,tuple(prefix),tuple(sorted(classes)),h,peak,nodes)

