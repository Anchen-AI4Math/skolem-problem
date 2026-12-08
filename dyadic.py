"""Deterministic dyadic candidate extraction and a one-sided randomized bounded Skolem test."""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from random import SystemRandom

from sample_tree import partition, stable_contents, zero_classes
from prime_cover import identity, matpow, matvec, solve as cover, tail_matrix


def terms(coeff, initial, count):
    seq = list(initial[:count])
    k = len(coeff)
    while len(seq) < count:
        seq.append(sum(a*b for a,b in zip(coeff,seq[-k:])))
    return seq


def linear_system(matrix, rhs):
    """Gaussian elimination over Q, returning coefficients and the exact determinant."""
    n = len(rhs)
    rows = [list(map(Fraction,(*row,y))) for row,y in zip(matrix,rhs)]
    det = Fraction(1)
    for i in range(n):
        pivot = next((j for j in range(i,n) if rows[j][i]),None)
        if pivot is None:
            return None,0
        if pivot != i:
            rows[i],rows[pivot] = rows[pivot],rows[i]
            det = -det
        scale = rows[i][i]
        det *= scale
        rows[i] = [x/scale for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x,y in zip(rows[j],rows[i])]
    solution = [row[-1] for row in rows]
    if det.denominator != 1:
        raise ArithmeticError("nonintegral Hankel determinant")
    return solution,det.numerator


def minimal(samples, bound):
    """samples begins with 2*bound terms of an integral monic recurrence of order <=bound."""
    for k in range(bound,0,-1):
        matrix = [samples[i:i+k] for i in range(k)]
        coeff,det = linear_system(matrix,samples[k:2*k])
        if det:
            if any(x.denominator != 1 for x in coeff):
                raise ArithmeticError("minimal polynomial is not integral")
            return tuple(x.numerator for x in coeff),tuple(samples[:k]),det
    return (),(),0


def valuation(x):
    return (abs(x) & -abs(x)).bit_length()-1


@dataclass(frozen=True)
class Isolation:
    witness: int | None
    candidates: tuple
    stats: dict


def isolate(coefficients, initial, bound, *, kernel="polynomial"):
    if kernel not in ("samples","polynomial"):
        raise ValueError("unknown isolation kernel")
    d = len(coefficients)
    if d < 1 or d != len(initial) or bound < 0:
        raise ValueError("expected an order >=1 and a nonnegative inclusive bound")
    stats = dict(rank_drops=0,fractional=0,mixed=0,max_precision=0,max_depth=0,sample_nodes=0)
    candidates = []
    first = next((i for i,a in enumerate(coefficients) if a), d)
    for n in range(min(first,bound+1)):
        if initial[n]==0:
            return Isolation(n,(),stats)
    if first>bound or first==d:
        return Isolation(first if first<=bound else None,(),stats)

    def visit(coeff, initial, limit, shift, stride, depth):
        stats["max_depth"] = max(stats["max_depth"],depth)
        k = len(coeff)
        if not k:
            return shift
        slope = min(Fraction(valuation(a),k-i) for i,a in enumerate(coeff) if a)
        s,t = slope.numerator,slope.denominator
        stats["fractional"] += t>1
        raw = terms(coeff,initial,t*2*k)
        for r in range(min(t,limit+1)):
            local_limit = (limit-r)//t
            origin,spacing = shift+stride*r,stride*t
            sample = [raw[t*j+r] << (s*(2*k-1-j)) for j in range(2*k)]
            content = gcd(*sample)
            if content:
                sample = [v//content for v in sample]
            a,v,_ = minimal(sample,k)
            if len(a)<k:
                stats["rank_drops"] += 1
                witness = visit(a,v,local_limit,origin,spacing,depth+1)
                if witness is not None:
                    return witness
                continue
            if not any(x%2 for x in a):
                raise ArithmeticError("slope normalization left no unit eigenvalue")
            companion = identity(k)[1:]+(a,)
            singular = a[0]%2==0
            stats["mixed"] += singular
            _,base,_,_ = tail_matrix(companion,2,1,singular)
            h = 2*base
            samples = terms(a,v,2*k*h)
            retained = {}
            for z in range(min(h,local_limit+1)):
                reduced,state,det = minimal(samples[z::h],k)
                if len(reduced)<k:
                    stats["rank_drops"] += 1
                    witness = visit(reduced,state,(local_limit-z)//h,origin+spacing*z,spacing*h,depth+1)
                    if witness is not None:
                        return witness
                else:
                    retained[z] = valuation(det)
            if not retained:
                continue
            K = max(1,2*k-2)
            if kernel == "samples":
                contents = stable_contents(a,v,h,retained)
                precision = max(contents.values()) + K*(local_limit+1).bit_length() + (K-K.bit_count()) + 1
            else:
                precision = max(retained.values()) + K*(local_limit+1).bit_length() + 1
            stats["max_precision"] = max(stats["max_precision"],precision)
            cutoff = k*precision if singular else 0
            for n,value in enumerate(terms(a,v,min(cutoff,local_limit+1))):
                if n%h in retained and value==0:
                    return origin+spacing*n
            if cutoff>local_limit:
                continue
            if kernel == "samples":
                leaves,nodes = partition(a,v,h,precision,cutoff,retained)
                stats["sample_nodes"] += nodes
                classes = zero_classes(leaves,h,precision,cutoff)
            else:
                result = cover(a,v,2,precision)
                if result.stride != h or result.cutoff != cutoff:
                    raise ArithmeticError("inconsistent dyadic decomposition")
                classes = result.classes
            for residue,period in classes:
                if residue%h not in retained:
                    continue
                n = cutoff+(residue-cutoff)%period
                if n<=local_limit:
                    if n+period<=local_limit:
                        raise ArithmeticError("precision failed to isolate a candidate")
                    candidates.append(origin+spacing*n)
        return None

    coeff = tuple(coefficients[first:])
    start = tuple(initial[first:])
    a,v,_ = minimal(terms(coeff,start,2*len(coeff)),len(coeff))
    witness = visit(a,v,bound-first,first,1,0)
    return Isolation(witness,() if witness is not None else tuple(sorted(candidates)),stats)


def decide(coefficients, initial, bound, rng=None, *, kernel="polynomial"):
    """True on every YES input. False with probability >=1/2 on every NO input."""
    data = isolate(coefficients,initial,bound,kernel=kernel)
    if data.witness is not None:
        return True
    if not data.candidates:
        return False
    rng = SystemRandom() if rng is None else rng
    bad_bound = len(data.candidates)*(max(abs(v) for v in initial).bit_length()+1
                 + (bound+1)*(sum(abs(a) for a in coefficients)+1).bit_length())
    bits = 2*(bad_bound.bit_length()+4)
    companion = identity(len(coefficients))[1:]+(tuple(coefficients),)
    for _ in range(2*bits):
        m = 1+rng.getrandbits(bits)
        if all(matvec(matpow(companion,n,m),initial,m)[0] for n in data.candidates):
            return False
    return True

