"""Certified dyadic valuation partitions from k+1 terms on each progression."""
from dataclasses import dataclass
from prime_cover import identity, matmul, matpow, matvec


def companion(coeff):
    return identity(len(coeff))[1:]+(tuple(coeff),)


def val(value, precision):
    return (value & -value).bit_length()-1 if value else precision


def observations(state, jump, count, q):
    result = []
    for i in range(count):
        result.append(state[0])
        if i+1<count:
            state = matvec(jump,state,q)
    return result


def stable_contents(coeff,initial,h,det_bounds):
    """Use only on full-rank phases whose stable-image component is known nonzero."""
    k = len(coeff)
    matrix = companion(coeff)
    pending = set(det_bounds)
    found = {}
    precision = 1
    while pending:
        q = 1<<precision
        cutoff = k*precision if coeff[0]%2==0 else 0
        jump = matpow(matrix,h,q)
        for z in sorted(pending):
            n = cutoff+(z-cutoff)%h
            state = matvec(matpow(matrix,n,q),initial,q)
            b = min(val(x,precision) for x in observations(state,jump,k,q))
            if min(b,precision)>det_bounds[z]:
                raise ArithmeticError('Hankel precision certificate failed')
            if b<precision:
                found[z] = b
        pending.difference_update(found)
        precision *= 2
    return found


@dataclass(frozen=True)
class Leaf:
    phase: int
    offset: int
    depth: int
    valuation: int


def partition(coeff,initial,h,e,cutoff,phases):
    """Origins are the first indices >=cutoff in the supplied phases modulo h."""
    k = len(coeff)
    matrix = companion(coeff)
    q = 1<<e
    jumps = [matpow(matrix,h,q)]
    leaves = []
    nodes = 0
    for z in sorted(phases):
        origin = cutoff+(z-cutoff)%h
        root = matvec(matpow(matrix,origin,q),initial,q)
        pending = [(root,0,0)]
        while pending:
            state,offset,depth = pending.pop()
            nodes += 1
            if depth == len(jumps):
                jumps.append(matmul(jumps[-1],jumps[-1],q))
            jump = jumps[depth]
            values = observations(state,jump,k+1,q)
            valuations = {val(x,e) for x in values}
            if len(valuations)==1:
                leaves.append(Leaf(z,offset,depth,valuations.pop()))
            else:
                if depth>=e:
                    raise ArithmeticError("stride or transient failed to stabilize the orbit")
                pending.append((matvec(jump,state,q),offset+(1<<depth),depth+1))
                pending.append((state,offset,depth+1))
    return leaves,nodes


def zero_classes(leaves,h,e,cutoff):
    result = []
    for leaf in leaves:
        if leaf.valuation==e:
            period = h<<leaf.depth
            origin = cutoff+(leaf.phase-cutoff)%h
            result.append(((origin+h*leaf.offset)%period,period))
    return tuple(sorted(result))


def polynomial_mul(u,v,coeff,q):
    """Remainder in (Z/qZ)[X]/(X^k - sum coeff[i] X^i), low powers first."""
    k = len(coeff)
    tmp = [0]*(2*k-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            tmp[i+j] += x*y
    for i in range(2*k-2,k-1,-1):
        top = tmp[i]%q
        for j,a in enumerate(coeff):
            tmp[i-k+j] += top*a
    return tuple(x%q for x in tmp[:k])


def monomial(n,coeff,q):
    k = len(coeff)
    ans = (1,)+(0,)*(k-1)
    x = (coeff[0]%q,) if k==1 else (0,1)+(0,)*(k-2)
    while n:
        if n & 1:
            ans = polynomial_mul(ans,x,coeff,q)
        x = polynomial_mul(x,x,coeff,q)
        n //= 2
    return ans


def verify(coeff,initial,h,e,cutoff,phases,leaves):
    """Check advertised labels and complete prefix codes independently of matrix powering."""
    if len(initial)!=len(coeff) or not coeff or h<1 or e<1 or cutoff<0:
        return False
    roots = {z:{} for z in phases}
    if any(not 0<=z<h for z in roots):
        return False
    q = 1<<e
    jumps = {}
    for leaf in leaves:
        z,a,l,c = leaf.phase,leaf.offset,leaf.depth,leaf.valuation
        if z not in roots or not 0<=l<=e or not 0<=a<1<<l or not 0<=c<=e:
            return False
        trie = roots[z]
        for j in range(l):
            if "end" in trie:
                return False
            trie = trie.setdefault((a>>j)&1,{})
        if trie:
            return False
        trie["end"] = True
        n = cutoff+(z-cutoff)%h+h*a
        poly = monomial(n,coeff,q)
        if l not in jumps:
            jumps[l] = monomial(h<<l,coeff,q)
        for j in range(len(coeff)+1):
            value = sum(x*y for x,y in zip(poly,initial))%q
            if val(value,e)!=c:
                return False
            if j<len(coeff):
                poly = polynomial_mul(poly,jumps[l],coeff,q)
    todo = list(roots.values())
    while todo:
        node = todo.pop()
        if "end" not in node:
            if set(node)!={0,1}:
                return False
            todo.extend(node.values())
    return True

