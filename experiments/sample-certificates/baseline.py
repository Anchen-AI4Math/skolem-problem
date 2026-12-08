"""Cross-check complete dyadic certificates and benchmark both isolation kernels."""
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import gcd, lcm
import json
import os
import platform
import random
from statistics import median
from time import perf_counter
import tracemalloc

from dyadic import decide, isolate, terms
from prime_cover import solve as polynomial_cover
from sample_tree import partition, verify, zero_classes


def event(**fields):
    print("::orx:: "+json.dumps(fields),flush=True)


def density(classes):
    return sum((Fraction(1,d) for _,d in classes),Fraction(0))


def same_classes(left,right):
    both = sum((Fraction(1,lcm(d,f)) for r,d in left for s,f in right if (r-s)%gcd(d,f)==0),Fraction(0))
    return density(left)==both==density(right)


def audit(a,v,e,stats):
    ref = polynomial_cover(a,v,2,e)
    args = (a,v,ref.stride,e,ref.cutoff,range(ref.stride))
    leaves,nodes = partition(*args)
    assert verify(*args,leaves)
    classes = zero_classes(leaves,ref.stride,e,ref.cutoff)
    assert same_classes(classes,ref.classes)
    assert not verify(*args,leaves[:-1])
    assert not verify(*args,leaves+[leaves[0]])
    corrupt = [replace(leaves[0],valuation=(leaves[0].valuation+1)%(e+1))]+leaves[1:]
    assert not verify(*args,corrupt)
    assert nodes <= ref.stride*(1+2*max(1,2*len(a)-2)*e)
    stats["partitions"] += 1
    stats["leaves"] += len(leaves)
    stats["tamper_rejections"] += 3


def paired(a,v,n,rng,stats):
    zz = {i for i,x in enumerate(terms(a,v,n+1)) if not x}
    for kernel in ("polynomial","samples"):
        result = isolate(a,v,n,kernel=kernel)
        if result.witness is None:
            assert zz.issubset(result.candidates)
        else:
            assert result.witness in zz
        assert decide(a,v,n,rng,kernel=kernel)==bool(zz)
    stats["bounded"] += 1


def benchmark(bits):
    target = (1<<32)+37
    a=(-4,12,-13,6)
    v=tuple((i-target)*(1+(1<<bits)*2**i) for i in range(4))
    result = {"weight_bits":bits}
    for kernel in ("polynomial","samples"):
        times = []
        for repeat in range(3):
            start = perf_counter()
            row = isolate(a,v,target,kernel=kernel)
            times.append(perf_counter()-start)
            assert row.witness is None and row.candidates==(target,)
        result[kernel] = dict(seconds_median=median(times),precision=row.stats["max_precision"],
                              candidates=len(row.candidates))
        if bits==0:
            tracemalloc.start()
            isolate(a,v,target,kernel=kernel)
            _,peak=tracemalloc.get_traced_memory()
            tracemalloc.stop()
            result[kernel]["peak_python_bytes"]=peak
    return result


if __name__=="__main__":
    seed=20261208
    rng=random.Random(seed)
    vrng=random.Random(seed+1)
    print(json.dumps(dict(seed=seed,python=platform.python_version(),platform=platform.platform(),
                          commit=os.getenv("ORX_COMMIT"))))
    stats=dict(partitions=0,leaves=0,tamper_rejections=0,bounded=0)
    event(phase="certificates",step=0,of=4,unit="precisions")
    for e in range(1,5):
        for vec in product(range(2),repeat=6):
            audit(vec[:3],vec[3:],e,stats)
        event(step=e,m={"tested":stats["partitions"]})
    event(phase="crosscheck",step=0,of=5,unit="orders")
    for k in range(1,6):
        for i in range(20):
            a=tuple(rng.randint(-4,4) for _ in range(k))
            v=tuple(rng.randint(-9,9) for _ in range(k))
            audit(a,v,rng.randint(1,6),stats)
            paired(a,v,rng.choice((0,9,31,128)),vrng,stats)
        event(step=k,m={"tested":stats["partitions"]+stats["bounded"]})
    event(phase="weights",step=0,of=4,unit="weights")
    rows=[]
    for i,bits in enumerate((0,24,96,256),1):
        rows.append(benchmark(bits))
        event(step=i,m={"tested":stats["partitions"]+stats["bounded"]+i})
    print(json.dumps(dict(summary=True,small=stats,controlled=rows,mismatches=0)))

