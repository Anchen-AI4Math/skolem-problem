"""Generate a small-instance certificate or verify a JSON certificate from stdin."""
import argparse
import json
import sys

from binary_zeros import prepare
from phase_cert import verify
from small_prover import make

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["prove","verify"])
    for field in ("a","b","x","y","modulus","bound"):
        parser.add_argument(field, type=int)
    args = parser.parse_args()
    if args.modulus <= 0 or args.bound < 0:
        parser.error("expected modulus >= 1 and bound >= 0")
    data = prepare(args.a,args.b,args.x,args.y,args.modulus)
    if args.action == "prove":
        print(json.dumps(make(data)))
    else:
        try:
            desc, reason = verify(data, json.load(sys.stdin))
        except (ValueError, TypeError, ZeroDivisionError, OverflowError, IndexError) as exc:
            parser.exit(1, f"invalid certificate: {exc}\n")
        count = desc.count(0,args.bound+1)
        print(json.dumps(dict(exists=bool(count),count=count,cutoff=desc.cutoff,
                              mask=desc.mask,period=desc.period,residue=desc.residue,tail_status=reason)))
