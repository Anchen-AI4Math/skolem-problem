import copy
import json
import unittest

from binary_zeros import prepare
from phase_cert import verify
from small_prover import make


class CertificateTests(unittest.TestCase):
    def test_tampering(self):
        # n-2 has its first hit at 2 modulo 5.
        data = prepare(-1,2,-2,-1,5)
        cert = json.loads(json.dumps(make(data)))
        self.assertEqual(verify(data,cert)[0].residue,2)
        changes = [(1,0,0,4), (1,0,1,3), (1,0,2,1), (1,0,3,[]),
                   (1,0,4,None), (1,0,4,1), (1,0,4,7), (0,-1,1,1)]
        for section,row,column,value in changes:
            forged = copy.deepcopy(cert)
            forged[section][row][column] = value
            with self.subTest(forgery=(section,row,column,value)):
                with self.assertRaises(ValueError):
                    verify(data,forged)

    def test_no_false_prime_miss(self):
        data = prepare(1,0,1,1,5)
        cert = json.loads(json.dumps(make(data)))
        self.assertEqual(verify(data,cert)[1],"prime_miss")
        cert[1][0][4] = 0
        with self.assertRaises(ValueError):
            verify(data,cert)

    def test_large_bounded_no(self):
        target = 2**126+12345
        data = prepare(-1,2,-target,1-target,2**128)
        result, _ = verify(data,make(data))
        self.assertEqual(result.count(0,target),0)
        self.assertEqual(result.count(0,target+1),1)


if __name__ == "__main__":
    unittest.main()
