"""Focused deterministic regressions for the hypotheses of the dyadic isolation proof."""
from math import prod
from random import Random
import unittest
from dyadic import decide, isolate, minimal


class PrecisionTests(unittest.TestCase):
    def test_leading_zero_prefix(self):
        self.assertFalse(decide((0,0,0),(7,8,9),2))
        self.assertTrue(decide((0,0,0),(7,8,9),3))
        self.assertTrue(decide((0,0,1),(17,0,23),1))
        self.assertFalse(decide((0,0,1),(17,0,23),0))

    def test_leading_hankel_minor_may_vanish(self):
        self.assertEqual(minimal([0,1,0,1],2),((1,0),(0,1),-1))

    def test_cascade_in_different_residue_classes(self):
        # u_2j=2^j, u_(2j+1)=3^j.  Characteristic (X^2-2)(X^2-3).
        a,v=(-6,0,5,0),(1,1,2,3)
        result=isolate(a,v,1000)
        self.assertIsNone(result.witness)
        self.assertGreaterEqual(result.stats["rank_drops"],2)
        self.assertFalse(decide(a,v,1000,Random(13)))

    def test_fractional_normalization_keeps_full_order(self):
        result=isolate((2,2),(1,3),300)
        self.assertGreater(result.stats["fractional"],0)
        self.assertFalse(decide((2,2),(1,3),300,Random(19)))

    def test_unit_observation_has_high_content(self):
        # u_n = 2^80 (n+1)+2^n.  Unit component vanishes at low precision.
        scale=1<<80
        a=(2,-5,4)
        v=tuple(scale*(n+1)+2**n for n in range(3))
        result=isolate(a,v,5000)
        self.assertTrue(result.stats["mixed"])
        self.assertGreater(result.stats["max_precision"],80)
        self.assertFalse(decide(a,v,5000,Random(37)))

    def test_many_small_primes_divide_trailing_coefficient(self):
        b=prod((2,3,5,7,11,13,17,19))
        # (n-73)*b^n, including sign changes and exact interval endpoint.
        a,v=(-b*b,2*b),(-73,-72*b)
        self.assertFalse(decide(a,v,72,Random(41)))
        self.assertTrue(decide(a,v,73,Random(41)))

    def test_dyadic_false_survivor_at_endpoint(self):
        target=(1<<48)+19
        a=(2,-5,4)
        v=tuple(n-target+2**n for n in range(3))
        result=isolate(a,v,target)
        self.assertIsNone(result.witness)
        self.assertEqual(result.candidates,(target,))
        self.assertFalse(decide(a,v,target,Random(23)))


if __name__=="__main__":
    unittest.main()

