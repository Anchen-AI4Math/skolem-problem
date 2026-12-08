import unittest
from itertools import combinations
from math import prod

from crt_filter import is_candidate, recover_period


class FilterTest(unittest.TestCase):
    def test_outside_family(self):
        for modulus in (0, 1, 2, 3, 9, 49, 7*7*31, 15):
            with self.subTest(modulus=modulus), self.assertRaises(ValueError):
                recover_period(modulus)

    def test_all_small_subsets(self):
        primes = (3, 5, 7, 11, 13)
        for size in range(1, len(primes)+1):
            for subset in combinations(primes, size):
                with self.subTest(subset=subset):
                    modulus = prod(2**p - 1 for p in subset)
                    period = recover_period(modulus)
                    self.assertEqual(period, prod(subset))
                    x, y, z = 1, 7, 35
                    zeros = set()
                    for n in range(period):
                        self.assertEqual(is_candidate(n, period), x % modulus == 0)
                        if x % modulus == 0:
                            zeros.add(n)
                        x, y, z = y, z, (7*z - 14*y + 8*x) % modulus
                    self.assertEqual(len(zeros), 2**size)
                    self.assertTrue(all(2*b-a not in zeros for a in zeros for b in zeros if a < b))


if __name__ == "__main__":
    unittest.main()
