import unittest

from binary_zeros import finish, prepare


class QueryTests(unittest.TestCase):
    def test_search_using_only_bounded_decisions(self):
        for p, g in [(3, 2), (11, 2), (17, 3), (31, 3)]:
            G = g if g % 2 == 0 else g + p
            for exponent in range(p-1):
                h = pow(g, exponent, p)
                K = h if h % 2 == 0 else h + p
                result = finish(prepare(-G, G+1, 1-K, G-K, 2*p))
                lo, hi = 1, p-1
                while lo < hi:
                    mid = (lo+hi)//2
                    if result.count(0, mid+1) > 0:
                        hi = mid
                    else:
                        lo = mid+1
                self.assertEqual(lo % (p-1), exponent)

    def test_mixed_tail_counts_at_large_indices(self):
        # Modulo two all terms after index zero vanish. Modulo 11 the log of 8 is 3.
        result = finish(prepare(-2, 3, 1-8, 2-8, 22))
        for start in (0, 1, 2, 3, 4, 10**90):
            for width in (0, 1, 2, 10, 17):
                want = sum(n >= 1 and n % 10 == 3 for n in range(start, start+width))
                self.assertEqual(result.count(start, start+width), want)

    def test_modulus_one_and_empty_tail(self):
        self.assertEqual(finish(prepare(-9, 0, 1, 3, 1)).count(0, 10**60), 10**60)
        result = finish(prepare(0, 1, 0, 1, 6))
        self.assertEqual(result.count(0, 10**60), 1)
        self.assertTrue(result.contains(0))
        self.assertFalse(result.contains(10**60))


if __name__ == "__main__":
    unittest.main()
