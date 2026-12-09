import unittest

from ramified import decompose


class RepeatedRootTests(unittest.TestCase):
    def test_proper_nonunit_slope(self):
        for x, y, period in ((0,1,75),(15,121,0)):
            with self.subTest(x=x):
                result = decompose(-1,8,x,y,225)
                self.assertEqual(result.answer.period,period)
                self.assertEqual(result.nonunit_slopes,1)

    def test_discriminant_zero_in_integers(self):
        modulus = 2**32 * 3**20 * 5**17
        target = 713311
        result = decompose(-1,2,-target,1-target,modulus)
        self.assertEqual((result.answer.residue,result.answer.period),(target,modulus))

    def test_integer_certificate(self):
        for k in (-7,0,1,2,191):
            a = -(9*k+1)
            low = decompose(a,1,3,4,3)
            high = decompose(a,1,3,4,9)
            self.assertEqual((low.answer.residue,low.answer.period),(0,3))
            self.assertEqual(high.answer.count(0,10**90),0)

    def test_residual_is_not_an_empty_answer(self):
        # Discriminant 60 is divisible by 3 and 5 but not 7.
        result = decompose(-1,8,0,1,3*5*7)
        self.assertIsNone(result.answer)
        self.assertEqual(result.residual,7)
        self.assertEqual(result.relative_class,(0,15))

    def test_early_prefix_and_modulus_one(self):
        result = decompose(0,1,0,1,36)
        self.assertEqual(result.answer.count(0,10**90),1)
        self.assertTrue(result.answer.contains(0))
        result = decompose(-3,17,11,13,1)
        self.assertEqual(result.answer.count(0,10**90),10**90)


if __name__ == "__main__":
    unittest.main()
