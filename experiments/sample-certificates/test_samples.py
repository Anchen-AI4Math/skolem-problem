from unittest import TestCase, main
from sample_tree import Leaf, partition, verify, zero_classes
from dyadic import isolate, minimal, terms, valuation


class CertificateTests(TestCase):
    def test_k_samples_do_not_certify_an_arbitrary_progression(self):
        # First two terms of this order-two input are odd, then all terms vanish.
        self.assertFalse(verify((0,0),(1,1),1,1,0,[0],[Leaf(0,0,0,0)]))

    def test_checker_rejects_an_omitted_sibling(self):
        a,v,h,e,H=(0,0),(1,1),1,5,10
        self.assertFalse(verify(a,v,h,e,H,[0],[Leaf(0,0,1,e)]))
        self.assertTrue(verify(a,v,h,e,H,[0],[Leaf(0,0,0,e)]))

    def test_scalar_and_zero_components(self):
        for a,v,h,e,H in [((0,),(11,),1,3,3),((1,),(8,),2,7,0),((-1,),(4,),2,5,0)]:
            leaves,_=partition(a,v,h,e,H,range(h))
            self.assertTrue(verify(a,v,h,e,H,range(h),leaves))
            self.assertEqual(bool(zero_classes(leaves,h,e,H)),a==(0,))

    def test_controlled_hankel_formula(self):
        target=(1<<32)+37
        for a in (0,5,63):
            for z in range(4):
                y=[(z+4*j-target)*(1+(1<<a)*2**(z+4*j)) for j in range(8)]
                _,_,det=minimal(y,4)
                self.assertEqual(valuation(det),16+2*a+2*z)

    def test_exact_integer_false_candidate(self):
        a=(2,-5,4)
        n=(1<<48)+19
        v=tuple(i-n+2**i for i in range(3))
        self.assertNotIn(0,terms(a,v,51))
        self.assertEqual(isolate(a,v,n,kernel="samples").candidates,(n,))


if __name__=="__main__":
    main()

