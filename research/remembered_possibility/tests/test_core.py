import unittest
from rp.core import (evaluate, fit, candidates, transition, dataset, accuracy,
                     intersection_fit, conflict)
from rp.run import run

class Reference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = run()

    def test_language(self):
        base = list(candidates(8,3))
        self.assertEqual(len(base),577)
        for p in ((1,2),(1,-2),(7,8)):
            seq = list(candidates(8,3,p))
            self.assertEqual(len(seq),577)
            self.assertEqual(set(seq),set(base))

    def test_split(self):
        for stage in ('source','transfer','unrelated'):
            a,b = dataset(stage,0),dataset(stage,1)
            self.assertEqual((len(a),len(b)),(128,128))
            self.assertFalse(set(x for x,_ in a)&set(x for x,_ in b))
            self.assertTrue(all(transition(x,stage,'PC') for x,_ in a+b))

    def test_exception(self):
        x=(1,1,1,0,0,0,0,0)
        self.assertEqual(transition(x,'source','CP'),0)
        self.assertEqual(transition(x,'transfer','CP'),1)

    def test_known_answer(self):
        self.assertEqual(self.r['source']['rule'],(1,2))
        t=self.r['tasks']['transfer']['methods']
        self.assertEqual(t['reuse']['16']['checks'],3)
        self.assertEqual(t['cold']['577']['checks'],131)
        self.assertIsNone(t['cold']['16']['accuracy'])
        self.assertEqual(t['reuse']['16']['accuracy'],1)
        self.assertEqual(t['wrong_sign']['577']['checks'],143)
        self.assertEqual(t['wrong_binding']['577']['checks'],143)

    def test_strong_control(self):
        for stage in ('transfer','unrelated'):
            d=self.r['tasks'][stage]
            self.assertEqual(d['direct_accuracy'],1)
            self.assertEqual(d['direct_rule'],d['methods']['reuse']['577']['rule'])
        self.assertEqual(self.r['tasks']['transfer']['replay_accuracy'],0.875)

    def test_irrelevant_transfer(self):
        t=self.r['tasks']['unrelated']['methods']
        self.assertEqual(t['cold']['577']['checks'],t['reuse']['577']['checks'])

    def test_witness(self):
        rows=dataset('transfer',0)+dataset('transfer',1)
        (x,y),(u,v)=conflict(rows,(0,1))
        self.assertEqual(x[:2],u[:2])
        self.assertNotEqual(y,v)
        self.assertIsNone(conflict(rows,(0,1,2)))

    def test_impossible_and_empty(self):
        self.assertIsNone(fit([((0,),0),((0,),1)],3).rule)
        self.assertIsNone(intersection_fit([((0,),0)]))
        self.assertEqual(fit([((0,),1)],0).checks,0)
        self.assertIsNone(accuracy(None,[((0,),1)]))

    def test_invalid(self):
        with self.assertRaises(ValueError): evaluate((0,),(1,))
        with self.assertRaises(ValueError): fit([],0)
        with self.assertRaises(ValueError): fit([((2,),1)],1)
        with self.assertRaises(ValueError): list(candidates(8,3,(1,-1)))

if __name__=='__main__':
    unittest.main()
