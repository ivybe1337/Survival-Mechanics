from pathlib import Path
import sys
import subprocess
import json
import tempfile
import unittest
from rp.records import learn
from rp.store import append, load, retrieve, record_id


class Store(unittest.TestCase):
    def setUp(self):
        d=tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.p=Path(d.name)/'store.jsonl'
        self.b=learn()
        self.key=append(self.p,self.b)

    def test_duplicate_and_order(self):
        rev=dict(reversed(list(self.b.items())))
        self.assertEqual(append(self.p,rev),self.key)
        self.assertEqual(len(self.p.read_text().splitlines()),1)

    def test_corrupt(self):
        self.p.write_text(self.p.read_text().replace('blocked_CP','broken_CP'))
        with self.assertRaisesRegex(ValueError,'line 1'):
            load(self.p)

    def test_rejects_without_mutation(self):
        for change in ({'parents':['absent']},{'op':'eval'},{'rule':[1,-1]},
                       {'evidence':[]},{'validation_accuracy':0.9}):
            with self.assertRaises(ValueError):
                append(self.p,self.b|change)
        self.assertEqual(load(self.p),{self.key:self.b})

    def test_scope(self):
        index=load(self.p)
        self.assertEqual(retrieve(index,'blocked_CP',{'x1'}),[])
        self.assertEqual(retrieve(index,'blocked_CP',{'x1','x2'}),[self.key])
        self.assertEqual(retrieve(index,'unknown',{'x1','x2'}),[])

    def test_new_process(self):
        output=subprocess.check_output([sys.executable,'-m','rp.replay','--store',
                                        str(self.p),'--id',self.key])
        result=json.loads(output)
        self.assertTrue(result['pass'])
        self.assertEqual(result['id'],record_id(self.b))

    def test_revision(self):
        k=append(self.p,self.b|{'parents':[self.key],'status':'provisional'})
        index=load(self.p)
        self.assertIn(k,index)
        self.assertEqual(retrieve(index,'blocked_CP',{'x1','x2'}),[self.key])
