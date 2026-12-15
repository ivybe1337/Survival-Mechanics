import argparse
import json
from .core import fit, dataset, accuracy
from .store import append, load, retrieve
from .records import learn


def replay(path, key):
    index=load(path)
    if key not in retrieve(index,'blocked_CP',{'x'+str(i) for i in range(1,9)}):
        raise ValueError('no eligible record')
    parent=tuple(index[key]['rule'])
    result=fit(dataset('transfer',0),16,parent)
    score=accuracy(result.rule,dataset('transfer',1))
    return {'id':key,'rule':result.rule,'checks':result.checks,'accuracy':score,
            'pass':score==1 and result.checks==3 and result.rule==(1,2,-3)}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--store',required=True)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--learn',action='store_true')
    group.add_argument('--id')
    a=p.parse_args()
    if a.learn:
        print(append(a.store,learn()))
    else:
        out=replay(a.store,a.id)
        print(json.dumps(out,sort_keys=True))
        raise SystemExit(0 if out['pass'] else 1)
