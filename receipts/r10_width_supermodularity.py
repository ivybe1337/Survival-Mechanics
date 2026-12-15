#!/usr/bin/env python3
"""Independent exact weighted-poset filter and greedy-selection receipt."""
from itertools import combinations
from random import Random
from pathlib import Path
import json

def subsets(xs):
    xs=list(xs)
    for mask in range(1<<len(xs)):
        yield frozenset(x for i,x in enumerate(xs) if mask>>i&1)

def closure(n,edges):
    R=set(edges)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if (i,k) in R and (k,j) in R: R.add((i,j))
    return R

def run():
    rng=Random(20261214); cases=[]
    for n in range(2,8):
        cases.extend([(n,set()),(n,{(i,j) for i in range(n) for j in range(i+1,n)})])
    for _ in range(39):
        n=rng.randrange(3,8); prob=rng.choice([0.15,0.35,0.6,0.85])
        cases.append((n,closure(n,{(i,j) for i in range(n) for j in range(i+1,n) if rng.random()<prob})))
    checks=greedy_checks=0
    for n,R in cases:
        allsets=list(subsets(range(n)))
        filters=[U for U in allsets if all(x not in U or y in U for x,y in R)]
        A=[U for U in allsets if all(not (x in U and y in U) for x,y in R)]
        weights=[rng.randrange(0,10) for _ in range(n)]
        W={U:max(sum(weights[x] for x in a) for a in A if a<=U) for U in filters}
        for U in filters:
            for V in filters:
                assert W[U]+W[V]<=W[U|V]+W[U&V]
                checks+=1
        for _ in range(9):
            U=rng.choice(filters)
            # Sound admissions are downsets; removing them keeps a filter.
            cand=[frozenset({x}|{i for i,j in R if j==x}) for x in rng.sample(range(n),rng.randrange(1,n+1))]
            k=rng.randrange(1,len(cand)+1)
            def g(S):
                removed=frozenset().union(*(cand[i] for i in S))
                return W[U]-W[U-removed]
            best=max(g(s) for s in combinations(range(len(cand)),k))
            s=set()
            for _ in range(k):
                i=max((i for i in range(len(cand)) if i not in s),key=lambda i:(g(s|{i}),-i))
                s.add(i)
            gain=g(s)
            assert gain<=best
            assert k**k*gain >= (k**k-(k-1)**k)*best
            greedy_checks+=1
    result={'seed':20261214,'posets':len(cases),'weighted_filter_pair_checks':checks,'greedy_selection_checks':greedy_checks,'status':'PASS'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':run()
