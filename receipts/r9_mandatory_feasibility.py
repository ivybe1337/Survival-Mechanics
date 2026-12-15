#!/usr/bin/env python3
"""Independent exact-arithmetic receipt for mandatory ideal completions."""
import itertools,json
from pathlib import Path

def subset(x,y): return x & y == x
def below(x,y): return x!=y and subset(x,y)
def antichain(a): return all(not subset(x,y) and not subset(y,x) for x,y in itertools.combinations(a,2))
def ideals(n):
    ds=[1]
    for x in sorted(range(1,1<<n),key=lambda x:(x.bit_count(),x)):
        p=[x^(1<<i) for i in range(n) if x>>i&1]
        ds += [d|(1<<x) for d in ds if all(d>>y&1 for y in p)]
    return ds

def max_matching(left,right,lt=below):
    adj={x:[y for y in right if lt(x,y)] for x in left}
    right_match={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in right_match or augment(right_match[y],seen):
                right_match[y]=x
                return True
        return False
    for x in left: augment(x,set())
    left_match={x:y for y,x in right_match.items()}
    ZL=set(left)-set(left_match); ZR=set()
    todo=list(ZL)
    while todo:
        x=todo.pop()
        for y in adj[x]:
            if left_match.get(x)==y or y in ZR: continue
            ZR.add(y)
            if y in right_match and right_match[y] not in ZL:
                ZL.add(right_match[y]); todo.append(right_match[y])
    assert all(x not in ZL or y in ZR for x in left for y in adj[x])
    assert len(set(left)-ZL)+len(ZR)==len(right_match)
    return left_match,right_match,ZL,ZR

def width_certificate(p):
    lm,rm,zl,zr=max_matching(p,p)
    a=sorted(zl-zr)
    chains=[]
    for x in p:
        if x in rm: continue
        c=[x]
        while c[-1] in lm: c.append(lm[c[-1]])
        chains.append(c)
    flat=[x for c in chains for x in c]
    assert sorted(flat)==sorted(p)
    assert all(below(x,y) for c in chains for x,y in zip(c,c[1:]))
    assert antichain(a)
    assert len(a)==len(chains)==len(p)-len(lm)
    return len(a),a,chains

def rank(d,n):
    return max(x.bit_count() for x in range(1<<n) if d>>x&1)
def minimal_nonmembers(d,n):
    return [x for x in range(1,1<<n) if not(d>>x&1) and all(d>>(x^(1<<i))&1 for i in range(n) if x>>i&1)]

def run():
    rows=[]
    for n in range(6):
        ds=ideals(n); best={}; data={}
        counts={'n':n,'families':len(ds),'completion_checks':0,'full_and_tail_certificates':0,'naive_layer_failures':0,'best_layer_failures':0,'single_admissions':0,'supermodular_diamonds':0}
        for d in sorted(ds,key=int.bit_count,reverse=True):
            r=rank(d,n); j=min(r+1,(n+1)//2)
            p=[x for x in range(1<<n) if x.bit_count()<=r+1 and not d>>x&1]
            L=[x for x in p if x.bit_count()==j]; H=[x for x in p if x.bit_count()>j]
            w,a,c=width_certificate(p)
            wt,at,ct=width_certificate(L+H)
            lm,rm,_,_=max_matching(L+H,H)
            assert w==wt==len(L)+len(H)-len(lm)
            basis=minimal_nonmembers(d,n)
            insert=[x for x in basis if x.bit_count()<=r]
            best[d]=max([len(basis)]+[best[d|(1<<x)] for x in insert])
            assert best[d]==w
            k=sum(1<<x for x in range(1<<n) if not any(subset(y,x) for y in a))
            assert k&d==d and rank(k,n)==r and sorted(minimal_nonmembers(k,n))==a
            counts['completion_checks']+=1;counts['full_and_tail_certificates']+=2
            counts['naive_layer_failures']+=w!=len(L)
            counts['best_layer_failures']+=w!=max([sum(x.bit_count()==i for x in p) for i in range(r+2)],default=0)
            data[d]=(w,len(L),j,insert)
            for x in insert:
                d2=d|(1<<x); w2,l2,_,_=data[d2]
                assert w-w2 in (0,1)
                if x.bit_count()<j: assert w==w2
                assert (w2-l2)-(w-len(L))==(x.bit_count()==j)-(w-w2)
                counts['single_admissions']+=1
            for x,y in itertools.combinations(insert,2):
                assert data[d|(1<<x)][0]+data[d|(1<<y)][0]<=w+data[d|(1<<x)|(1<<y)][0]
                counts['supermodular_diamonds']+=1
        rows.append(counts)
        print(json.dumps(counts),flush=True)
    assert sum(x['families'] for x in rows)==7774
    assert rows[-1]['families']==7580 and rows[-1]['naive_layer_failures']==997 and rows[-1]['best_layer_failures']==205
    out={'method':'independent enumeration, matching certificates, completion dynamic programming','rows':rows,'totals':{k:sum(x[k] for x in rows) for k in rows[0] if k!='n'},'status':'PASS'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out['totals']),flush=True)
if __name__=='__main__': run()
