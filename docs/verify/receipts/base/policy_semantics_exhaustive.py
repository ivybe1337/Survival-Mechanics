"""H3: exhaustively compare guarded value with independent end-residual oracle.
All labeled 3-state complete binary DFAs, all accept masks and state policies.
No assumption of monotonicity or reachability/minimality of automaton.
"""
from itertools import product
from pathlib import Path
import hashlib, json

N = 3
checks = 0
bottoms = 0
nonaccepting_but_extendible = 0
violations = []
for edges in product(range(N), repeat=2*N):
    def step(q, e):
        return edges[2*q+e]
    # Independently enumerate all words of length <= N-1; shortest path
    # to any accepting state never repeats a vertex.
    reachable = []
    for q in range(N):
        seen = {q}
        for length in range(1, N):
            for word in product(range(2), repeat=length):
                end = q
                for e in word:
                    end = step(end, e)
                seen.add(end)
        reachable.append(seen)
    for mask in range(1 << N):
        accepts = {q for q in range(N) if mask & (1 << q)}
        # Backward closure to compute feasible sets for recurrence.
        live = set(accepts)
        while True:
            nxt = live | {q for q in range(N) if any(step(q,e) in live for e in range(2))}
            if nxt == live:
                break
            live = nxt
        def reward(q,e):
            return 2*q+e+1
        for pi in product(range(2), repeat=N):
            def value(q, n):
                if n == 0:
                    return 0
                e = pi[q]
                end = step(q,e)
                if end not in live:
                    return None
                tail = value(end,n-1)
                return None if tail is None else reward(q,e)+tail
            for q in range(N):
                end, total = q, 0
                for n in range(6):
                    expected = total if n == 0 or reachable[end] & accepts else None
                    got = value(q,n)
                    checks += 1
                    bottoms += got is None
                    nonaccepting_but_extendible += n > 0 and got is not None and end not in accepts
                    if got != expected and len(violations)<20:
                        violations.append([edges,mask,pi,q,n,got,expected])
                    e = pi[end]
                    total += reward(end,e)
                    end = step(end,e)
data = {'states':N,'alphabet_size':2,'labeled_transition_tables':N**(2*N),
        'accept_masks':1<<N,'policies_per_table':2**N,'horizons':[0,1,2,3,4,5],
        'checks':checks,'bottom_values':bottoms,
        'nonaccepting_but_extendible_values':nonaccepting_but_extendible,
        'violations':violations,'all_checks_pass':not violations}
raw = json.dumps(data,indent=2,sort_keys=True)
data['receipt_sha256_without_hash_field'] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
print(json.dumps(data,sort_keys=True))
assert data['all_checks_pass']
