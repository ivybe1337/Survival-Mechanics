"""Exact checks for The Possibility Expansion (rational arithmetic only)."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import hashlib, json, random

random.seed(20261211)
checks, out = {}, {}


def check(name, ok, detail=None):
    checks[name] = {"pass": bool(ok)} | ({"detail": detail} if detail is not None else {})


def subsets(xs):
    return [frozenset(c) for r in range(len(xs) + 1) for c in combinations(xs, r)]


def law(w, S):
    tot = sum((w[x] for x in S), F(0))
    return {x: (w[x] / tot if x in S else F(0)) for x in w}


def tv(p, q):
    return sum((abs(p[x] - q[x]) for x in p), F(0)) / 2


# Theorem 4.1 and Theorem 4.4: every pair of positive-weight domains on a
# four-point carrier, for every weighting with entries in {0,1,2,3}.
X = range(4)
n41 = 0
ok41 = ok44 = ok42 = ok43 = True
for wt in product(range(4), repeat=4):
    w = {x: F(wt[x]) for x in X}
    pos = [S for S in subsets(X) if sum(w[x] for x in S) > 0]
    for S, T in product(pos, repeat=2):
        a = sum((w[x] for x in S - T), F(0)); b = sum((w[x] for x in T - S), F(0)); c = sum((w[x] for x in S & T), F(0))
        s, t, m = a + c, b + c, a + b + c
        d = tv(law(w, S), law(w, T))
        ok41 &= d == 1 - c / max(s, t) == max(a, b) / (c + max(a, b))
        g, tau = (b - a) / m, (a + b) / m
        ok44 &= d == (tau + abs(g)) / (2 - tau + abs(g)) and 0 <= tau <= 1 and abs(g) <= tau
        mS, mT = law(w, S), law(w, T)
        for x in S & T:
            if w[x] > 0:
                ok42 &= mT[x] == mS[x] * s / t
        if a == 0:  # Prop 4.3: density ratio constant t/s on supp(mu_S)
            ok43 &= all(mT[x] == mS[x] * s / t for x in X if mS[x] > 0)
        else:
            ok43 &= any(mS[x] > 0 and mT[x] == 0 for x in X)
        n41 += 1
check("thm_4_1_displacement", ok41, {"pairs": n41})
check("thm_4_4_signed_turnover", ok44, {"pairs": n41})
check("cor_4_2_odds", ok42)
check("prop_4_3_kl_support", ok43)

# Table of Section 4.3 (unit weights)
w1 = {x: F(1) for x in range(1, 5)}
rows = [({1, 2}, {1, 2}, 0, 0, 0), ({1, 2}, {1}, F(-1, 2), F(1, 2), F(1, 2)), ({1, 2}, {1, 2, 3}, F(1, 3), F(1, 3), F(1, 3)),
        ({1, 2}, {2, 3}, 0, F(2, 3), F(1, 2)), ({1, 2}, {3, 4}, 0, 1, 1)]
okt = True
for S, T, g0, t0, d0 in rows:
    a, b, c = len(S - T), len(T - S), len(S & T)
    m = a + b + c
    okt &= F(b - a, m) == g0 and F(a + b, m) == t0 and tv(law(w1, S), law(w1, T)) == d0
check("table_4_3", okt)

# Section 4.2: delta identities, with and without a regularizer
ok42d = True
for P, N in product(range(1, 6), range(0, 6)):
    P, N = F(P), F(N)
    delta = (P - N) / (P + N)
    ok42d &= P / (P + N) == (1 + delta) / 2 and 1 - P / (P + N) == (1 - delta) / 2
    for eps in (F(1, 10), F(1, 3)):
        de = (P - N) / (P + N + eps)
        ok42d &= de * (1 + eps / (P + N)) == delta
check("sec_4_2_delta_identities", ok42d)

# Theorem 5.1: value e(1-1/k). Upper bound at the stated forecast against every
# vertex and random interior allocation; lower bound for random forecasts.
ok51 = True
for k in range(1, 6):
    for e in (F(0), F(1, 5), F(2, 5), F(1)):
        p = [F(1, 3), F(2, 3)]
        bound = e * (1 - F(1, k))
        qhat = [(1 - e) * x for x in p] + [e / k] * k
        def q_nu(nu):
            return [(1 - e) * x for x in p] + [e * v for v in nu]
        def d(u, v):
            return sum(abs(x - y) for x, y in zip(u, v)) / 2
        verts = [[F(int(i == j)) for i in range(k)] for j in range(k)]
        ok51 &= max(d(qhat, q_nu(v)) for v in verts) == bound
        for _ in range(20):
            r = [F(random.randint(1, 9)) for _ in range(k)]
            nu = [x / sum(r) for x in r]
            ok51 &= d(qhat, q_nu(nu)) <= bound
            r = [F(random.randint(0, 9)) for _ in range(k + 2)]
            if sum(r) == 0:
                continue
            g = [x / sum(r) for x in r]
            ok51 &= max(d(g, q_nu(v)) for v in verts) >= bound
check("thm_5_1_minimax", ok51)
check("ex_5_3", F(2, 5) * (1 - F(1, 4)) == F(3, 10))

# Example 3.2 and Example 3.6 (rank of G restricted to the simplex tangent space)
S32 = [x for x in range(1, 7) if x % 2 == 0 and x > 3]
check("ex_3_2", S32 == [4, 6] and len({x % 2 for x in S32}) == 1 and [x for x in S32 if x * x < 25] == [4])


def rank(M):
    M = [r[:] for r in M]; rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


H = [[F(1), F(-1), F(0), F(0)], [F(0), F(1), F(-1), F(0)], [F(0), F(0), F(1), F(-1)]]  # basis of H
def rank_on_H(G):
    return rank([[sum(g * h for g, h in zip(row, v)) for v in H] for row in G])
check("ex_3_6", rank_on_H([[1, 1, 0, 0], [0, 0, 1, 1]]) == 1 and rank_on_H([[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 0, 0]]) == 2
      and rank_on_H([[1, 1, 1, 1]]) == 0)

# Example 6.3 and Example 6.4
w63 = {"a": F(3), "b": F(1), "c": F(2)}
R = {"a": {"b", "c"}, "c": {"a", "b"}, "b": {"b"}}
Sx, traj = frozenset("ab"), []
for _ in range(6):
    mu = law({x: w63[x] for x in w63}, Sx)
    A = {x for x in Sx if mu[x] >= F(2, 3)}
    traj.append((sorted(Sx), sorted(A)))
    Sx = frozenset(set().union(*(R[x] for x in A)))
check("ex_6_3_two_cycle", traj[0] == (["a", "b"], ["a"]) and traj[1] == (["b", "c"], ["c"]) and traj[2] == traj[0] and traj[3] == traj[1])
check("ex_6_4", len({"a"}) < len({"a", "b"}) < len({"c", "d", "e"}))

# Corollary 7.2: self-consistent law exists iff nc > 1 (grid of rational laws)
ok72 = True
for n in (2, 3, 4):
    for c in (F(1, 2), F(1, 3), F(2, 5), F(3, 4)):
        found = False
        N = 12
        for comp in product(range(N + 1), repeat=n):
            if sum(comp) != N:
                continue
            p = [F(x, N) for x in comp]
            if sum(x for x in p if 0 < x < c) == 1:
                found = True; break
        ok72 &= found == (n * c > 1)
p0 = [F(2, 5), F(3, 5)]; A0 = [i for i in range(2) if 0 < p0[i] < F(1, 2)]
p1 = [F(int(i in A0)) / sum(p0[j] for j in A0) * p0[i] for i in range(2)]
check("cor_7_2_threshold", ok72 and A0 == [0] and p1 == [1, 0] and [i for i in range(2) if 0 < p1[i] < F(1, 2)] == [])

# Theorem 8.1: Boolean messages versus path enumeration, random supports
ok81, cases81 = True, 0
for _ in range(300):
    nx, T = random.randint(2, 4), random.randint(1, 4)
    G = []
    for _t in range(T):
        rows = []
        for i in range(nx):
            r = [F(random.choice([0, 0, 1, 2])) for _ in range(nx)]
            if sum(r) == 0:
                r[random.randrange(nx)] = F(1)
            rows.append([x / sum(r) for x in r])
        G.append(rows)
    a0 = [F(random.choice([0, 1])) for _ in range(nx)]
    if sum(a0) == 0:
        a0[0] = F(1)
    a0 = [x / sum(a0) for x in a0]
    g = [F(random.choice([0, 1])) for _ in range(nx)]
    alpha, beta = [a0], [None] * (T + 1)
    for t in range(T):
        alpha.append([sum(G[t][i][j] * alpha[t][i] for i in range(nx)) for j in range(nx)])
    beta[T] = g
    for t in reversed(range(T)):
        beta[t] = [sum(G[t][i][j] * beta[t + 1][j] for j in range(nx)) for i in range(nx)]
    Z = {sum(x * y for x, y in zip(alpha[t], beta[t])) for t in range(T + 1)}
    ok81 &= len(Z) == 1
    Fb, Bb = [[x > 0 for x in a0]], [None] * (T + 1)
    for t in range(T):
        Fb.append([any(Fb[t][i] and G[t][i][j] > 0 for i in range(nx)) for j in range(nx)])
    Bb[T] = [x > 0 for x in g]
    for t in reversed(range(T)):
        Bb[t] = [any(G[t][i][j] > 0 and Bb[t + 1][j] for j in range(nx)) for i in range(nx)]
    on_path = [[False] * nx for _ in range(T + 1)]
    for path in product(range(nx), repeat=T + 1):
        if a0[path[0]] > 0 and g[path[-1]] > 0 and all(G[t][path[t]][path[t + 1]] > 0 for t in range(T)):
            for t in range(T + 1):
                on_path[t][path[t]] = True
    for t in range(T + 1):
        for i in range(nx):
            ok81 &= on_path[t][i] == (Fb[t][i] and Bb[t][i]) == (alpha[t][i] * beta[t][i] > 0)
    z = next(iter(Z))
    if z > 0:
        for t in range(T):
            for i in range(nx):
                if beta[t][i] > 0:
                    ok81 &= sum(G[t][i][j] * beta[t + 1][j] for j in range(nx)) / beta[t][i] == 1
    cases81 += 1
check("thm_8_1_two_boundary", ok81, {"cases": cases81})

# Section 10: projected commutator identity, and the quaternion holonomies
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def sub(A, B):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(A, B)]
def tr(A):
    return [list(r) for r in zip(*A)]
ok10 = True
for _ in range(50):
    n, k = 4, random.randint(1, 3)
    A = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    B = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    cols = random.sample(range(n), k)
    T = [[F(int(j == c)) for j in range(n)] for c in cols]
    Pi = mm(tr(T), T); Q = sub([[F(int(i == j)) for j in range(n)] for i in range(n)], Pi)
    lhs = mm(mm(T, sub(mm(A, B), mm(B, A))), tr(T))
    tA, tB = mm(mm(T, A), tr(T)), mm(mm(T, B), tr(T))
    defect = sub(mm(mm(mm(mm(T, A), Q), B), tr(T)), mm(mm(mm(mm(T, B), Q), A), tr(T)))
    rhs = [[x + y for x, y in zip(r, s)] for r, s in zip(sub(mm(tA, tB), mm(tB, tA)), defect)]
    ok10 &= lhs == rhs
U = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]   # left multiplication by i on (1,i,j,k)
V = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]   # left multiplication by j
negI = [[-int(i == j) for j in range(4)] for i in range(4)]
UV, VU = mm(U, V), mm(V, U)
check("sec_10_projected_commutator", ok10)
check("sec_10_quaternion_holonomy", mm(U, U) == negI and mm(V, V) == negI and UV == [[-x for x in r] for r in VU] and UV != VU)

data = {"checks": checks, "all_checks_pass": all(c["pass"] for c in checks.values())}
raw = json.dumps(data, indent=2, sort_keys=True)
data["receipt_sha256_without_hash_field"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
print(json.dumps({k: v["pass"] for k, v in checks.items()}, indent=1))
assert data["all_checks_pass"]
