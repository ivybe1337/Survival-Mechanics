"""Receipt H2: the feasibility guard in Proposition 6.1(c).

The n-step value of a policy pi is
    v^0(h) = 0,
    v^{n+1}(h) = r(h, pi(h)) + v^n(h pi(h))  if pi(h) is in A(h),
    v^{n+1}(h) = bottom                        otherwise,
with x + bottom = bottom. The guard is on the move the policy actually makes,
not on whether some feasible move exists.

Rule: V_bb, a trace is admissible iff 'bb' never occurs. Alphabet {a, b}.
Integer arithmetic only, deterministic.

Checks:
  1. Regressions at h = b: A(b) = {a}. A policy that plays b gets bottom
     (the earlier guard "A(h) nonempty" credited r(b, b)); a policy that
     plays a gets a finite value.
  2. Empty feasible set: A(bb) is empty, so every policy gets bottom at
     horizon >= 1.
  3. Zero horizon: v^0 = 0 at every history, dead ones included.
  4. Invariance: J(h) = J(h') implies v^n(h) = v^n(h') for policies that
     do make infeasible moves, bottom values included.
"""
from __future__ import annotations
import hashlib
import json
from itertools import product
from pathlib import Path

OUT = Path(__file__).with_name("value_guard_receipt.json")
ALPHA = ("a", "b")
BOT = None
N = 5
MAX_STEPS = 6
SUFFIX_HORIZON = 8


def survives(w: str) -> bool:
    return "bb" not in w


def words_upto(max_len):
    yield ""
    for n in range(1, max_len + 1):
        for tup in product(ALPHA, repeat=n):
            yield "".join(tup)


def kappa(h: str):
    return tuple(int(survives(h + z)) for z in words_upto(SUFFIX_HORIZON))


def epsilon(h: str) -> int:
    return len(h) % 3


def J(h: str):
    return (epsilon(h), kappa(h))


def feasible(h: str):
    return frozenset(e for e in ALPHA if survives(h + e))


def r(h: str, e: str) -> int:
    return epsilon(h) * 2 + (1 if e == "a" else 0)


def value(pi, h: str, n: int):
    if n == 0:
        return 0
    e = pi(h)
    if e not in feasible(h):
        return BOT
    rest = value(pi, h + e, n - 1)
    return BOT if rest is BOT else r(h, e) + rest


def value_old_guard(pi, h: str, n: int):
    """The earlier definition, kept only to show the regression."""
    if n == 0:
        return 0
    if not feasible(h):
        return BOT
    e = pi(h)
    rest = value_old_guard(pi, h + e, n - 1)
    return BOT if rest is BOT else r(h, e) + rest


def last_symbol_class(h: str) -> str:
    if not survives(h):
        return "D"
    return "B" if h.endswith("b") else "A"


POLICIES = {
    "always_a": lambda h: "a",
    "always_b": lambda h: "b",
    "eps_parity": lambda h: "a" if epsilon(h) % 2 == 0 else "b",
    "kappa_greedy_b": lambda h: "b" if last_symbol_class(h) == "A" else "a",
}

# 1. Regressions at h = b.
reg = {
    "A_of_b": sorted(feasible("b")),
    "always_b_new_v1": value(POLICIES["always_b"], "b", 1),
    "always_b_old_v1": value_old_guard(POLICIES["always_b"], "b", 1),
    "always_a_new_v1": value(POLICIES["always_a"], "b", 1),
}
reg["regression_pass"] = (
    reg["A_of_b"] == ["a"]
    and reg["always_b_new_v1"] is BOT
    and reg["always_b_old_v1"] is not BOT
    and reg["always_a_new_v1"] == r("b", "a")
)

# 2. Empty feasible set.
empty = {
    "A_of_bb": sorted(feasible("bb")),
    "values": {name: [value(pi, "bb", n) for n in range(1, MAX_STEPS + 1)] for name, pi in POLICIES.items()},
}
empty["empty_feasible_pass"] = empty["A_of_bb"] == [] and all(
    v is BOT for vals in empty["values"].values() for v in vals
)

# 3. Zero horizon.
hist = list(words_upto(N))
zero_bad = [[name, h] for name, pi in POLICIES.items() for h in hist if value(pi, h, 0) != 0]
zero = {"histories_checked": len(hist) * len(POLICIES), "zero_horizon_violations": len(zero_bad)}

# 4. Invariance under J, all histories (dead ones included).
groups = {}
for h in hist:
    groups.setdefault(J(h), []).append(h)
pairs = 0
bottoms = 0
bad = []
for name, pi in POLICIES.items():
    for n in range(MAX_STEPS + 1):
        for group in groups.values():
            for i in range(len(group)):
                for k in range(i + 1, len(group)):
                    h, hp = group[i], group[k]
                    v1, v2 = value(pi, h, n), value(pi, hp, n)
                    pairs += 1
                    bottoms += v1 is BOT
                    if v1 != v2:
                        bad.append([name, n, h, hp, v1, v2])
inv = {
    "pairs_checked": pairs,
    "pairs_with_bottom_value": bottoms,
    "invariance_violations": len(bad),
    "examples": bad[:5],
}

receipt = {
    "receipt_H2_value_guard_6_1c": {
        "alphabet": ALPHA,
        "survival_rule": "trace survives iff substring 'bb' never occurs",
        "guard": "v^{n+1}(h) is bottom unless pi(h) is in A(h)",
        "regression_at_b": reg,
        "empty_feasible_set": empty,
        "zero_horizon": zero,
        "invariance": inv,
        "all_checks_pass": reg["regression_pass"] and empty["empty_feasible_pass"]
        and zero["zero_horizon_violations"] == 0 and inv["invariance_violations"] == 0
        and bottoms > 0,
    }
}

raw = json.dumps(receipt, indent=2, sort_keys=True)
receipt["receipt_sha256_without_hash_field"] = hashlib.sha256(raw.encode()).hexdigest()
OUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")

print("regression_at_b:", reg["regression_pass"])
print("empty_feasible_set:", empty["empty_feasible_pass"])
print("zero_horizon_violations:", zero["zero_horizon_violations"])
print("pairs_checked:", pairs, "with_bottom:", bottoms, "violations:", len(bad))
print("all_checks_pass:", receipt["receipt_H2_value_guard_6_1c"]["all_checks_pass"])
print("sha256:", receipt["receipt_sha256_without_hash_field"])
