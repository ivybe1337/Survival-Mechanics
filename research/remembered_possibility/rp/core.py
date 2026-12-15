"""Finite diagnostic, no external dependencies. The learner only receives rows."""
from dataclasses import dataclass
from itertools import product, combinations
from typing import Iterable

Bits = tuple[int, ...]
Rule = tuple[int, ...]  # signed 1-based column IDs, AND, empty means true
Rows = list[tuple[Bits, int]]


def evaluate(rule: Rule, x: Bits) -> int:
    if any(i == 0 or abs(i) > len(x) for i in rule):
        raise ValueError("invalid feature")
    return int(all(x[abs(i)-1] == int(i > 0) for i in rule))


def candidates(n: int, maximum: int, parent: Rule = ()) -> Iterable[Rule]:
    """A parent changes priority only. Count a duplicate once."""
    seen = set()
    def canonical(r):
        return tuple(sorted(r, key=abs))
    available = [i for i in range(1, n+1) if i not in set(map(abs, parent))]
    if parent:
        if len(available) != n-len(parent) or 0 in parent or len(parent) > maximum:
            raise ValueError("invalid parent")
        for k in range(maximum-len(parent)+1):
            for cols in combinations(available, k):
                for signs in product((1,-1), repeat=k):
                    r = canonical(parent + tuple(i*s for i,s in zip(cols, signs)))
                    seen.add(r)
                    yield r
    for k in range(maximum+1):
        for cols in combinations(range(1,n+1), k):
            for signs in product((1,-1), repeat=k):
                r = tuple(i*s for i,s in zip(cols, signs))
                if r not in seen:
                    yield r


@dataclass(frozen=True)
class Fit:
    rule: Rule | None
    checks: int
    rows_scored: int
    literals_scored: int


def fit(rows: Rows, budget: int, parent: Rule = (), maximum: int = 3) -> Fit:
    if not rows or budget < 0 or maximum < 0:
        raise ValueError("invalid training request")
    n = len(rows[0][0])
    if any(len(x) != n or y not in (0,1) or any(i not in (0,1) for i in x)
           for x,y in rows):
        raise ValueError("expected binary rows of constant width")
    count = slots = 0
    for rule in candidates(n, maximum, parent):
        if count >= budget:
            break
        count += 1
        slots += len(rule)*len(rows)
        # Fixed rows per hypothesis. slots is a nominal cost, not CPU time.
        guesses = [evaluate(rule, x) for x,_ in rows]
        if guesses == [y for _,y in rows]:
            return Fit(rule, count, count*len(rows), slots)
    return Fit(None, count, count*len(rows), slots)


def transition(x: Bits, stage: str, order: str) -> int:
    """Independent simulator. C closes a cover, P places a part."""
    if stage not in ('source','transfer','unrelated') or order not in ('CP','PC'):
        raise ValueError("unknown stage or order")
    if len(x) != 8 or any(v not in (0,1) for v in x):
        raise ValueError("expected eight binary features")
    shut = False
    for action in order:
        if action == 'C':
            shut = True
        elif shut:
            obstructs, needs, bypass = x[0], x[1], x[2]
            if stage == 'unrelated':
                obstructs, needs, bypass = x[3], x[4], x[5]
            if obstructs and needs and (stage == 'source' or not bypass):
                return 0
    return 1


def dataset(stage: str, parity: int) -> Rows:
    if parity not in (0,1):
        raise ValueError("split must be 0 or 1")
    return [(x, 1-transition(x, stage, 'CP'))
            for x in product((0,1), repeat=8) if sum(x)%2 == parity]


def accuracy(rule: Rule | None, rows: Rows):
    if rule is None:
        return None
    return sum(evaluate(rule,x)==y for x,y in rows)/len(rows)


def conflict(rows: Rows, visible: tuple[int,...]):
    """Return two histories with identical projected inputs and opposite labels."""
    seen = {}
    for x,y in rows:
        key = tuple(x[i] for i in visible)
        if key in seen and seen[key][1] != y:
            return seen[key], (x,y)
        seen[key] = (x,y)
    return None


def intersection_fit(rows: Rows) -> Rule | None:
    """Classical conjunction learner. One pass over positives, then verify."""
    positives = [x for x,y in rows if y]
    if not positives:
        return None
    rule = tuple(i if col[0] else -i
                 for i,col in enumerate(zip(*positives),1)
                 if min(col)==max(col))
    return rule if all(evaluate(rule,x)==y for x,y in rows) else None
