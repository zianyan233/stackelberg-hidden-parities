#!/usr/bin/env python3
"""Check the physical game using explicit best replies and exact fractions."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import defaultdict
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Run without -O; checks are assertions.")

SILENT = 2
ACTS = range(3)


@lru_cache(maxsize=None)
def pay(m, a):
    r = sum(b != SILENT for b in a)
    if r < m:
        return Q(r, 4*m)
    return Q(3 + (-1)**a.count(1), 4)


def representative(c, t):
    """Below/equal/above threshold (0,1,2). Return None if infeasible."""
    npositive = len(c) - c.count(0)
    slack = 1 - t*npositive
    if slack < 0 or (slack == 0 and 2 in c):
        return None
    if 2 in c:
        x = tuple((0, t, t + slack/c.count(2))[i] for i in c)
    else:
        if 0 not in c or not 0 <= slack < c.count(0)*t:
            return None
        x = tuple(t if i else slack/c.count(0) for i in c)
    assert sum(x) == 1 and min(x) >= 0
    assert tuple(int(a >= t) + int(a > t) for a in x) == c
    return x


def run(m):
    n = 2*m
    t = Q(2, n+1)
    I = range(n)
    types = tuple(product(range(2), repeat=n))
    actions = tuple(product(ACTS, repeat=n))
    for a in actions:
        assert 0 <= pay(m, a) <= 1
    # Generate the original pure utility tensor; do not identify the optimal
    # actions algebraically before evaluating this tensor against x.
    v = {(i, b, a): tuple(t if a == SILENT else int(i == l and a == b) for l in I)
         for i in I for b in (0, 1) for a in ACTS}
    assert all(0 <= y <= 1 for vec in v.values() for y in vec)
    regions = joint_responses = alternatives = 0
    reports = {}
    for c in product(range(3), repeat=n):
        x = representative(c, t)
        assert (x is not None) == (sum(i != 0 for i in c) <= m)
        if x is None:
            continue
        regions += 1
        q = tuple(i for i in I if c[i] != 0)
        br = {}
        for i in I:
            for b in (0, 1):
                u = [sum(h*g for h, g in zip(x, v[i, b, a])) for a in ACTS]
                br[i, b] = tuple(a for a in ACTS if u[a] == max(u))
        observed = []
        for theta in types:
            a = tuple(theta[i] if i in q else SILENT for i in I)
            choices = tuple(product(*(br[i, theta[i]] for i in I)))
            assert a in choices
            for candidate in choices:
                if a != candidate:
                    assert pay(m, candidate) < pay(m, a)
                    alternatives += 1
            joint_responses += 1
            observed.append(a)
        assert reports.setdefault(q, observed) == observed
    arms = tuple(q for q in reports if len(q) == m)
    assert len(arms) == comb(n, m)
    assert len(reports) == sum(comb(n, i) for i in range(m+1))
    laws = 0
    for j in arms:
        x = tuple(Q(int(i in j), m) for i in I)
        assert sum(x) == 1
        assert tuple(i for i in I if x[i] > t) == j
        parity = [(-1)**sum(theta[i] for i in j) for theta in types]
        assert sum(parity) == 0
        for gamma in (Q(1, 4), Q(1, 2), Q(1, 7)):
            d, h = gamma.denominator, gamma.numerator
            weights = tuple(d + h*p for p in parity)
            total = d*len(types)
            assert min(weights) > 0 and sum(weights) == total
            for q, arr in reports.items():
                hist = defaultdict(int)
                for w, a in zip(weights, arr):
                    hist[a] += w
                assert len(hist) == 2**len(q) and sum(hist.values()) == total
                for a, w in hist.items():
                    null = Q(1, 2**len(q))
                    multiplier = (1 + gamma*(-1)**a.count(1)) if q == j else 1
                    assert Q(w, total) == null*multiplier
                reward = sum(w*pay(m, a) for a, w in hist.items()) / total
                predicted = Q(len(q), 4*m) if len(q) < m else (Q(3) + (gamma if q == j else 0))/4
                assert reward == predicted
                assert (3+gamma)/4 - reward >= (gamma/4)*int(q != j)
                laws += 1
    return dict(m=m, arms=len(arms), feasible_cells=regions, action_profiles=len(actions),
                type_profiles=len(types), response_checks=joint_responses,
                strict_tie_comparisons=alternatives, observation_laws=laws)


if __name__ == "__main__":
    print(json.dumps([run(m) for m in range(1, 5)], indent=2, sort_keys=True))
