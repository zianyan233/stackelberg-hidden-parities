#!/usr/bin/env python3
"""Bayesian optimum over all adaptive policies, not rollouts of a heuristic.

The first DP recomputes all joint action likelihoods by integer enumeration
and keeps labelled posteriors; the second DP uses only the parity experiment
and sorted posteriors. Neither imports the physical-game test.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
import json

if not __debug__:
    raise SystemExit("Run without -O; checks are assertions.")


def direct(m, d, horizon):
    """Uniform secret. Maximize reward over the literal observed report vectors."""
    states = range(1 << (m+m))
    secrets = [j for j in states if j.bit_count() == m]
    M, denominator = len(secrets), d*len(states)
    experiments = []
    for q in states:
        k = q.bit_count()
        if k > m:
            continue
        rows = {}
        # The full reported vector is represented by (active mask, reported ones).
        for theta in states:
            y = theta & q
            masses = rows.setdefault(y, [0]*M)
            for a, j in enumerate(secrets):
                masses[a] += d + (1 if (theta & j).bit_count() % 2 == 0 else -1)
        # Reward units are 1/(4m).
        experiments.append([(v, k if k < m else (4*m if y.bit_count() % 2 == 0 else 2*m))
                            for y, v in rows.items()])
    powers = [denominator**t for t in range(horizon+1)]

    @lru_cache(None)
    def reward(t, w):
        if t == 0:
            return 0
        best = 0
        for rows in experiments:
            r = 0
            for masses, units in rows:
                child = tuple(a*b for a, b in zip(masses, w))
                r += units*sum(child)*powers[t-1]
                if t > 1:
                    r += reward(t-1, child)
            best = max(best, r)
        return best

    opt = Q(reward(horizon, (1,)*M), 4*m*M*powers[horizon])
    return Q(horizon*(3*d+1), 4*d) - opt, reward.cache_info().currsize


def reduced(m, d, horizon):
    """Minimize expected number of misses using the binary parity observations."""
    M, D = comb(2*m, m), 2*d
    powers = [D**t for t in range(horizon+1)]

    @lru_cache(None)
    def cost(t, w):
        # Scaled by D**t; w is an unnormalized posterior.
        if t == 1:
            return D*(sum(w) - max(w))
        base = [a*d for a in w]
        values = []
        for i, a in enumerate(w):
            if i and w[i-1] == a:
                continue
            v = (sum(w) - a)*powers[t]
            for sign in (1, -1):
                child = base.copy()
                child[i] += sign*a
                v += cost(t-1, tuple(sorted(child)))
            values.append(v)
        return min(values)

    v = cost(horizon, (1,)*M)
    return Q(v, 4*d*M*powers[horizon]), cost.cache_info().currsize


def test(m, d, t, paired):
    M = comb(2*m, m)
    assert m >= 1 and d >= 2 and t >= 1
    v, count = reduced(m, d, t)
    result = dict(m=m, T=t, arms=M, gamma=str(Q(1, d)), reduced_states=count, bayes_regret=str(v))
    if paired:
        w, count = direct(m, d, t)
        assert v == w
        result['direct_states'] = count
    if 16*t <= M*d*d:
        assert v >= Q(t, 32*d)
    if (t <= M and d == 4) or (t >= M and M*d*d == 16*t):
        assert (128*v)**2 >= min(t*t, M*t)
        result['calibrated'] = True
    return result


if __name__ == "__main__":
    pairs = [(m, d, t) for m in (1, 2) for d in (2, 4, 8) for t in range(1, 5)]
    pairs += [(3, 4, 2)]
    other = [(1, 8, 8), (1, 12, 18), (1, 16, 32), (2, 4, 6), (3, 4, 10), (4, 4, 8)]
    rows = [test(*args, True) for args in pairs] + [test(*args, False) for args in other]
    print(json.dumps(rows, indent=2, sort_keys=True))
