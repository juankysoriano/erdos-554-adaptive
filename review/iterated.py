"""Finite spot checks for the iterated-logarithm game.

The only dependencies are the Python standard library. The large random
tables in the paper are existence arguments. These examples test the
deterministic implications on deliberately small inputs.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def require(condition, note):
    if not condition:
        raise AssertionError(note)


def trees():
    # At height two, enumerate every survivor set. At a first letter
    # a suffix with at most r members can always be hit.
    total = minimal = 0
    for w, r in [(3, 1), (4, 2)]:
        size = (r + 1) ** 2
        distinct = set()
        for bits in range(1 << (w*w)):
            rows = tuple(((bits >> (i*w)) & ((1 << w)-1)).bit_count() for i in range(w))
            total += 1
            if sum(n > r for n in rows) <= r:
                continue
            require(sum(rows) >= size, "losing list too small")
            if sum(rows) == size:
                distinct.add(bits)
        require(len(distinct) == comb(w, r+1) ** (r+2), "ordered siblings counted twice")
        minimal += len(distinct)
    return total, minimal


def select(words, k, blocked):
    """Choose one event of each record, without using any blocked labels."""
    if not words:
        return {}
    require(len(words) < 2**k and 2*k + len(blocked) <= len(words[0]), "room")
    first = Counter(word[0] for word in words)
    heavy = [p for p, n in first.items() if n >= 2**(k-1)]
    require(len(heavy) <= 1, "two heavy branches")
    guess = next((p for p in heavy if p[1] not in blocked), None)
    spent = blocked if guess is None else blocked | {guess[1]}
    ans = {}
    for p, n in first.items():
        tails = [word[1:] for word in words if word[0] == p]
        if p == guess:
            ans.update({(p,) + t: p for t in tails})
            continue
        new_k = k - (n < 2**(k-1))
        choices = select(tails, new_k, spent - {p[1]})
        ans.update({(p,) + tail: hit for tail, hit in choices.items()})
    return ans


def compatible(choices, blocked):
    for w, p in choices.items():
        if p not in w or p[1] in blocked:
            return False
    for (w, (t, a)), (v, (u, b)) in combinations(choices.items(), 2):
        if a != b or t == u:
            continue
        cut = min(t, u)
        if tuple(p for p in w if p[0] < cut) == tuple(p for p in v if p[0] < cut):
            return False
    return True


def short_lists():
    nlists = picks = 0
    for m, blocked in [(4, set()), (5, {0})]:
        # Include skipped times and words with the same label order but
        # different event times.
        words = [tuple(zip(times, seq)) for seq in permutations(range(m))
                 for times in (tuple(range(m)), tuple(range(1, m+1)))]
        if m == 5:
            words = words[::5]
        for size in (1, 2, 3):
            for group in combinations(words, size):
                pick = select(group, 2, blocked)
                require(len(pick) == size and compatible(pick, blocked), "unsafe choices")
                nlists += 1
                picks += size
    u, v = ((0, 0), (1, 1)), ((1, 0), (2, 1))
    require(not compatible({u: u[0], v: v[0]}, set()), "undetected repeated label")
    require(not compatible({u: u[0]}, {0}), "undetected forbidden label")
    return nlists, picks


def subsets(items, maximum=None):
    it = tuple(items)
    for n in range(1 + (len(it) if maximum is None else min(len(it), maximum))):
        for chosen in combinations(it, n):
            yield frozenset(chosen)


def hall():
    # Compare weighted Hall inequalities against a direct disjoint allocation.
    requests = list(subsets(range(4)))
    count = feasible = 0
    for family in product(requests, repeat=3):
        for weights in [(1, 1, 1), (1, 2, 1), (0, 2, 2)]:
            holds = all(len(frozenset().union(*(family[i] for i in I))) >=
                        sum(weights[i] for i in I) for I in subsets(range(3)))
            direct = any(len(set().union(*f)) == sum(weights)
                         for f in product(*(combinations(a, w) for a, w in zip(family, weights))))
            require(holds == direct, "weighted Hall mismatch")
            count += 1
            feasible += holds
    return count, feasible


def giants(e):
    times = (0, 1)
    weights = (1, 2, 4) if e == 1 else (1, 2, 4, 8)
    budget = max(2 + 4*e, weights[-1] + 2*e)
    size = 4*sum(weights)

    def cell(side, a, b, level):
        start = 4*sum(weights[:level]) + 2*weights[level]*((a + b + side) % 2)
        return tuple(range(start, start + 2*weights[level]))

    def plan(side, t, errors, escalate=True):
        # Both arrays are disjoint on each line by construction. The
        # adversary picks its exceptions before any bets are read.
        requests = {(u, 0) for u in times}
        cells = set()
        bad = 0
        for u, level in product(times, range(len(weights))):
            arr = cell(side, t, u, level)
            require(not (cells & set(arr)), "line overlap")
            cells.update(arr)
            if len(errors.intersection(arr)) >= weights[level]:
                bad += weights[level]
                if escalate:
                    requests.add((u, level+1))
        require(bad <= 2*e, "bad mass")
        require(sum(weights[l] for u, l in requests) <= budget, "demand")
        result = {u: set() for u in times}
        for u, l in requests:
            result[u].update(cell(1-side, t, u, l)[:weights[l]])
        require(result[0].isdisjoint(result[1]), "reused bet")
        return result

    # All exception sets of size at most one. For three exceptions
    # enumerate sets concentrated on the first two levels, with extra
    # cases at the next level. Include simultaneous double misses.
    events = list(subsets(range(size if e == 1 else 13), e))
    plans = {(side, t, z): plan(side, t, z)
             for side, t, z in product(times, times, events)}
    pairs = escalated = 0
    for a, b, x, y in product(times, times, events, events):
        g = plans[0, a, x][b]
        h = plans[1, b, y][a]
        require(g - y or h - x, "simultaneous miss")
        pairs += 1
        escalated += len(g) >= 7 and len(h) >= 7
    z0 = frozenset(cell(0, 0, 0, 0)[:1])
    z1 = frozenset(cell(1, 0, 0, 0)[:1])
    require(plan(0, 0, z0, False)[0] <= z1 and plan(1, 0, z1, False)[0] <= z0,
            "negative control with escalation disabled failed")
    if e == 3:
        require(escalated > 0, "missing two-level escalation")
    return pairs, escalated


if __name__ == "__main__":
    print("PASS  survivor sets and minimal losing sets", *trees())
    print("PASS  short lists and selected hits", *short_lists())
    print("PASS  weighted families and feasible allocations", *hall())
    for limit in [1, 3]:
        print("PASS  large-arrival pairs and double escalations", *giants(limit))
    print("PASS  negative controls for repeated and forbidden labels and disabled escalation")
