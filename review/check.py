"""Finite checks for the strategies in adaptive.pdf. Python 3.10+.

The examples use small parameters. No test establishes an asymptotic
statement. Times, labels and colour indices in this script start at zero.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run without -O. These checks require assertions.")


def subsets(items, size):
    return combinations(sorted(items), size)


@lru_cache(maxsize=16384)
def strategy(words, r):
    """Return a strategy tree or a tuple of distinct obstruction leaves."""
    if not words:
        return ({}, {}), ()
    if words[0] == ():
        return None, ((),)
    predict, continue_at = {}, {}
    losing = []
    for t in sorted(set(w[0] for w in words)):
        remaining = tuple(w[1:] for w in words if w[0] == t)
        child, obstruction = strategy(remaining, r)
        if child is None:
            predict[t] = len(predict)
            losing.extend((t, *w) for w in obstruction)
            if len(predict) > r:
                return None, tuple(losing)
        else:
            continue_at[t] = child
    return (predict, continue_at), ()


def tree_shape(leaves, m, r):
    assert len(set(leaves)) == len(leaves) == (r+1)**m
    if not m:
        return 0
    roots = set(w[0] for w in leaves)
    assert len(roots) == r+1
    edges = sum(1+tree_shape([w[1:] for w in leaves if w[0] == t],
                             m-1, r) for t in roots)
    assert edges <= 2*(len(leaves)-1)
    return edges


def act(tree, parts, j, x):
    """The time-t guesses are set before seeing arrivals at time t."""
    log, observed, spent = [], [], set()
    for t in range(j):
        step = len(observed)
        active = step < len(parts) and tree is not None
        pred = tree[0] if active else {}
        now = parts[step][pred[t]] if t in pred else ()
        assert spent.isdisjoint(now)
        spent.update(now)
        log.append(now)
        # Only now read the arrivals and the next possible event.
        arrived = {i for i, u in enumerate(x) if u == t}
        if step < len(parts) and all(arrived.intersection(g) for g in parts[step]):
            observed.append(t)
            if active:
                tree = tree[1].get(t)
    return log, tuple(observed)


def record(x, parts, j):
    previous, out = -1, []
    for group in parts:
        times = set.intersection(*({x[i] for i in g} for g in group))
        t = min((t for t in times if t > previous), default=j)
        if t == j:
            break
        out.append(t)
        previous = t
    return tuple(out)


def check_records():
    lists = losses = 0
    for j, r, m in ((2, 1, 3), (3, 1, 2), (3, 2, 2), (6, 2, 2)):
        words = list(product(range(j), repeat=m) if j <= 3
                     else subsets(range(j), m))
        for mask in range(1 << len(words)):
            chosen = tuple(w for i, w in enumerate(words) if mask >> i & 1)
            plan, leaves = strategy(chosen, r)
            if plan is None:
                assert set(leaves) <= set(chosen)
                tree_shape(leaves, m, r)
                losses += 1
            else:
                for w in chosen:
                    node = plan
                    for t in w:
                        assert len(node[0]) <= r
                        if t in node[0]:
                            break
                        node = node[1][t]
                    else:
                        raise AssertionError("a planned word was missed")
            lists += 1
    assert losses > 0
    print("PASS ", lists, "lists, including", losses, "losing trees")


def check_readout():
    trials = hits = 0
    for j, parts in (
        (4, (((0, 1),), ((2, 3),))),
        (5, (((0,), (1,)), ((2,), (3,)))),
        (5, (((0,),), ((1,),), ((2,),))),
    ):
        r = len(parts[0])
        m = len(parts)
        d = sum(len(p) for g in parts for p in g)
        records = list(subsets(range(j), m))
        streams = [(x, record(x, parts, j)) for x in product(range(j), repeat=d)]
        for mask in range(1 << len(records)):
            chosen = tuple(w for i, w in enumerate(records) if mask >> i & 1)
            plan, _ = strategy(chosen, r)
            if plan is None:
                continue
            seen = {}
            for x, w in streams:
                log, computed = act(plan, parts, j, x)
                assert w == computed
                for t, guess in enumerate(log):
                    key = (t, tuple(min(t, u) for u in x))
                    assert seen.setdefault(key, guess) == guess
                if w in chosen:
                    assert any(x[i] == t for t, guess in enumerate(log) for i in guess)
                    hits += 1
                trials += 1
    print("PASS ", trials, "online readouts,", hits, "required hits")


def check_masks():
    # All words, all possible choices of a mask from a small family.
    d, j, K = 5, 3, 2
    inputs = tuple(product(range(j), repeat=d))
    masks = tuple(subsets(range(d), 1))
    seen = {}
    plays = 0
    for y in inputs:
        sigma = tuple(sorted((u, i) for i, u in enumerate(y))[:K])
        tau = sigma[-1][0]
        if y.count(tau) >= 3:
            continue
        assert tau < j-1
        for mask in masks:
            E = tuple(i for i, u in enumerate(y) if u > tau and i not in mask)
            missed = 0
            key = (tau, tuple(min(tau+1, u) for u in y), mask)
            assert seen.setdefault(key, (sigma, E)) == (sigma, E)
            for F in inputs:
                scheduled = [(i, F[i]) for i in E if F[i] > tau]
                hit = any(y[i] == t for i, t in scheduled)
                assert hit == any(F[i] == y[i] for i in E)
                missed += not hit
                plays += 1
            assert missed == (j-1)**len(E) * j**(d-len(E))
    print("PASS ", plays, "restricted words with exact miss counts")


def small_game(x, y):
    """A two-time example of the exceptional and after-prefix rules."""
    tau = min(y)
    exceptional = y.count(tau) >= 4
    guess_x = {(0, tau if exceptional else 1)}
    guess_y = {(i, 1-x[0]) for i in range(3)}
    if not exceptional:
        guess_y.update((i, 1) for i in range(3, 6) if y[i] > tau)
    return guess_x, guess_y


def legal(guesses, target, known, seen):
    assert len({i for i, t in guesses}) == len(guesses)
    for t in range(2):
        history = tuple(min(u, t) for u in target)
        key = (known, t, history)
        now = frozenset(i for i, u in guesses if u == t)
        assert seen.setdefault(key, now) == now
    return any(target[i] == t for i, t in guesses)


def check_game():
    seen_x, seen_y, count = {}, {}, 0
    for x, y in product(product(range(2), repeat=6), repeat=2):
        gx, gy = small_game(x, y)
        left = legal(gx, x, y, seen_x)
        right = legal(gy, y, x, seen_y)
        assert left or right
        count += 1
    print("PASS ", count, "pairs in the two-time game")

def histories(palette, t):
    for first in subsets(palette, t):
        rest = set(palette).difference(first)
        if not rest:
            yield (first,)
        else:
            for tail in histories(rest, t):
                yield (first,) + tail


def edge(x, y, faulty=False):
    while x[0] == y[0]:
        x, y = x[1:], y[1:]
    if y[0] < x[0]:
        x, y = y, x
    a = min(set(y[0])-set(x[0]))
    b = min(set(x[0])-set(y[0]))
    # With one or two old slots the two players cover equality and
    # inequality, respectively, in the one-coordinate game.
    return a if faulty or (a in x[1]) == (b in y[1]) else b


def check_colouring():
    t = 2
    V = list(histories(range(3*t), t))
    assert len(V) == factorial(3*t)//factorial(t)**3
    assert len(V) >= factorial(3)**t
    I = range(len(V))
    E = {(i, j): edge(V[i], V[j]) for i, j in subsets(I, 2)}
    for (i, j), c in E.items():
        assert c == edge(V[j], V[i])
        ti, tj = (next(a for a, part in enumerate(V[u]) if c in part) for u in (i, j))
        assert ti != tj
        assert V[i][:min(ti, tj)] == V[j][:min(ti, tj)]
    assert not any(E[i, j] == E[i, h] == E[j, h] for i, j, h in subsets(I, 3))
    print("PASS ", len(V), "histories,", len(E), "edges,", comb(len(V), 3), "triples")
    assert any(edge(x, y, True) == edge(x, z, True) == edge(y, z, True)
               for x, y, z in combinations(V, 3))
    print("PASS  ignoring the prediction rule permits a monochromatic triangle")


def check_controls():
    def rejected(test):
        try:
            test()
        except AssertionError:
            return
        raise AssertionError("invalid strategy accepted")

    rejected(lambda: legal({(0, 0), (0, 1)}, (1,), (), {}))
    seen = {}
    legal({(0, 0)}, (0,), (), seen)
    rejected(lambda: legal(set(), (1,), (), seen))
    x, y = (1, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0)
    _, gy = small_game(x, y)
    assert not legal(gy, y, x, {})
    print("PASS  repeat, look-ahead and one-sided-coverage controls")


if __name__ == "__main__":
    check_records()
    check_readout()
    check_masks()
    check_game()
    check_colouring()
    check_controls()
