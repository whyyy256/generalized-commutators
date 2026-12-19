"""Checks for Lie_application06.md. Python 3.10+, no external packages."""
from itertools import combinations, permutations, product
from math import gcd
from check_higher import diag, mul, rank, shift, standard, trace_period, unit


def weighted_four(x):
    """Compute S4(Y,Z,U,diag(x)) on the seven basis vectors over Z."""
    d = len(x)
    factors = [(1, [1]*d), (1, range(d)), (-2, [1]*d), (0, x)]
    out = [0]*d
    for perm in permutations(range(4)):
        s = (-1)**sum(a > b for i, b in enumerate(perm) for a in perm[:i])
        for i in range(d):
            j, value = i, s
            for letter in reversed(perm):
                step, weights = factors[letter]
                value *= weights[j]
                j = (j+step) % d
            assert i == j
            out[i] += value
    return out


def graph_period(graph):
    """Strongly connected graph; self-loops count as edges."""
    depth = {0: 0}
    queue = [0]
    for u in queue:
        for v in graph[u]:
            if v not in depth:
                depth[v] = depth[u]+1
                queue.append(v)
    assert len(depth) == len(graph)
    return gcd(*(depth[u]+1-depth[v] for u in graph for v in graph[u]))


def check_seven():
    d = 7
    x = [174, 141, -470, -98, -360, 249, 0]
    y = [1, 2, 4, 8, 16, 32, -63]
    assert weighted_four(x) == [14*t for t in y]
    T = [weighted_four([int(i == j) for i in range(d)]) for j in range(d)]
    assert all(T[i][j] == -T[j][i] for i, j in product(range(d), repeat=2))
    assert all(sum(v) == 0 for v in T)
    assert rank(T, 101) == 6  # minor nonzero over Q, and T kills constants
    assert all(sum(J) for r in range(1, d) for J in combinations(y, r))
    assert sum(a*b for a, b in zip(x, y)) == 0
    A = [shift([1]*d), shift(list(range(d))), shift([1]*d, -2), diag(x)]
    assert standard(A, d, 101) == diag([14*t % 101 for t in y])
    graph = {i: [j for j in range(d) if any(X[j*d+i] for X in A)] for i in range(d)}
    assert graph_period(graph) == 1
    print("7x7 over Q: S4, rank 6 completion on diagonals, 126 subset tests, graph period 1")


def check_trace_form():
    # Matrix of X -> S_l(A_1,...,A_{l-1},X) paired with transpose units.
    for p in (2, 3, 101):
        for d, l in ((2, 2), (3, 4), (4, 6)):
            m = l//2
            fixed = [shift([pow(i+1, j, p) for i in range(d)]) for j in range(m)]
            fixed += [diag([pow(i+1, j, p) for i in range(d)]) for j in range(1, m)]
            E = [unit(d, i, j) for i, j in product(range(d), repeat=2)]
            cols = [standard(fixed+[u], d, p) for u in E]
            for i, j, a, b in product(range(d), repeat=4):
                assert (cols[i*d+j][b*d+a]+cols[a*d+b][j*d+i]) % p == 0
                if (i, j) == (a, b):
                    assert not cols[i*d+j][j*d+i]
            assert rank(cols, p) % 2 == 0
    print("Alternating trace form: 9 field/dimension cases, including characteristic 2")


def check_clock():
    p, d = 7, 3
    A = [diag([1, 2, 4]), shift([1]*3)]
    C = standard(A, d, p)
    # Spectral projectors for C over F_7, zeta=2 (a primitive cubic root).
    I = diag([1]*3)
    eigen = [1, 2, 4]
    P = {}
    for u in eigen:
        R = I
        for v in eigen:
            if u == v:
                continue
            factor = tuple((x-v*y)*pow(u-v, -1, p) % p for x, y in zip(C, I))
            R = mul(R, factor, d, p)
        assert any(R) and mul(R, R, d, p) == R
        P[u] = R
    graph = {i: [j for j, v in enumerate(eigen)
                 if any(any(mul(mul(P[v], a, d, p), P[u], d, p)) for a in A)]
             for i, u in enumerate(eigen)}
    r, _ = trace_period(A, d, p)
    assert r == 3 and graph_period(graph) == gcd(r, 2) == 1
    print("C_2 clock example over F_7: maximum period 3, spectral graph period 1")


def check_bounds():
    bounds = [max(v+(v-1)*((b-v)//2) for v in range(1, b+1))
              for b in range(1, 13)]
    assert bounds[:6] == [1, 2, 3, 4, 5, 7]
    # E12 and E21 act on a single binary coordinate. Their bracket is diagonal.
    # Verify all distinct pairs via direct action on the computational basis.
    for a in range(1, 8):
        d = 1 << a
        def act(i, u):
            bit = 1 << (i//2)
            if u is None or bool(u & bit) == bool(i % 2):
                return None
            return u ^ bit
        nonzero = []
        for i, j in combinations(range(2*a), 2):
            bracket = [0]*d
            for u in range(d):
                v = act(i, act(j, u))
                w = act(j, act(i, u))
                if v != w:
                    assert v in (None, u) and w in (None, u)
                    bracket[u] = int(v == u)-int(w == u)
            if any(bracket):
                nonzero.append(bracket)
        assert len(nonzero) == rank(nonzero, 101) == a
    print("Unrefined B(1),...,B(12):", bounds)
    print("Tensor examples: bracket rank a=1,...,7, dimension through 128")


if __name__ == "__main__":
    check_seven()
    check_trace_form()
    check_clock()
    check_bounds()
