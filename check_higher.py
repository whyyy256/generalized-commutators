"""Exact checks for Lie_application03.md. Run with python3 check_higher.py.

Matrices are flat row-major tuples. Jacobians come from differentiating
the original homogeneous words, without using the rank reduction in §6.
Only Python's standard library is required.
"""
from itertools import combinations, permutations, product
from math import gcd, prod


def unit(d, i, j):
    return tuple(int(h == d*i+j) for h in range(d*d))


def diag(xs):
    return tuple(x if i == j else 0 for i, x in enumerate(xs)
                 for j in range(len(xs)))


def shift(xs, step=1):
    d = len(xs)
    return tuple(xs[j] if i == (j+step) % d else 0
                 for i in range(d) for j in range(d))


def mul(a, b, d, p):
    return tuple(sum(a[i*d+k]*b[k*d+j] for k in range(d)) % p
                 for i in range(d) for j in range(d))


def linear(terms):
    coefficients, vectors = zip(*terms)
    return tuple(sum(c*x for c, x in zip(coefficients, col))
                 for col in zip(*vectors))


def basis(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                scale = pow(v[i], -1, p)
                pivots[i] = tuple(scale*x % p for x in v)
                break
            v = [(x-v[i]*y) % p for x, y in zip(v, pivots[i])]
    return list(pivots.values())


def rank(rows, p):
    return len(basis(rows, p))


def word_rank(A, n, d, p):
    level = [diag([1]*d)]
    for _ in range(n):
        level = basis((mul(w, x, d, p) for w in level for x in A), p)
    return len(level)


def word_value(A, word, d, p):
    value = diag([1]*d)
    for i in word:
        value = mul(value, A[i], d, p)
    return value


def standard(A, d, p):
    # Expand along the first letter. Cache repeated subsets.
    cache = {(): diag([1]*d)}

    def alternating(indices):
        if indices not in cache:
            cache[indices] = linear(
                ((-1)**j, mul(A[i], alternating(indices[:j]+indices[j+1:]), d, p))
                for j, i in enumerate(indices))
        return cache[indices]
    return tuple(x % p for x in alternating(tuple(range(len(A)))))


def check_cubics():
    # All entries of the two integer relations 3P and 3Q are small.
    p = 1009
    for d, A, S in [
            (2, [diag([1, 1]), unit(2, 0, 1), unit(2, 1, 0)], diag([1, -1])),
            (3, [shift([1, 0, 0]), shift([0, 1, 1]), shift([0, 1, -1])],
             diag([2, 2, 2]))]:
        terms = [(3, (i,)*3) for i in range(3)]
        terms.extend((-1, perm) for perm in permutations(range(3)))
        for equation in (terms, terms+[(6, (1,)*3), (-6, (2,)*3)]):
            assert all(x % p == 0 for x in linear(
                (c, word_value(A, w, d, p)) for c, w in equation))
        assert standard(A, d, p) == tuple(x % p for x in S)
        assert word_rank(A, 3, d, p) == (4 if d == 2 else 3)
    print("Symmetric cubic example: both relations, S_3 and dim W_3 checked")


def check_frames():
    for n in range(3, 11):
        windows = [tuple((j-h) % n for h in range(n)) for j in range(n)]
        derivs = [tuple(i if c == j else c for c in w)
                  for w in windows for j in range(n) for i in range(n) if i != j]
        assert len(set(derivs)) == n*n*(n-1)
        assert not set(windows).intersection(derivs)
    print("Ordered frames: all single-replacement words distinct for n=3,...,10")


def check_alternating():
    p = 1009
    count = 0
    for n in range(3, 10):
        m = n//2
        for d in range(m+1, 2*m+2):
            powers = range(1-n%2, m+1)
            A = [diag([pow(i+1, h, p) for i in range(d)]) for h in powers]
            A.extend(shift([pow(i+1, h, p) for i in range(d)]) for h in range(m))
            S = standard(A, d, p)

            def vandermonde(i, length):
                v = [(i+h) % d + 1 for h in range(length)]
                return prod(x-y for j, x in enumerate(v) for y in v[:j])

            weights = [vandermonde(i, m)*vandermonde(i, m+1) % p for i in range(d)]
            assert all(weights)
            expected = shift(weights, m)
            assert S in (expected, tuple(-x % p for x in expected))
            count += 1
    print(f"Alternating polynomial: {count} invertible evaluations matched (9)")


def relations(n, d, a, c, lam):
    # 0=Z, 1=X, 2=Y, 3=T. f(t)=t^2+a*t+c. Pad on the right.
    rel = [[(1, (1, 2)), (-1, (2, 1, 1)), (-a, (2, 1)), (-c, (2,))]]
    B = [(1, (0, 1)), (-1, (1, 0)), (1, (0, 2, 1)), (-1, (2, 0, 1))]
    if n == 3:
        tail = [(1, (2,)*d), (-1, ())]
    else:
        rel.append([(1, (2, 3)), (-1, ())])
        rel.extend([[(1, (i,))] for i in range(4, n)])
        B = [(coeff, w+(3,)) for coeff, w in B]
        tail = [(1, (2,)*(d-1)), (-1, (3,))]
    rel.append(tail+[(lam*coeff, w) for coeff, w in B])
    assert len(rel) == n-1 and all(len(w) <= n for eq in rel for _, w in eq)
    return [[(t, w+(0,)*(n-len(w))) for t, w in eq] for eq in rel]


def jacobian(A, rel, d, p):
    n = len(A)
    block = d*d
    J = [[0]*(n*block) for _ in range(len(rel)*block)]
    for r, eq in enumerate(rel):
        assert all(x % p == 0 for x in linear(
            (t, word_value(A, w, d, p)) for t, w in eq))
        for t, w in eq:
            for h, var in enumerate(w):
                left = word_value(A, w[:h], d, p)
                right = word_value(A, w[h+1:], d, p)
                # Differentiate this occurrence by inserting E_ij.
                for ij, x in enumerate(left):
                    if not x:
                        continue
                    u, i = divmod(ij, d)
                    for kl, y in enumerate(right):
                        if y:
                            j, v = divmod(kl, d)
                            J[r*block+u*d+v][var*block+i*d+j] += t*x*y
    return J


def check_witness(n, d, p, a, c):
    x = [0]
    for _ in range(d):
        x.append((x[-1]**2+a*x[-1]+c) % p)
    last = x.pop()
    assert last == 0 and len(set(x)) == d
    assert prod(2*t+a for t in x) % p != 1
    A = [diag([1]*d), diag(x), shift([1]*d)]
    if n > 3:
        A.append(shift([1]*d, -1))
        A.extend([(0,)*(d*d)]*(n-4))
    assert word_rank(A, n, d, p) == d*d
    J0, J1 = [jacobian(A, relations(n, d, a, c, lam), d, p) for lam in (0, 1)]
    # Leading coefficient test: in the Z block retain only the lambda term.
    Jlead = [[(y-x if i < d*d else x) for i, (x, y) in enumerate(zip(u, v))]
             for u, v in zip(J0, J1)]
    target = (n-1)*d*d
    assert rank(Jlead, p) == target, (n, d, p)
    good = next((lam for lam in range(p)
                 if rank(([x+lam*(y-x) for x, y in zip(u, v)]
                          for u, v in zip(J0, J1)), p) == target), None)
    if good is None:
        assert (p, n, d) == (2, 3, 2)
        assert rank(J0, p) == 6 and rank(J1, p) == 7
        # Multiplication by t in F_2[t]/(t^2+t+1), in the basis 1,t.
        # Replace each entry a+b*t by the 2 by 2 block ((a,b),(b,a+b)).
        expanded = []
        for u, v in zip(J0, J1):
            expanded.append([z for x, y in zip(u, v) for z in (x, y-x)])
            expanded.append([z for x, y in zip(u, v) for z in (y-x, y)])
        assert rank(expanded, 2) == 2*target
        good = "t in F_4 (ranks at 0,1 in F_2 are 6,7)"
    print(f"n={n}, d={d}, F_{p}: dim W_n={d*d}, leading rank={target}, "
          f"full rank for lambda={good}")


def check_L():
    for p in (2, 3, 5, 7):
        # Here d=p. Identity has trace zero, yet complements the image of L.
        d = p
        X, Y = diag(range(d)), shift([1]*d)
        cols = []
        for i in range(d):
            for j in range(d):
                C = unit(d, i, j)
                col = linear([(1, mul(C, X, d, p)), (-1, mul(X, C, d, p)),
                              (1, mul(mul(C, Y, d, p), X, d, p)),
                              (-1, mul(mul(Y, C, d, p), X, d, p))])
                assert col[0] % p == 0
                cols.append(col)
        assert rank(cols, p) == d*d-1
        assert rank(cols+[diag([1]*d)], p) == d*d
    print("Image of L and its complement: verified for d=char(k)=2,3,5,7")


def trace_period(A, d, p):
    """Theorem C for a generating tuple over a prime field."""
    level = [diag([1]*d)]
    total = level
    E, dims = [], []
    for j in range(2*d*d):
        if any(sum(row[::d+1]) % p for row in level):
            E.append(j)
        dims.append(len(level))
        total = basis(total+level, p)
        level = basis((mul(x, w, d, p) for x in A for w in level), p)
    if len(total) != d*d:
        return None
    period = gcd(*E)
    assert period == gcd(*(a+b for a in E for b in E))
    assert 1 <= period <= d
    return period, dims


def check_periods():
    A = [linear([(1, unit(4, 2, 0)), (1, unit(4, 1, 3))]),
         linear([(1, unit(4, 2, 1)), (-1, unit(4, 0, 3))]), unit(4, 3, 2)]
    for p in (3, 5, 101):
        assert standard(A, 4, p) == diag([p-1, p-1, p-2, p-2])
        r, dims = trace_period(A, 4, p)
        assert r == 3 and dims[2:] == [6 if j % 3 == 0 else 5 for j in range(2, 32)]

    # Over F_2 enumerate every subspace of M_2 once by its reduced row basis.
    # Each generates either a proper unital algebra or the full M_2.
    matrices = list(product(range(2), repeat=4))[1:]
    seen, counts = set(), {1: 0, 2: 0}
    for k in range(5):
        for rows in combinations(matrices, k):
            a = [list(v) for v in sorted(basis(rows, 2), reverse=True)]
            if len(a) != k:
                continue
            for j in range(k-1, -1, -1):
                col = a[j].index(1)
                for i in range(j):
                    if a[i][col]:
                        a[i] = [x ^ y for x, y in zip(a[i], a[j])]
            key = tuple(map(tuple, a))
            if key in seen:
                continue
            seen.add(key)
            result = trace_period(key, 2, 2)
            if result is None:
                continue
            r, dims = result
            counts[r] += 1
            assert dims[-2:] == [4//r, 4//r]
    assert len(seen) == 67
    print(f"Trace periods: four-dimensional example over 3 fields; "
          f"all 67 subspaces of M_2(F_2), generating counts by period {counts}")


if __name__ == "__main__":
    check_cubics()
    check_frames()
    check_alternating()
    check_L()
    check_periods()
    examples = {2: (2, 0, 1), 3: (5, 0, 1), 4: (13, 0, 1),
                5: (13, 0, 3), 6: (13, 0, 4), 7: (19, 0, 10)}
    for n in range(3, 7):
        for d in range(n//2+1, 2*(n//2)+2):
            check_witness(n, d, *examples[d])
