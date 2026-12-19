"""Finite checks of the projective-period criterion. Only the standard library is needed."""
from itertools import product


def projective_relations(p):
    # One representative for each nonzero scalar multiple of K.
    for k in product(range(p), repeat=4):
        if next((u for u in k if u), 0) == 1:
            yield k


def period(k, p):
    a, b, c, d = k
    s, det = (c-b) % p, (a*d-b*c) % p
    if a == d == 0 and (b+c) % p == 0:
        return None
    if det == 0:
        return 2 if s == 0 else None
    prev, cur = 0, 1
    for m in range(1, p+2):
        if cur == 0:
            return m
        prev, cur = cur, (s*cur-det*prev) % p
    raise AssertionError((k, p))


def check_cycles(p):
    count = 0
    for k in projective_relations(p):
        a, b, c, d = k
        r = period(k, p)
        if r is None or (a*d-b*c) % p == 0:
            continue
        def step(v):
            x, y = v
            return ((c*x+d*y) % p, (-a*x-b*y) % p)
        def wedge(u, v):
            return (u[0]*v[1]-u[1]*v[0]) % p
        v = next(u for u in ((1, 0), (0, 1), (1, 1)) if wedge(step(u), u))
        orbit = [v]
        for _ in range(1, r):
            orbit.append(step(orbit[-1]))
        assert wedge(step(orbit[-1]), v) == 0
        for j, u in enumerate(orbit):
            x, y = u
            h, l = orbit[(j+1) % r]
            assert (h*(a*x+b*y)+l*(c*x+d*y)) % p == 0
            assert wedge((h, l), u)
            assert all(wedge(u, w) for w in orbit[:j])
        count += 1
    print(f"F_{p}: verified {count} minimal cycles")


def exhaustive(p, n):
    # Use a lookup table so even the 3 by 3 test runs on a laptop.
    mats = list(product(range(p), repeat=n*n))
    def multiply(x, y):
        return tuple(sum(x[i*n+h]*y[h*n+j] for h in range(n)) % p
                     for i in range(n) for j in range(n))
    def invertible(x):
        if n == 2:
            a, b, c, d = x
            return (a*d-b*c) % p != 0
        a, b, c, d, e, f, g, h, i = x
        return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) % p != 0
    mul = [[multiply(x, y) for y in mats] for x in mats]
    tr = [sum(x[::n+1]) % p for x in mats]
    rels = list(projective_relations(p))
    seen = set()
    for i in range(len(mats)):
        for j in range(len(mats)):
            ab, ba = mul[i][j], mul[j][i]
            if not invertible(tuple(t-u for t, u in zip(ab, ba))):
                continue
            coeffs = tuple(zip(mul[i][i], ab, ba, mul[j][j]))
            for k in rels:
                a, b, c, d = k
                if any((a*x+b*y+c*z+d*w) % p for x, y, z, w in coeffs):
                    continue
                seen.add(k)
                if (a*d-b*c) % p:
                    assert not (tr[i] or tr[j]), (p, n, k, i, j)
    predicted = {k for k in rels if (r := period(k, p)) and n % r == 0}
    assert predicted == seen, (p, n, predicted ^ seen)
    print(f"F_{p}, n={n}: {len(mats)**2} pairs; {len(seen)}/{len(rels)} relations realized; all matched")


if __name__ == "__main__":
    for p in (2, 3, 5, 7, 11, 13):
        check_cycles(p)
    for p, n in ((2, 2), (3, 2), (2, 3)):
        exhaustive(p, n)
