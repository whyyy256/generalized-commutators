"""Exact finite-field checks for Lie_application05.md.

Run python3 -B check_commutator.py in this directory.
inspect_tuple(A, d, p) takes row-major matrices over the prime field.
The only local dependency is check_higher.py.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial

from check_higher import diag, mul, rank, shift, standard, unit


def matrix_rank(a, d, p):
    return rank([a[i:i+d] for i in range(0, d*d, d)], p)


def trace(a, d, p):
    return sum(a[::d+1]) % p


def coords(columns, vector, p):
    """Solve columns*x=vector, returning None for an inconsistent system."""
    rows = [list(row) for row in zip(*columns, vector)]
    pivots = []
    for j in range(len(columns)):
        i = len(pivots)
        pivot = next((k for k in range(i, len(rows)) if rows[k][j] % p), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = pow(rows[i][j], -1, p)
        rows[i] = [a*scale % p for a in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j] % p:
                rows[k] = [(a-row[j]*b) % p for a, b in zip(row, rows[i])]
        pivots.append(j)
    if any(row[-1] % p for row in rows[len(pivots):]):
        return None
    answer = [0]*len(columns)
    for i, j in enumerate(pivots):
        answer[j] = rows[i][-1]
    return tuple(answer)


def inspect_tuple(A, d, p):
    """Compute C, its rank, bracket span, and the possible C-action on span(A)."""
    l = len(A)
    C = standard(A, d, p)
    comms = [standard([a, b], d, p) for i, a in enumerate(A) for b in A[:i]]
    rc = matrix_rank(C, d, p)
    left = [mul(C, a, d, p) for a in A]
    right = [mul(a, C, d, p) for a in A]
    result = dict(C=C, rank_C=rc, trace_C=trace(C, d, p), dim_W=rank(A, p),
                  traces=tuple(trace(a, d, p) for a in A),
                  dim_brackets=rank(comms, p), dim_CW_plus_WC=rank(left+right, p))
    if rc == d:
        assert result['dim_W'] == l
        H_cols = [coords(right, v, p) for v in left]
        result['H'] = None if None in H_cols else tuple(zip(*H_cols))
        result['rank_lower_bound'] = (d+(1 << (l-1))-1) >> (l-1)
        if result['H'] is not None:
            q = result['H'][0][0]
            if result['H'] == tuple(tuple(q*int(i == j) for j in range(l))
                                     for i in range(l)):
                result['q'] = q
                assert (q-(-1)**(l-1))*d % p == 0
                power = diag([1]*d)
                for j in range(1, 2*d+1):
                    power = mul(power, C, d, p)
                    assert (1-(-1)**(l-1)*pow(q, j-1, p))*trace(power, d, p) % p == 0
    return result


def reduce_words(f, basis, p):
    """Sparse linear elimination in one homogeneous component."""
    v = {w: x % p for w, x in f.items() if x % p}
    out = {}
    while v:
        key = min(v)
        coeff = v.pop(key)
        if key not in basis:
            out[key] = coeff
            continue
        for w, val in basis[key].items():
            if w == key:
                continue
            x = (v.get(w, 0)-coeff*val) % p
            if x:
                v[w] = x
            else:
                v.pop(w, None)
    return out


def relation_action(l, m, relations, p, t=1):
    """Test c*w = (linear combination of length-t words)*c modulo the ideal.

    Words are tuples of labels 0,...,l-1 in ordinary multiplication order.
    The list of homogeneous relations contains dictionaries {word: coefficient}.
    Returns the dimensions and, where determined uniquely, action columns.
    The free algebra grows exponentially. Intended for small l and l+t.
    """
    if any(len(w) != m for f in relations for w in f):
        raise ValueError("All relation words must have length m.")
    letters = range(l)
    basis = {}
    for a in range(l+t-m+1):
        for u in product(letters, repeat=a):
            for v in product(letters, repeat=l+t-m-a):
                for f in relations:
                    row = reduce_words({u+w+v: c for w, c in f.items()}, basis, p)
                    if row:
                        key = min(row)
                        scale = pow(row[key], -1, p)
                        basis[key] = {w: x*scale % p for w, x in row.items()}
    c = {w: (-1)**sum(x > y for i, y in enumerate(w) for x in w[:i])
         for w in permutations(letters)}
    words = list(product(letters, repeat=t))
    left = [reduce_words({u+w: a for u, a in c.items()}, basis, p) for w in words]
    right = [reduce_words({w+u: a for u, a in c.items()}, basis, p) for w in words]
    support = sorted({u for row in left+right for u in row})
    if not support:
        return dict(graph_dim=2*len(words), left_rank=0, right_rank=0, H=None)
    L, R = [[tuple(row.get(u, 0) for u in support) for row in group]
            for group in (left, right)]
    lrank, rrank = rank(L, p), rank(R, p)
    joint = rank(L+R, p)
    H = None
    if joint == rrank == len(words):
        H = tuple(zip(*(coords(R, col, p) for col in L)))
    return dict(graph_dim=2*len(words)-joint, left_rank=lrank, right_rank=rrank, H=H)


def check_relations():
    p = 101
    quantum = [{(0, 1): 1, (1, 0): -3}]
    assert relation_action(2, 2, quantum, p)['H'] == ((34, 0), (0, 3))
    comm = [{(0, 1): 1, (1, 0): -1}]
    assert relation_action(2, 2, comm, p)['graph_dim'] == 4
    assert relation_action(3, 2, [], p)['graph_dim'] == 0
    assert relation_action(3, 2, [], p, t=2)['graph_dim'] == 0
    separated = [{(i, j): 1, (j, i): -1} for i in (0, 1) for j in (2, 3)]
    ans = relation_action(4, 2, separated, p)
    assert ans['left_rank'] == ans['right_rank'] == 4
    print("Coefficient tests: quantum plane, commuting pair, free words and two commuting pairs")


def det3(a, b, c):
    x, y, z = a
    u, v, w = b
    h, i, j = c
    return x*(v*j-w*i)-y*(u*j-w*h)+z*(u*i-v*h)


def check_triples(p):
    mats = list(product(range(p), repeat=4))
    # Use direct matrix products A[B,D]+B[D,A]+D[A,B] independently of (35).
    times = {a: {b: mul(a, b, 2, p) for b in mats} for a in mats}
    bracket = {a: {b: tuple((x-y) % p for x, y in zip(times[a][b], times[b][a]))
                   for b in mats} for a in mats}
    counts = Counter()
    normals = defaultdict(set)
    for A, B, D in product(mats, repeat=3):
        a, b, c, d = zip(A, B, D)
        # Cofactors in column four, with the transpose for the trace pairing.
        N = tuple(x % p for x in (-det3(b, c, d), -det3(a, b, d),
                                   det3(a, c, d), det3(a, b, c)))
        t = (N[0]+N[3]) % p
        C = tuple((x+y+z) % p for x, y, z in
                  zip(times[A][bracket[B][D]], times[B][bracket[D][A]],
                      times[D][bracket[A][B]]))
        assert C == ((2*t-N[0]) % p, -N[1] % p, -N[2] % p, (2*t-N[3]) % p)
        det = (C[0]*C[3]-C[1]*C[2]) % p
        assert det == (N[0]*N[3]-N[1]*N[2]+2*t*t) % p
        normals[C].add(N)
        counts['all'] += 1
        counts['invertible'] += bool(det)
        counts['independent_C_zero'] += any(N) and not any(C)
    assert all(len(fiber) == (p if p == 3 else 1) for fiber in normals.values())
    assert len(normals) == (p**3 if p == 3 else p**4)
    print(f"F_{p}, 2x2 triples: {dict(counts)}, {len(normals)} distinct C_3 values")


def check_extreme_rank():
    # Direct permutation expansion with signed partial maps, for 2^n dimensions.
    for n in range(1, 7):
        d = 1 << n
        for start in range(d):
            total = Counter()
            for order in permutations(range(n+1)):
                val = start
                # The permutation lists operators from right to left.
                sign = (-1)**sum(a < b for h, b in enumerate(order) for a in order[:h])
                for step in order:
                    if step == 0:
                        if val != d-1:
                            break
                        val = 0
                    else:
                        bit = 1 << (step-1)
                        if val & bit:
                            break
                        sign *= (-1)**((val & (bit-1)).bit_count())
                        val |= bit
                else:
                    total[val] += sign
            assert set(total) == {start}
            j = start.bit_count()
            assert abs(total[start]) == factorial(j)*factorial(n-j)
    print("Sharp rank example: exact diagonal weights verified for l=2,...,7")


def check_weyl():
    p, d = 3, 9
    monomials = list(product(range(p), repeat=2))
    A = []
    for index in (0, 1):
        for step in (-1, 1):
            M = [0]*(d*d)
            for j, v in enumerate(monomials):
                w = list(v)
                w[index] += step
                if 0 <= w[index] < p:
                    M[monomials.index(tuple(w))*d+j] = v[index] if step == -1 else 1
            A.append(tuple(M))
    info = inspect_tuple(A, d, p)
    assert info['C'] == diag([2]*d)
    assert info['dim_brackets'] == 1 and info['q'] == 1
    print("F_3 Weyl example: d=9, dim[W,W]=1, C_4=2I, q=1")


def check_examples():
    p = 101
    Y = shift([1]*3)
    info = inspect_tuple([unit(3, 0, 0), unit(3, 1, 1), Y, shift([0, 1, 2])], 3, p)
    assert info['H'] is None and info['C'] == (0, p-1, 0, 0, 0, 2, p-1, 0, 0)
    C = info['C']
    assert mul(mul(C, C, 3, p), C, 3, p) == diag([2]*3)
    D = inspect_tuple([diag([1]*3), unit(3, 2, 2), Y], 3, p)
    C = D['C']
    assert D['rank_C'] == 2 and not any(mul(mul(C, C, 3, p), C, 3, p))
    for l in range(2, 7):
        A = [unit(l, (i+1) % l, i) for i in range(l)]
        assert inspect_tuple(A, l, p)['q'] == (-1)**(l-1) % p
    for z in (0, 1, 3):
        info = inspect_tuple([diag([z+1, z-1]), unit(2, 0, 1), unit(2, 1, 0)], 2, p)
        assert info['C'] == diag([3+z, 3-z])
        if z != 3:
            assert info['H'] is not None
    print("Normalizer, non-normalizer, nilpotent, and scalar-shift examples checked")


if __name__ == "__main__":
    check_relations()
    check_examples()
    check_extreme_rank()
    check_weyl()
    for prime in (2, 3):
        check_triples(prime)
