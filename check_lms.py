"""Finite checks for Lie_application04.md, using only Python 3's standard library.

Word tuples in this file are in chronological order: the first symbol
acts first.  Sparse Jacobian rows are obtained by inserting one arbitrary
matrix unit at each possible occurrence of a letter.
"""
from functools import lru_cache
from itertools import product
from random import Random

import check_higher as base


def add(row, key, amount, p):
    v = (row.get(key, 0) + amount) % p
    if v:
        row[key] = v
    else:
        row.pop(key, None)


class Pivots:
    def __init__(self, prime):
        self.p = prime
        self.rows = {}

    def insert(self, row):
        w = {i: c % self.p for i, c in row.items() if c % self.p}
        while w:
            pivot = min(w)
            if pivot not in self.rows:
                scale = pow(w[pivot], -1, self.p)
                self.rows[pivot] = {i: c*scale % self.p for i, c in w.items()}
                return True
            factor = -w[pivot]
            for j, t in self.rows[pivot].items():
                add(w, j, factor*t, self.p)
        return False

    def __len__(self):
        return len(self.rows)


def sign(word):
    return (-1)**sum(x > y for j, y in enumerate(word) for x in word[:j])


class BlockExample:
    def __init__(self, l, k, prime=101):
        self.l, self.k, self.p = l, k, prime
        self.blocks = [list(range(k+1)) if j < k else [0] for j in range(l)]
        self.vertices = [(j, i) for j, block in enumerate(self.blocks) for i in block]
        self.arrows = {}
        for color in range(l):
            self.arrows[color] = {}
        for i in range(k+1):
            self.arrows[i][l-1, 0] = (0, i)
            for j in range(k):
                self.arrows[(i+j+1) % (k+1)][j, i] = (j+1, i if j+1 < k else 0)
        for j in range(k, l-1):
            self.arrows[j+1][j, 0] = (j+1, 0)

    def slots(self, length):
        return [(v, ((v[0]+length) % self.l, b)) for v in self.vertices
                for b in self.blocks[(v[0]+length) % self.l]]

    @lru_cache(None)
    def value(self, word):
        if not word:
            return {u: u for u in self.vertices}
        a = self.arrows[word[-1]]
        return {u: a[v] for u, v in self.value(word[:-1]).items() if v in a}

    def live(self, length):
        # Enumerate all nonzero paths, pruning a prefix only when already zero.
        active = [()]
        for _ in range(length):
            active = [w+(c,) for w in active for c in range(self.l)
                      if self.value(w+(c,))]
        return active

    def representatives(self, length):
        reps = {}
        for w in self.live(length):
            val = self.value(w)
            if len(val) == 1:
                reps[next(iter(val.items()))] = w
        assert set(reps) == set(self.slots(length))
        return reps

    def check_standard(self):
        values = {}
        for w in self.live(self.l):
            if len(set(w)) != self.l:
                continue
            for edge in self.value(w).items():
                # Weight the branch i=0 by 2 if the unweighted signs cancel.
                # This changes no supports or spanning ranks of the units.
                step = (self.l-1-edge[0][0]) % self.l
                weight = 2 if self.k % 2 and w[step] == 0 else 1
                add(values, edge, weight*sign(w[::-1]), self.p)
        assert set(values) == {(u, u) for u in self.vertices}
        return [values[u, u] for u in self.vertices]

    def jet(self, polynomial):
        # Use only the letters of the supplied polynomials, including the
        # outside factors.  No slice of the differential is assumed to vanish.
        value, derivatives = {}, {}
        for w, coeff in polynomial:
            for edge in self.value(w).items():
                add(value, edge, coeff, self.p)
            for j, c in enumerate(w):
                left, right = self.value(w[:j]), self.value(w[j+1:])
                for u, before in left.items():
                    block = (before[0]+1) % self.l
                    for a in self.blocks[block]:
                        after = (block, a)
                        if after in right:
                            target = (u, right[after])
                            variable = (c, before, after)
                            add(derivatives.setdefault(target, {}), variable, coeff, self.p)
        assert not value
        return {edge: row for edge, row in derivatives.items() if row}

    def independent_conditions(self):
        l = self.l
        U, V = self.representatives(l), self.representatives(l+1)
        matrices = {l+1: V, 2*l: self.representatives(2*l),
                    2*l+1: self.representatives(2*l+1)}
        # Include all basis products used in the derivation argument.
        words = [u+v for X, Y in ((U, U), (U, V), (V, U))
                 for u, v in product(X.values(), Y.values())]
        words += [u+(c,) for u in U.values() for c in range(l)]
        rank = Pivots(self.p)
        independent = []
        for word in words:
            ref = matrices[len(word)]
            f = [(word, 1)]+[(ref[e], -1) for e in self.value(word).items()]
            for edge, row in self.jet(f).items():
                if rank.insert(row):
                    independent.append((f, edge, row))
        return independent

    def verify_long_system(self, m, s):
        l = self.l
        slots = self.slots(m)
        capacity = l*len(self.slots(1))-len(self.slots(0))
        conditions = self.independent_conditions()
        assert len(conditions) == capacity
        assert s*len(slots) <= capacity
        reps = {}
        rank = Pivots(self.p)
        for index in range(s):
            terms, intended = [], {}
            for j, (src, dst) in enumerate(slots):
                f, (u, v), row = conditions[index*len(slots)+j]
                pre = l+(u[0]-src[0]) % l
                post = m-len(f[0][0])-pre
                for length in (pre, post):
                    if length not in reps:
                        reps[length] = self.representatives(length)
                R, L = reps[pre][src, u], reps[post][v, dst]
                terms.extend((R+w+L, a) for w, a in f)
                intended[src, dst] = row
            assert all(len(w) == m for w, _ in terms)
            computed = self.jet(terms)
            assert computed == intended
            for row in computed.values():
                rank.insert(row)
        assert len(rank) == s*len(slots)
        print(f"l={l}, m={m}, s={s}, d={len(self.vertices)}, F_{self.p}: "
              f"capacity {capacity}, direct Jacobian rank {len(rank)}/{s*len(slots)}")


def check_blocks():
    for l, k in ((6, 2), (8, 3), (10, 5)):
        example = BlockExample(l, k)
        C = example.check_standard()
        example.representatives(l)
        h = [len(example.slots(i)) for i in range(l)]
        print(f"l={l}, k={k}, h={h}, det(S_l) nonzero, diagonal entries {sorted(set(C))}")
        if l == 6:
            example.verify_long_system(32, 6)


def inverse(P, p):
    d = len(P)
    rows = [list(row)+[int(i == j) for j in range(d)] for i, row in enumerate(P)]
    for i in range(d):
        pivot = next((j for j in range(i, d) if rows[j][i] % p), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = pow(rows[i][i], -1, p)
        rows[i] = [x*scale % p for x in rows[i]]
        for j in range(d):
            if i != j:
                rows[j] = [(x-rows[j][i]*y) % p for x, y in zip(rows[j], rows[i])]
    return [v[d:] for v in rows]


def check_quadratics():
    # Differentiate the two original equations at the d=2 witness.
    A = [base.unit(2, 0, 0), base.unit(2, 0, 1), base.unit(2, 1, 0)]
    # base.jacobian uses ordinary matrix multiplication order.
    F = [[(1, (1, 0)), (1, (2, 2))], [(1, (0, 0)), (-1, (1, 2)), (1, (1, 1))]]
    for p in (2, 3, 5, 101):
        assert base.rank(base.jacobian(A, F, 2, p), p) == 8
    print("Quadratic d=2: rank 8 in characteristics 2, 3, 5, 101")
    rng = Random(2647)
    p = 1009
    for d in range(3, 8):
        for trial in range(20):
            P = [[1 if i == j else rng.randrange(1, p) for j in range(d)]
                 for i in range(d)]
            Q = inverse(P, p)
            if Q is None or not all(all(row) for row in Q):
                continue
            A = [tuple(v if i == r else 0 for r in range(d) for v in P[i])
                 for i in range(d)]+[base.diag([1]*d)]
            # These are exactly (10), t=1, with Z in the last slot.
            G = [(Q[i][j]*pow(P[i][j], -1, p) % p, (i, j))
                 for i in range(d) for j in range(d)]+[(-1, (d, d))]
            F = [[(1, (i, i)), (-1, (i, d))]+G for i in range(d)]
            J = base.jacobian(A, F, d, p)
            if base.rank(J, p) == d**3:
                break
        else:
            raise AssertionError(("quadratic example", d))
        assert base.word_rank(A, 2, d, p) == d*d
        print(f"Quadratic d={d}: dim W_2={d*d}, rank={d**3} over F_{p}")


def check_leading_maps():
    # In (9), column/row scalings are removed by fixing u_ii=0 and
    # u_i,i+1=0 for i=0,...,d-2. Reduce the output in the same quotient.
    for d in range(3, 16):
        perm = list(range(d))
        perm[-2], perm[-1] = perm[-1], perm[-2]
        cols = [(i, j) for i in range(d) for j in range(d) if i != j and i+1 != j]
        assert len(cols) == (d-1)**2
        for p in (2, 3, 5, 7):
            rank = Pivots(p)
            for u in cols:
                def output(i, j):
                    steps = (perm[j]-perm[i]) % d
                    a, b = u
                    on_path = b == (a+1) % d and (a-perm[i]) % d < steps
                    return int(on_path)-int(u == (i, j))
                potential = [0]
                for i in range(d-1):
                    potential.append(potential[-1]-output(i, i+1))
                rank.insert({(i, j): output(i, j)-potential[i]+potential[j]
                             for i, j in cols})
            assert len(rank) == len(cols)
    print("Leading map (9): full quotient rank for d=3,...,15 over F_2,F_3,F_5,F_7")


def check_recurrence():
    p = 101
    count = 0
    for r in range(3, 11):
        found = False
        for eps in range(1, p):
            for q in (2, 3, 7, 11):
                if any(pow(q, h, p) == 1 for h in range(1, r+1)):
                    continue
                for initial in range(1, p):
                    # (6) is single-valued in the backwards direction.
                    back = [initial]
                    for _ in range(r):
                        x = back[-1]
                        den = (1-(1-q)*x) % p
                        if not den:
                            break
                        back.append((eps*x*x+q*x)*pow(den, -1, p) % p)
                    if len(back) != r+1 or back[-1] != initial or len(set(back)) != r:
                        continue
                    t = list(reversed(back[1:]))
                    J = Pivots(p)
                    for j, x in enumerate(t):
                        y = t[(j+1) % r]
                        assert (eps*y*y+(q+(1-q)*x)*y-x) % p == 0
                        J.insert({j: (1-q)*y-1, (j+1) % r: 2*eps*y+q+(1-q)*x})
                    if len(J) != r:
                        continue
                    if all(base.rank([[1]+[t[(i+j+h) % r] for h in range(l-1)]
                                      for j in range(l)], p) == l
                           for l in range(3, r+1) for i in range(r)):
                        found = True
                        break
                if found:
                    break
            if found:
                break
        assert found, r
        count += r-2
    print(f"Recurrence (6): periodic solutions, cyclic Jacobians and all windows "
          f"checked for {count} pairs (l,r) over F_{p}")


def ordered_parts(total):
    if total == 0:
        yield ()
    for i in range(1, total+1):
        for tail in ordered_parts(total-i):
            yield (i,)+tail


def check_six_generators():
    # An upper bound using just a_{i+6}=a_i. No generic realizability
    # assumption on a candidate profile enters this enumeration.
    counts = []
    for d in range(4, 11):
        upper = [-1]*6
        count = 0
        for a in ordered_parts(d):
            r = len(a)
            if any(x != a[(i+6) % r] for i, x in enumerate(a)):
                continue
            count += 1
            h = [sum(x*a[(i+t) % r] for i, x in enumerate(a)) for t in range(6)]
            for j in range(6):
                upper[j] = max(upper[j], (6*h[1]-h[0])//h[j])
        assert upper == ([5]*6 if d < 10 else [5, 5, 6, 6, 6, 5])
        counts.append(count)
    assert counts == [8, 12, 19, 29, 54, 94, 178]
    print(f"l=6, d=4,...,10: {sum(counts)} profiles. Upper bounds "
          f"at d=10 by m mod 6: {upper}")


if __name__ == "__main__":
    check_recurrence()
    check_leading_maps()
    check_quadratics()
    check_blocks()
    check_six_generators()
