#!/usr/bin/env python3
"""Exact offline checks for the multi-receiver Heegard-Berger separation proof. No data files or third-party modules."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
if not __debug__:
    raise SystemExit("Run without -O")
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, isqrt, prod

# Rounded outward on a dyadic grid. No floating-point operations.
UNIT = 1 << 60


def floor_grid(q):
    return F((q * UNIT).__floor__(), UNIT)


def ceil_grid(q):
    return F((q * UNIT).__ceil__(), UNIT)


def small_ln(q):
    q = F(q)
    assert 1 <= q <= 2
    z = (q - 1) / (q + 1)
    lo = 2 * sum(z**(2*i+1) / (2*i+1) for i in range(21))
    hi = lo + 2 * z**43 / (43 * (1 - z*z))
    return floor_grid(lo), ceil_grid(hi)


L2, U2 = small_ln(F(2))


def ln(q):
    q = F(q)
    assert q >= 1
    shift = q.numerator.bit_length() - q.denominator.bit_length()
    if q < 2**shift:
        shift -= 1
    lo, hi = small_ln(q / 2**shift)
    return lo + shift*L2, hi + shift*U2


def concentration(p):
    assert 0 < p < F(1, 2)
    lo, hi = ln((1-p)/p)
    return floor_grid(lo/(1-2*p)), ceil_grid(hi/(1-2*p))


def exponent(n, m, slack=F(0)):
    p = F(m, n**4)
    c, d = concentration(p)
    a = F(isqrt(p.numerator * UNIT**2 // p.denominator), UNIT)
    b = a + F(1, UNIT)
    assert 0 <= slack < 1 and a*(1-slack) > p
    assert a*a <= p < b*b
    return (floor_grid(n*n * c * (a*(1-slack)-p)**2),
            ceil_grid(n*n * d * (b*(1-slack)-p)**2))


def passes(n, t, order):
    """B_order(t) < 1, including both orientations and the mass factor."""
    num, den = t.numerator, t.denominator
    assert num > 0 and order > 0
    rising = prod(range(n, n+2*order, 2))
    odds = prod(range(1, 2*order, 2))
    return (8 * n**(2*n) * factorial(order) * rising**2 * den**order
            < odds**2 * num**order)


def rule_out(n, t):
    """Check every local minimum, since B_0 > 1 and the tail increases."""
    a, b = t.numerator, t.denominator
    last_decrease = False
    for j in range(1, a//b + 2):
        decrease = j*(n+2*j-2)**2 * b < (2*j-1)**2 * a
        if last_decrease and not decrease:
            assert not passes(n, t, j-1), (n, j-1)
        last_decrease = decrease
    assert not last_decrease


def shape():
    # Derivative sign of G on (0,.414].
    for start, end, scale, bound in [(0,16,40,F(33,20)),(400,414,1000,F(157,100))]:
        x = F(end,scale)
        assert ln((1-x*x)/(x*x))[0] > bound
        for i in range(start,end):
            a,b = F(i,scale),F(i+1,scale)
            assert (1-2*b+2*b**3)*bound > (1-2*a*a)/(1+a)
    cap = F(71,500)
    # On [.4,.5] one factor rises and the other falls.
    for i in range(800,1000):
        a,b = F(i,2000),F(i+1,2000)
        assert (b*(1-b))**2 * concentration(a*a)[1] < cap
    assert concentration(F(1,4))[1]/16 < cap
    return cap


def check_sizes():
    # Minimum for the stated moment certificate, not among all sources.
    cap = shape()
    for n in range(1,95):
        rule_out(n,cap*n*n)
    for n,m,ell in [(95,13919681,1177),(100,12323130,1250)]:
        assert passes(n,exponent(n,m,F(1,2**34))[0],ell)
    assert F(13919680,95**4) < F(414,1000)**2
    rule_out(95,exponent(95,13919680)[1])
    m = 12323129
    assert F(m,95**4) < F(2,5)**2
    for n in range(95,200):
        rule_out(n,exponent(n,m)[1])
    # Continuous tail for N >= 200.
    p = F(m,200**4)
    assert ln(1/p)[0] > 2
    assert F(m,200**2) * ln(1/p)[1]/(1-2*p) < 400 * ln(200)[0]
    print("PASS  moment-test minima (|X|, side budget) = (27839362,190), (24646260,200)")


def check_witnesses():
    # N, records, moment order, norm slack, log gain, length, K, D, rate pad, gap.
    checks = [
        (256,2**30,3744,F(1,6),F(6,23),2**64,32,F(1,4096),F(1,1024),F(23,100)),
        (96,2**24,1200,F(1,512),F(1,512),2**66,32,F(1,2**18),F(1,2**14),F(1,1024)),
        (95,13919681,1177,F(1,2**34),F(1,2**34),2**128,64,F(1,2**44),F(1,2**40),F(1,2**35)),
        (100,12323130,1250,F(1,2**34),F(1,2**34),2**128,64,F(1,2**44),F(1,2**40),F(1,2**35)),
    ]
    for n,m,ell,r,g,b,K,D,pad,goal in checks:
        assert passes(n,exponent(n,m,r)[0],ell)
        assert g <= r or (r == F(1,6) and g == F(6,23) and F(6,5)**23 > 2**6)
        h = (m-1).bit_length()
        assert 2**(h-1) < m <= 2**h
        assert F((b*h+1).bit_length()+1,b) < pad
        assert F(m-1,b) < (D/4)**2 and F(1,b) < (D/4)**2
        assert F(b,2**192) < D/2
        loss = 2*K*D + F(4*(2*n-1),2**K)
        assert g-loss-pad > goal
        # c/a <= 1. Test the uniform margin before sampling individual k.
        assert g-pad-3*K*D-F(4*(2*n-1)+2,2**K) > goal
        print("PASS  N=%d m=%d pair gap > %s at D=%s" % (n,m,goal,D))
        for k in (2,3,4,5,6,7,8,9,10,15,16,31,32,64):
            a,c = divmod(k,2)
            lower = a*(g-loss) - c*(K*D + F(2,2**K))
            upper = a*pad
            assert lower-upper > a*goal
            if n == 256 and k <= 8:
                assert h == 30
                print("      k=%d  R_code <= %s  R_layer > %s  gap > %s" %
                      (k,15*a+c+upper,15*a+c+lower,a*goal))
    # Same distortion function via extra independent labels, N=256.
    assert F(1,4)-F(1,1024)-96*(F(1,4096)+F(1,2**16))-F(4*511+2,2**32) > F(1,5)
    assert U2 < 1 and ln(9)[1] < 3 and ln(16)[1] < 3
    for t in (1,2,3,4,5,8,10,32,100):
        n = 64*t*16**t
        p = F(1,4**t)
        assert n*p*p/2 == 32*t
        assert 32*t > 2*(3+6+5*t)+3
        assert n**4*p == (2**(7*t)*(64*t)**2)**2
        assert F(1,2**t)/(2*p) == 2**(t-1)
        # With K = log_2 n, the argument of the penalty logarithm is < 2.
        assert 1+F(n-1,n) < 2
        assert (n**4*p)/(n*(2*n*p)) == F(n*n,2)
    for k in (2,3,4,5,8,12,17,64):
        ceil_log = (k-1).bit_length()
        if k == 2**ceil_log:
            low = high = F(ceil_log)
        else:
            lo,hi = ln(k)
            low,high = lo/U2,hi/L2
        assert ceil_log-1 < low <= high <= ceil_log
        for D in (F(0),F(1,2),F(255,256)):
            delta = 1-D
            # Certify the exact ceiling, including k that are not powers of two.
            t = ((high+10)/delta).__ceil__()
            assert (t-1)*delta < low+10 and t*delta-3 >= high+7
            # Independently check the alternative parameter choice in SCOPE.md.
            q = 9//delta+1
            t_alt = q*ceil_log
            assert q*delta > 9 and t_alt*delta-7 > high+1
            assert 16*t_alt+1 <= (32*q+1)*low
    assert 3**2 > 2**3
    print("PASS  equal-loss and scaling constants")


def check_projection():
    """Exact entropy tests. Uniform independent bits, linear observations."""
    from random import Random
    rng = Random(190256)

    def rank(rows):
        basis = {}
        for row in rows:
            while row:
                j = row.bit_length()
                if j not in basis:
                    basis[j] = row
                    break
                row ^= basis[j]
        return len(basis)

    def cond(u,z):
        return rank(u+z)-rank(z)

    def info(x,u,z):
        return cond(u,z)-cond(u,z+x)

    count = 0
    for k in range(2,9):
        groups = [list(range(j,min(j+2,k))) for j in range(0,k,2)]
        xs = [[1 << (3*j+i) for i in range(3)] for j in range(len(groups))]
        x = sum(xs,[])
        ys = [[xs[i//2][i%2]] for i in range(k)]
        for trial in range(32):
            # Overlapping subsets in arbitrary order, with encoder randomness.
            layers = []
            for _ in range(3*k+1):
                mask = rng.randrange(1,1 << k)
                who = [i for i in range(k) if mask >> i & 1]
                word = [rng.randrange(1,1 << (len(x)+3))]
                layers.append((who,word))
            past = []
            seen = [[] for _ in range(k)]
            rate = 0
            for who,word in layers:
                rate += max(cond(word,seen[i]+ys[i]) for i in who)-cond(word,x+past)
                for i in who:
                    seen[i] += word
                past += word
            prior = []
            projected = charged = 0
            old_phi = 0
            for j,group in enumerate(groups):
                bundle = [(s,w) for s,w in layers if min(s)//2 == j]
                u = sum((w for s,w in bundle),[])
                common = sum((w for s,w in bundle if all(i in s for i in group)),[])
                local = max(info(xs[j],prior+common,ys[i]) for i in group)
                for i in group:
                    private = sum((w for s,w in bundle
                                   if i in s and not all(h in s for h in group)),[])
                    local += info(xs[j],private,prior+common+ys[i])
                    assert rank(prior+common+private+seen[i]) == rank(prior+common+private)
                charge = -cond(u,x+prior)
                earlier = {i: [] for i in group}
                for who,word in bundle:
                    charge += max(cond(word,prior+earlier[i]+ys[i]) for i in group if i in who)
                    for i in group:
                        if i in who:
                            earlier[i] += word
                before,after = sum(xs[:j],[]),sum(xs[j+1:],[])
                new_phi = info(after,prior+u,before+xs[j])
                credit = info(before+after,u,xs[j]+prior)
                debit = info(xs[j],prior,[])
                remainder = info(before,u,xs[j]+prior)+info(xs[j],before,prior)
                assert charge >= local+credit-debit
                assert credit-debit == new_phi-old_phi+remainder and remainder >= 0
                assert charge >= local+new_phi-old_phi
                prior += u
                old_phi = new_phi
                projected += local
                charged += charge
            assert old_phi == 0 and rate >= charged >= projected
            count += 1
    assert count == 224
    print("PASS  %d exact rank tests of overlapping subset layers and group projections" % count)


def check_split():
    n,m,b = 256,2**30,2**64
    assert passes(n,exponent(n,m,F(1,40))[0]/2,3800)
    assert F(m-1,b) < F(1,2**16)**2
    assert F((30*b+1).bit_length()+1,b) < F(1,1024)
    gap = F(1,40)-F(1,1024)-F(16*32,2**16)-F(4*255,2**32)
    assert gap > F(1,100)
    for h,radix in enumerate((256,16,7,4,4,3,3,2),1):
        assert (radix-1)**h < n <= radix**h
    # Toy invariant relation with block halves and no public orientation.
    E = ((0,1,2,3),(2,3,0,1),(1,0,3,2),(3,2,1,0))
    def reverse(z):
        return z[2:]+z[:2]
    assert set(map(reverse,E)) == set(E)
    checked = 0
    for a,b,c,d in product(E,repeat=4):
        left,right = (a,b),(c,d)
        want = sum((Counter(left)-Counter(map(reverse,right))).values())
        pi = min(permutations(range(2)),
                 key=lambda perm: sum(left[i]!=reverse(right[j]) for i,j in enumerate(perm)))
        assert sum(left[i]!=reverse(right[j]) for i,j in enumerate(pi)) == want
        for h,bit in product(range(2),repeat=2):
            errors = 0
            for i,j in enumerate(pi):
                for z,w in ((left[i],right[j]),(right[j],left[i])):
                    errors += ((z[h+2]^w[h]) >> bit) & 1
            assert errors <= 2*want
        checked += 1
    assert checked == 256
    print("PASS  tag-free moment, split receiver gap and bit copying")


def check_pad_and_binary():
    for k in range(3,10):
        p = 11
        for secret in range(p):
            rows = [tuple((key+i*secret)%p for i in range(1,k+1)) for key in range(p)]
            for i in range(k):
                assert sorted(row[i] for row in rows) == list(range(p))
            for i,j in combinations(range(k),2):
                assert all((row[j]-row[i])*pow(j-i,-1,p)%p == secret for row in rows)
    for j in range(101):
        a = F(j,100)
        assert a+2*F(1,2)*(1-a) == 1
    print("PASS  small-key shares, recovery, binary common/private costs")


def toy_copy():
    # Exhaust actual edit, pairing and copy on a non-symmetric E.
    records = ((0,0,0,1),(0,1,1,1),(1,1,0,0),(1,0,1,0))
    checked = 0
    for tags in product(range(2),repeat=4):
        pos = [[i for i,t in enumerate(tags) if t == v] for v in range(2)]
        l = min(map(len,pos))
        for zs in product(records,repeat=4):
            a,b = [[zs[i] for i in indices[:l]] for indices in pos]
            ca,cb = Counter(a),Counter(b)
            add = list((ca-cb).elements())
            r = len(add)
            assert 2*r == sum(abs(ca[z]-cb[z]) for z in records)
            for z in (cb-ca).elements():
                b[b.index(z)] = add.pop()
            pi = next(p for p in permutations(range(l)) if [b[j] for j in p]==a)
            for h in range(2):
                sides = [z[h+2*t] for z,t in zip(zs,tags)]
                targets = [z[h+2*(1-t)] for z,t in zip(zs,tags)]
                out = [-1]*4
                for i,j in enumerate(pi):
                    u,v = pos[0][i],pos[1][j]
                    out[u],out[v] = sides[v],sides[u]
                assert sum(x!=y for x,y in zip(out,targets)) <= 2*r+4-2*l
            checked += 1
    assert checked == 4096
    print("PASS  copy and edit on all 4096 toy blocks")


if __name__ == "__main__":
    check_sizes()
    check_witnesses()
    check_projection()
    check_split()
    check_pad_and_binary()
    toy_copy()
    print("All exact checks passed.")

