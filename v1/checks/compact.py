"""Replay the one-column two-visit construction. Use Python 3.10+ without -O."""
from collections import Counter
from dataclasses import dataclass
from math import isqrt

from binary_linear import bits, enc, padding, palette, rings
from core.affine import build, decode


D = 13
FLAG = bytes((1, 1, 1, 0))
PREFIX = [FLAG+bits(x, 8)+bytes(1) for x in range(256)
          if b"\1\1\1" not in bits(x, 8)]
assert len(PREFIX) == 149


def ordinary(m):
    return sorted((u, v, s, t)
                  for u in (0, m) for v in range(-4*m, 1, m)
                  for s in (0, m) for t in range(-m, 4*m, m))


def ring_bound(m):
    return 1 + (8*(m-1)).bit_length()


def choose(k):
    """Exact asymptotic parameter choice. Do not allocate its graph here."""
    q = 1
    while (3*q)**4 <= k:
        q *= 3
    lo, hi = 0, k
    limit = k**31
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**32 < limit:
            lo = mid
        else:
            hi = mid
    m = isqrt((k-hi)//D)//q
    m -= (m+1)%2
    return m*q


@dataclass
class Plan:
    k: int
    m: int
    P: int
    W: int
    # The cutting schedule contains no vertex names and no successors.
    cuts: list


def first_layout(m, pad):
    colors, f = build(m)
    n = len(f)
    g = [(v+1)%n for v in f]
    r = ring_bound(m)
    circles = rings(f), rings(g)
    special = {0}
    for family in circles:
        special.update(c[r%len(c)] for c in family)
    small, large = ordinary(m), palette(m)
    special.update(i for i,c in enumerate(colors) if m < 9 or c not in small)
    k = D*n + 67*len(special)+pad
    front = [39*(i in special)+pad*(i == 0) for i in range(n)]
    codes = []
    for i,c in enumerate(colors):
        if i in special:
            codes.append(PREFIX[100]+enc(bits(2*large.index(c)+(i == 0), 14)))
        else:
            codes.append(PREFIX[small.index(c)])
    zero = bytearray()
    starts, tails = [], [None]*n
    for i in range(n):
        starts.append(len(zero))
        if i in special:
            zero.extend(bytes(39))
            if i == 0:
                zero.extend(padding(pad,(k-1).bit_length()))
        v = (i+1)%n
        tails[v] = len(zero)
        zero.extend(codes[v])
    assert len(zero) == k
    return bytes(zero), f, starts, tails, circles, front


def emit(m, pad, *, short=True):
    zero, f, starts, tails, families, front = first_layout(m,pad)
    k = len(zero)
    zz = zero*3
    r = ring_bound(m)
    W = min(k,5*(80*(r+2)+3*(k-1).bit_length()+8))
    if short:  # For finite tests minimize the cost using exact window tests.
        w = 32
        while w < W:
            if len({zz[i:i+w] for i in range(k)}) == k:
                W = w
                break
            w *= 2
    visits = [(j,e,ring) for j in range(D)
              for e in range(2) for ring in families[e]]
    one = [-1]*k
    for i, start in enumerate(starts):
        for j in range(D):
            one[start+j] = tails[f[i]]
    jump = []
    for j,e,ring in visits:
        x = ring[r%len(ring)]
        assert front[x] >= 39
        jump.append(starts[x]+D+2*j+e)
    assert len(set(jump)) == len(jump)
    for v in jump:
        assert one[v] == -1
        one[v] = -2
    rest = [v for v,t in enumerate(one) if t == -1]
    for v,t in zip(jump,[starts[c[0]] for _,_,c in visits[1:]]+[rest[0] if rest else 0]):
        one[v] = (t-W)%k
    for v,t in zip(rest,rest[1:]+[0]):
        one[v] = (t-W)%k
    root = (starts[visits[0][2][0]]-W)%k
    pos = root
    x, y, cuts = bytearray(), bytearray(), []
    counts = Counter()

    def zeros(size):
        nonlocal pos
        x.extend(bytes(size))
        y.extend(zz[pos:pos+size])
        pos = (pos+size)%k

    def fire():
        nonlocal pos
        x.append(1)
        y.append(0)
        counts[pos] += 1
        pos = one[pos]
        assert pos >= 0

    zeros(k+W)
    for j,e,ring in visits:
        cuts.append((j,e,len(x),len(ring)))
        for i in range(len(ring)+r):
            assert pos == starts[ring[i%len(ring)]]
            zeros(j)
            fire()
            for _ in range(e+1):
                if _:
                    zeros(front[f[ring[i%len(ring)]]])
                size = 41 if zz[pos:pos+D] == PREFIX[100] else D
                zeros(size)
        zeros(D+2*j+e)
        fire()
        zeros(W)
    for v in rest:
        assert pos == v
        fire()
        zeros(W)
    assert len(counts) == k
    table = (zz[root:root+k], [(one[(i+root)%k]-root)%k for i in range(k)])
    return Plan(k,m,pad,W,cuts), x,y,table,Counter(counts.values())


def recover(plan,x,y):
    """Recover the named table without knowing any of the 1 targets."""
    assert len(x) == len(y)
    m, pad, W = plan.m, plan.P, plan.W
    n, r = m*m, ring_bound(m)
    k = plan.k
    assert x[:k+W] == bytes(k+W)
    assert k >= D*n and 0 < W <= k
    zz = bytes(y[:k])*3
    assert y[:k+W] == zz[:k+W]
    loc = {zz[i:i+W]:i for i in range(k)}
    assert len(loc) == k
    small, large = ordinary(m), palette(m)

    def read(buf, i):
        h = PREFIX.index(bytes(buf[i:i+D]))
        if h < 100:
            return D,small[h],0
        assert h == 100
        code = buf[i+D:i+41]
        assert len(code)==28 and not any(code[1::2])
        u = int("".join(map(str,code[::2])),2)
        return 41,large[u//2],39+(u%2)*pad

    markers = [i for i in range(k) if zz[i:i+3] == b"\1\1\1"]
    assert len(markers) == n
    palette_codes = set()
    colors, starts = [], []
    for j,i in enumerate(markers):
        size, c, blank = read(zz,i)
        palette_codes.add(zz[i:i+size])
        assert (i+size+blank)%k == markers[(j+1)%n]
        assert size+blank < k
        colors.append(c)
        starts.append((i+size)%k)
    assert len({(v+j)%k for v in starts for j in range(D)}) == n*D

    # For each test use first-lap endpoints and one repeated endpoint.
    observations = [[[] for _ in range(2)] for _ in range(D)]
    last = k+W
    for j,e,at,length in plan.cuts:
        assert at >= last and length > 0
        word = []
        for _ in range(length+r):
            assert x[at:at+j+1] == bytes(j)+b"\1" and not y[at+j]
            at += j+1
            s = at
            size,c,skip = read(y,at)
            assert bytes(y[at:at+size]) in palette_codes
            at += size
            if e:
                at += skip
                size,c,_skip = read(y,at)
                assert bytes(y[at:at+size]) in palette_codes
                at += size
            assert x[s:at] == bytes(at-s)
            word.append(c)
        assert word[length:] == word[:r]
        observations[j][e].append(word[:length])
        last = at

    one = [-1]*k
    for j, pair in enumerate(observations):
        for family in pair:
            assert sum(map(len, family)) == n
            views = {tuple(w[(i+s)%len(w)] for s in range(r))
                     for w in family for i in range(len(w))}
            assert len(views) == n
        f = decode(colors, *pair)
        for i,v in enumerate(starts):
            one[(v+j)%k] = markers[f[i]]

    # Every non-main target requires its own following W-bit certificate.
    pos = at = 0
    while at < len(x):
        end = x.find(1,at)
        if end < 0:
            end = len(x)
        assert y[at:end] == zz[pos:pos+end-at]
        pos = (pos+end-at)%k
        if end == len(x):
            break
        assert not y[end]
        if one[pos] < 0:
            assert x[end+1:end+1+W] == bytes(W)
            one[pos] = loc[bytes(y[end+1:end+1+W])]
        pos = one[pos]
        at = end+1
    assert min(one)>=0
    return zz[:k], one


def for_budget(k, *, short=False):
    """Select m and remaining space for a prescribed number of states."""
    m = choose(k)
    if m < 3:
        raise ValueError("outside the asymptotic parameter range")
    pad = k-len(first_layout(m,0)[0])
    if pad < 0:
        raise ValueError("not enough space at this finite scale")
    return emit(m,pad,short=short)


def main():
    plan,x,y,table,stats = for_budget(5000)
    assert plan.k == 5000 and recover(plan,x,y) == table
    print("budget",plan.k,"m",plan.m,"P",plan.P,"W",plan.W,"L",len(x),
          "1-twice",stats[2],"1-once",stats[1],"1-more",plan.k-stats[1]-stats[2])
    for m,pad in ((9,0),(11,1),(15,123),(25,11),(33,113),(51,3),(81,157)):
        plan,x,y,table,stats = emit(m,pad,short=m!=9)
        k = len(table[0])
        assert recover(plan,x,y) == table
        print("m",m,"P",pad,"W",plan.W,"k",k,"L",len(x),"1-twice",stats[2],
              "1-once",stats[1],"1-more",k-stats[2]-stats[1],flush=True)
        if m <= 11:
            for cut in (True, False):
                if not cut:
                    y[plan.cuts[0][2]+1] ^= 1
                try:
                    recover(plan,x[:-1] if cut else x,y[:-1] if cut else y)
                except (AssertionError, ValueError, KeyError,IndexError):
                    continue
                raise AssertionError("damaged evidence accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable checks")
    main()
