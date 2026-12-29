"""Finite end-to-end replay of the binary construction. Standard library.

The verifier takes a flat input/output trace and a public cutting schedule,
never the unknown 1 successors. Small parameters use direct window checks.
"""
from dataclasses import dataclass
from core.affine import build, decode
from math import isqrt


def bits(x, width):
    return bytes(map(int, format(x, f"0{width}b")))


def enc(x):
    return b"".join(bytes((v, 0)) for v in x)


def rings(f):
    seen = set()
    out = []
    for x in range(len(f)):
        if x not in seen:
            path = []
            while x not in seen:
                seen.add(x)
                path.append(x)
                x = f[x]
            assert x == path[0]
            out.append(path)
    return out


def windows(f, labels, r):
    ans = []
    for v in range(len(f)):
        w = []
        for _ in range(r):
            w.append(labels[v])
            v = f[v]
        ans.append(tuple(w))
    return ans


@dataclass(frozen=True)
class Sizes:
    n: int
    D: int
    P: int
    r: int
    W: int
    cb: int

    @property
    def k(self):
        return self.n*self.D+self.P

    @property
    def H(self):
        return 4+2*(self.cb+1)

    def tail(self, v):
        return (v*self.D-self.H) % self.k


def padding(length, t):
    # Prefer one in the de Bruijn graph, checking the needed prefix directly.
    if not length:
        return bytes()
    count = length//3
    word = bytearray(t)
    used = {bytes(word)}
    while len(word) < count:
        prev = word[-(t-1):]
        x = 1 if bytes(prev)+b"\1" not in used else 0
        word.append(x)
        key = bytes(word[-t:])
        assert key not in used
        used.add(key)
    return b"".join(bytes((1, x, 0)) for x in word[:count])+bytes(length % 3)


def palette(m):
    # Superset of the possible colours. This is known before gluing.
    raw = {(u+2*da, v+db-da, s, t)
           for u in (0,m) for v in range(-4*m,1,m)
           for s in (0,m) for t in range(-m,4*m,m)
           for da in range(-4,5) for db in range(-4,5) if abs(da)+abs(db)<=4}
    assert len(raw) <= 4100
    return sorted(raw)


def layout(k):
    D, cb = 33, 13
    H = D-1
    m = isqrt(k//D)
    m -= (m+1)%2
    if m < 3:
        raise ValueError("use k >= 297")
    r = (8*(m-1)).bit_length()+1
    colors, f = build(m)
    n = len(colors)
    g = [(v+1) % n for v in f]
    ids = {color:i for i,color in enumerate(palette(m))}
    c = [ids[t] for t in colors]
    P = k-n*D
    t = (k-1).bit_length()
    B = (r+2)*D+3*t+8
    par = Sizes(n, D, P, r, min(k, 5*B), cb)
    for perm in ([(i+1) % n for i in range(n)], f, g):
        assert len(set(windows(perm, c, r))) == n
    z = bytearray()
    for i in range(n):
        v = (i+1) % n
        z.extend(bytes(D-H))
        if not v:
            z.extend(padding(P,t))
        z.extend(bytes((1, 1, 1, 0)))
        z.extend(enc(bits(c[v], cb)+bytes((int(v == n-1),))))
    assert len(z) == k
    one = [par.tail(f[i//D]) if i < n*D else (i+1-par.W) % k for i in range(k)]
    return par, bytes(z), one, (rings(f), rings(g))


def emit(par, zero, one, circles):
    # x,y are the actual flat external sample. Cuts give offsets and lengths only.
    x, y, cuts = bytearray(), bytearray(), []
    pos = 0
    zz = zero*3

    def walk(length):
        nonlocal pos
        x.extend(bytes(length))
        y.extend(zz[pos:pos+length])
        pos = (pos+length) % par.k

    def jump():
        nonlocal pos
        x.append(1)
        y.append(0)
        pos = one[pos]

    walk(par.k+par.W)
    for j in range(par.D):
        for mode, cycles in enumerate(circles):
            runs = []
            for group in cycles:
                walk((group[0]*par.D-pos) % par.k)
                runs.append((len(x), len(group)))
                # For small checks even cycles shorter than r are permitted.
                for _ in range(1+(par.r+len(group)-1)//len(group)):
                    for v in group:
                        assert pos == v*par.D
                        walk(j)
                        jump()
                        walk(par.H)
                        if mode:
                            walk(par.D + (par.P if pos == (par.n-1)*par.D else 0))
            cuts.append(runs)
    if par.P:
        walk((par.n*par.D-pos) % par.k)
        for _ in range(par.P):
            jump()
            walk(par.W)
    return x, y, cuts


def recover(par, x, y, cuts):
    k, n, D, W, H, r = par.k, par.n, par.D, par.W, par.H, par.r
    assert len(x) == len(y) and len(cuts) == 2*D
    assert x[:k+W] == bytes(k+W)
    zero = bytes(y[:k])
    zz = zero*3
    assert y[k:k+W] == zero[:W]
    loc = {zz[i:i+W]:i for i in range(k)}
    assert len(loc) == k
    tail = {par.tail(v) for v in range(n)}
    assert {i for i in range(k) if zz[i:i+3] == b"\1\1\1"} == tail
    codes, colors = set(), []
    for v in range(n):
        t = par.tail(v)
        code = zz[t:t+H]
        assert code[-2] == int(v == n-1)
        codes.add(code)
        colors.append(int("".join(map(str, code[4:4+2*par.cb:2])), 2))
    one = [-1]*k
    offset = k+W
    for j in range(D):
        readings = []
        for mode in range(2):
            words, all_windows = [], set()
            for start, length in cuts[2*j+mode]:
                assert length > 0 and start >= offset and not any(x[offset:start])
                offset = start
                this = []
                laps = 1+(r+length-1)//length
                for _ in range(laps*length):
                    assert x[offset:offset+j+1] == bytes(j)+b"\1"
                    assert y[offset+j] == 0
                    offset += j+1
                    stop = offset+H
                    mid = bytes(y[offset:stop])
                    assert mid in codes
                    if mode:
                        stop += D+mid[-2]*par.P
                    assert x[offset:stop] == bytes(stop-offset)
                    last = bytes(y[stop-H:stop])
                    assert last in codes
                    this.append(last)
                    offset = stop
                assert this[:length]*laps == this
                words.append([int("".join(map(str, a[4:4+2*par.cb:2])), 2)
                              for a in this[:length]])
                for i in range(length):
                    all_windows.add(tuple(this[i:i+r]))
            assert len(all_windows) == n == sum(map(len, words))
            readings.append(words)
        pal = palette(isqrt(n))
        f = decode([pal[c] for c in colors],
                   *[[[pal[c] for c in w] for w in family] for family in readings])
        for v in range(n):
            one[v*D+j] = par.tail(f[v])
    # The prefix has no visits to extra 1-cells. Recompute the current state.
    pos = at = 0
    while at < offset:
        nxt = x.find(b"\1", at, offset)
        if nxt < 0:
            nxt = offset
        assert y[at:nxt] == zz[pos:pos+nxt-at]
        pos = (pos+nxt-at) % k
        if nxt < offset:
            assert pos < n*D and y[nxt] == 0
            pos = one[pos]
        at = nxt+1
    if par.P:
        t = x.index(1, offset)
        assert y[offset:t] == zz[pos:pos+t-offset]
        assert (pos+t-offset) % k == n*D
        for v in range(n*D, k):
            assert x[t:t+1+W] == b"\1"+bytes(W) and y[t] == 0
            one[v] = loc[bytes(y[t+1:t+1+W])]
            assert (one[v]+W) % k == (v+1) % k
            t += W+1
        offset = t
    assert offset == len(x) and min(one) >= 0
    return zero, one


def main():
    for k in (297, 580, 825, 1616, 33*11**2+151, 33*21**2+532, 33*33**2+1):
        par, zero, one, circles = layout(k)
        x,y,cuts = emit(par,zero,one,circles)
        assert recover(par,x,y,cuts) == (zero,one)
        for fault in ("cut", "flip"):
            if fault == "flip":
                y[cuts[0][0][0]+1] ^= 1
            try:
                recover(par, x if fault == "flip" else x[:-1],
                        y if fault == "flip" else y[:-1],cuts)
            except (AssertionError, ValueError, KeyError):
                continue
            raise AssertionError("accepted corrupted evidence")
        print(par, 'ratio', round(len(x)/k,3), "k", par.k, "length", len(x), "cycles",
              tuple(map(len, circles)), "recovered; both corruptions rejected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
