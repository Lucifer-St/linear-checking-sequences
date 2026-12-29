"""Exact finite replay and inverse for the ten-bit construction. Standard library only."""

from bisect import bisect_right
from itertools import product
from math import gcd


D = 10
LEFT = (0, 2, 3, 1, 5, 4)
RIGHT = (0, 6, 7, 5, 1, 4)
HEADER = "0" * 13 + "1" + "0" * 32 + "1"
PAIR = HEADER[13:]
GROUP = ("0" * 12 + "1" + "0" * 13, "0" * 13 + "1" + "0" * 12)


def parameters(m):
    assert m >= 1 and m % 2
    s = D * m
    rows = [b for b in range(m) if gcd(D * b + 1, s) == 1]
    n = m * len(rows)
    w, t = (m - 1).bit_length(), (n - 1).bit_length()
    g = len(HEADER) + 26 * (1 + 4 * w)
    return rows, s, w, g, t, (3 * t + 4) * (D + g + 1)


def de_bruijn(t):
    """Concatenate binary Lyndon words whose lengths divide t."""
    word = [0] * (t + 1)

    def visit(i, period):
        if i > t:
            if t % period == 0:
                yield from word[1:period + 1]
            return
        word[i] = word[i - period]
        yield from visit(i + 1, period)
        if word[i] == 0:
            word[i] = 1
            yield from visit(i + 1, i)

    if t == 0:
        return "0"
    bits = "".join(map(str, visit(1, 1)))
    cyclic = bits + bits[:t - 1]
    assert len(bits) == 2 ** t == len({cyclic[i:i + t] for i in range(len(bits))})
    return bits


def block(left, right, bit):
    return f"{LEFT[left]:03b}0{bit}01{RIGHT[right]:03b}"


def check_code():
    labels, bits = range(6), (0, 1)
    ordinary = {}
    count = 0
    for u, v, w, a, b in product(labels, range(1, 6), labels, bits, bits):
        pair = block(u, v, a) + block(v, w, b)
        for j in range(D):
            key = pair[j:j + D]
            assert ordinary.setdefault(key, (j, v)) == (j, v)
            count += 1
    assert count == 7200 and len(ordinary) == 220
    assert min(x.count("1") for x in ordinary) == 2
    boundaries = 0
    for u, w, a, b in product(labels, labels, bits, bits):
        left, right = block(u, 0, a), block(0, w, b)
        pair = left + "0" * 12 + right
        for j in range(D + 12):
            assert pair[j:j + D] not in ordinary
            boundaries += 1
        for c, e, flag in product(GROUP, GROUP, bits):
            gap = HEADER + c + e + "0" * flag
            assert all(gap[j:j + D].count("1") <= 1 for j in range(len(gap) - D + 1))
            word = left + gap + right
            assert word.find(PAIR) == D + 13 and word.find(PAIR, D + 14) == -1
    assert boundaries == 144 * 22
    print(f"ordinary contexts={count}  distinct words={len(ordinary)}"
          f"  special boundary windows={boundaries}")
    return ordinary


def cycles(mapping):
    assert set(mapping) == set(mapping.values())
    seen = set()
    for start in mapping:
        if start in seen:
            continue
        path = []
        x = start
        while x not in seen:
            seen.add(x)
            path.append(x)
            x = mapping[x]
        assert x == start
        yield path


def build(m, compact, long_count):
    """Generate the rooted counter, complete 1-column and public input cuts."""
    rows, s, w, g, t, W = parameters(m)

    def raw(a, b):
        return a, (b + 4 * a) % m

    R = {}
    for x in product(range(m), rows):
        y = raw(*x)
        while y[1] not in rows:
            y = raw(*y)
        R[x] = y
    reps = [path[0] for path in cycles(R)]
    old = [R[x] for x in reps]
    for i, x in enumerate(reps):
        R[x] = old[i - 1]
    alpha = {y: x for x, y in R.items()}
    order, = cycles({x: alpha[x] for x in R})
    index = {x: i for i, x in enumerate(order)}
    n = len(order)
    beta, S, T = {}, {}, {}
    for (a, b), j in product(R, range(D)):
        x = (a, b, j)
        carry, target = divmod(D * a + j + D * b + 1, s)
        u, v = divmod(target, D)
        beta[x], S[x], T[x] = (u, b, v), (*alpha[u, b], v), str(carry)
    runs = [("S", path) for path in cycles(S)] + [("beta", path) for path in cycles(beta)]
    special = {index[R[y]] for y in R if R[y] != raw(*y)}
    ahead = 3 * t + 6 if compact else W + 3
    assert D - 1 + W < ahead * (D + g)
    for kind, path in runs:
        i = index[path[0][:2]]
        # The last S step ends at the representative, so it crosses block i-1.
        if kind == "S":
            special.add((i - 1) % n)
        else:
            assert path[0][::2] == (0, 0) and len(path) == s
        special.update((i + j) % n for j in range(min(n, ahead + 1)))
    assert 0 <= long_count <= len(special)
    extended = set(sorted(special)[:long_count])
    labels, gaps = [], []
    for i, (a, b) in enumerate(order):
        u, v = alpha[a, b]
        if i in special:
            flag = int(i in extended)
            coords = "".join(f"{z:0{w}b}" for z in (a, b, u, v)) if w else ""
            bits = str(flag) + coords
            gaps.append(HEADER + "".join(GROUP[int(z)] for z in bits) + "0" * flag)
            labels.append(0)
        else:
            assert raw(u, v) == (a, b)
            labels.append(1 + (v + 4 * u) // m)
            gaps.append("")
    sync = de_bruijn(t)[:n]
    starts, chunks, k = [], [], 0
    for i in range(n):
        starts.append(k)
        chunks.append(block(labels[i - 1], labels[i], sync[i]) + gaps[i])
        k += len(chunks[-1])
    assert k == n * D + len(special) * g + long_count

    def position(x):
        return starts[index[x[:2]]] + x[2]

    counter = "".join(chunks)
    one = {position(x): (T[x], position(y)) for x, y in beta.items()}
    used = [0] * n
    links, script = [], [("init", k + W)]
    for kind, path in runs:
        if kind == "S":
            for x in path:
                script.extend([("step", 1), ("read", len(chunks[index[beta[x][:2]]]))])
        else:
            script.append(("beta", s))
        q = (position(path[0]) + W) % k
        i = bisect_right(starts, q) % n
        assert used[i] < len(gaps[i])
        tap = starts[i] + D + used[i]
        used[i] += 1
        links.append(tap)
        script.extend([("close", W), ("walk", (tap - q) % k), ("link", 1), ("lock", W)])
    assert max(used) <= 4 * D
    rest = sorted(set(range(k)) - set(one) - set(links))
    script.extend([("link", 1), ("lock", W)] * len(rest))
    anchors = [position(path[0]) for _, path in runs] + rest
    for q, dest in zip(links + rest, anchors[1:] + anchors[:1]):
        one[q] = ("0", (dest - W) % k)
    assert len(one) == k
    root = (anchors[0] - W) % k
    rooted = {(q - root) % k: (o, (z - root) % k) for q, (o, z) in one.items()}
    main = {}
    for (a, b, j) in beta:
        u, v = R[a, b]
        x, y = 2 * (D * a + j), D * b + 1
        z = 2 * (D * u + j)
        lam = 2 if index[u, v] in special else 1
        tag = (u, v, a, b, j) if lam == 2 else None
        main[(position((a, b, j)) - root) % k] = (
            j, lam, lam * z - x, D * v + 1 - z - lam * (x + y), tag)
    print(f"m={m}  blocks={n}  ordinary={n-len(special)}  long={long_count}"
          f"  k={k}  W={W}  max taps={max(used)}  length={sum(t for _, t in script)}")
    return counter[root:] + counter[:root], rooted, script, main


def observe(counter, one, script):
    """Emit output strings one input cut at a time, without source addresses."""
    k = len(counter)
    tape = counter * (2 + max(t for _, t in script) // k)
    q = 0
    for kind, length in script:
        if kind in ("beta", "step", "link"):
            bits = []
            for _ in range(length):
                bit, q = one[q]
                bits.append(bit)
            yield kind, "".join(bits)
        else:
            yield kind, tape[q:q + length]
            q = (q + length) % k


def scan(m, counter, ordinary):
    """Decode all three word lengths starting at every physical position."""
    rows, s, w, g, t, W = parameters(m)
    n, k = m * len(rows), len(counter)
    tape = counter * (2 + W // k)
    alpha, colour, book, specials, lengths = {}, {}, {}, {}, {}
    for q in range(k):
        short = tape[q:q + D]
        if short in ordinary:
            j, label = ordinary[short]
            lam, U, V, tag = 1, 0, -s * (label - 1) - 4 * j, None
            size = D
        else:
            # A marker at q + 23 - j is possible only on a special main block.
            marker = tape.find(PAIR, q + 14, q + D + 13 + len(PAIR))
            if marker == -1:
                continue
            j = q + D + 13 - marker
            start = marker + len(PAIR)
            bits = "".join(str(GROUP.index(tape[z:z + 26]))
                           for z in range(start, start + g - len(HEADER), 26))
            coords = [bits[1 + i * w:1 + (i + 1) * w] for i in range(4)]
            a, b, u, v = (int(z or "0", 2) for z in coords)
            x, y = 2 * (D * u + j), D * v + 1
            z = 2 * (D * a + j)
            lam, U, V = 2, 2 * z - x, D * b + 1 - z - 2 * (x + y)
            size = D + g + int(bits[0])
            tag = (a, b, u, v, j)
            assert tag not in specials
            specials[tag] = (q + size) % k
        lengths[q] = [size]
        alpha[q] = (q + size) % k
        colour[alpha[q]] = j, lam, U, V, tag
        key = tape[q:q + size]
        assert book.setdefault(key, colour[alpha[q]]) == colour[alpha[q]]
    paths = list(cycles(alpha))
    assert len(paths) == D and {colour[p[0]][0] for p in paths} == set(range(D))
    for path in paths:
        assert len(path) == n and len({colour[x][0] for x in path}) == 1
        assert any(colour[x][1] == 2 for x in path)
    for q in range(k):
        hits = [length for length in (D, D + g, D + g + 1) if tape[q:q + length] in book]
        assert hits == lengths.get(q, [])
    # Extract the embedded bits from the counter, independently of the generator.
    zero, = (p for p in paths if colour[p[0]][0] == 0)
    sync = "".join(tape[q + 4] for q in zero)
    wrapped = sync * (2 + 3 * t // n)
    assert len({wrapped[i:i + 3 * t] for i in range(n)}) == n
    return alpha, colour, book, specials


def exact(n, d):
    quotient, remainder = divmod(n, d)
    assert remainder == 0
    return quotient


def solve(equations):
    """Solve d_i*z[i+1] = p_i*z[i] + term_i cyclically over the integers."""
    multiplier, offset, scale = 1, 0, 1
    for p, d, term in equations:
        multiplier *= p
        offset = p * offset + scale * term
        scale *= d
    assert scale != multiplier
    z = exact(offset, scale - multiplier)
    values = []
    for p, d, term in equations:
        values.append(z)
        z = exact(p * z + term, d)
    assert z == values[0]
    return values


def decode(m, k, records, ordinary):
    expected, s, _, _, _, W = parameters(m)
    kind, prefix = next(records)
    assert kind == "init" and len(prefix) == k + W and prefix[k:] == prefix[:W]
    counter = prefix[:k]
    # Use a short exact prefix as an index when it is already injective.
    width = min(64, W)
    while True:
        locks = {prefix[i:i + width]: i for i in range(k)}
        if len(locks) == k:
            break
        assert width < W
        width = min(W, 2 * width)

    def locate(out):
        start = locks[out[:width]]
        assert len(out) == W and prefix[start:start + W] == out
        return start

    alpha, colour, book, specials = scan(m, counter, ordinary)
    paths = list(cycles(alpha))
    a = {}
    for path in paths:
        edges = [colour[alpha[x]] for x in path]
        a.update(zip(path, solve([(lam, 1, -u) for _, lam, u, _, _ in edges])))
    energy = sum(2 * a[x] ** 2 + exact(2 * (a[x] + u) * v, lam)
                 for x, (_, lam, u, v, _) in colour.items())
    state = W % k
    one, seen, rows, steps = {}, set(), set(), []
    s_count = s_total = 0
    for kind, out in records:
        if kind == "beta":
            b = out.count("1")
            assert len(out) == s and gcd(b, s) == 1 and b not in rows
            rows.add(b)
            energy += sum(2 * b * b - 2 * b * (2 * s * int(t)) for t in out)
        elif kind == "step":
            cut, edge = next(records)
            assert cut == "read"
            _, lam, u, v, tag = book[edge]
            if tag is not None:
                assert tag not in seen
                seen.add(tag)
            steps.append((2 * s * int(out), lam, u, v, tag))
        elif kind == "close":
            assert locate(out) == state and state in alpha
            if steps:
                # One globally unique label suffices even for a long S tour.
                assert specials[steps[-1][-1]] == state
                s_count += 1
                s_total += len(steps)
                cs = solve([(-1, lam, v - t) for t, lam, _, v, _ in steps])
                # Step i reads T at its source and U,V at its endpoint.
                for i, c in enumerate(cs):
                    t, u = steps[i][0], steps[i - 1][2]
                    energy += c * c + (c + t) ** 2 - 2 * u * c
                steps = []
            state = (state + W) % k
        elif kind == "walk":
            assert prefix[state:state + len(out)] == out
            state = (state + len(out)) % k
        else:
            assert kind == "link" and state not in alpha and state not in one
            tag, lock = next(records)
            assert tag == "lock"
            dest = locate(lock)
            one[state] = (out, dest)
            state = (dest + W) % k
    assert not steps and energy == 0
    assert rows == {D * z + 1 for z in expected}
    assert seen == set(specials)
    assert s_total == s * len(rows) == len(alpha) == k - len(one)
    b = {}
    for path in paths:
        equations = []
        for x in path:
            y = alpha[x]
            _, lam, _, v, _ = colour[y]
            equations.append((1, lam, -a[x] - lam * a[y] - v))
        b.update(zip(path, solve(equations)))
    address = {(a[x], b[x]): x for x in alpha}
    assert set(address) == set(product(range(0, 2 * s, 2), rows))
    for x in alpha:
        carry, target = divmod(a[x] + 2 * b[x], 2 * s)
        one[x] = (str(carry), address[target, b[x]])
    print(f"  rows={len(rows)}  S cycles={s_count}  unique special tags={len(seen)}  E={energy}")
    return counter, one, colour


def test(ordinary, m, compact, long_count):
    C, f, script, truth = build(m, compact, long_count)
    k = len(C)
    recovered, one, main = decode(m, k, observe(C, f, script), ordinary)
    assert recovered == C and one == f and main == truth
    q = 0
    visits = [0] * k
    for (kind, length), (_, out) in zip(script, observe(C, f, script)):
        assert length == len(out)
        if kind in ("beta", "step", "link"):
            for bit in out:
                visits[q] += 1
                emitted, q = one[q]
                assert bit == emitted
        else:
            # Compare complete intervals between counter wraps, including
            # the first test where W itself can exceed the cycle length.
            offset = 0
            while offset < length:
                width = min(k - q, length - offset)
                assert out[offset:offset + width] == recovered[q:q + width]
                offset += width
                q = (q + width) % k
    assert q == parameters(m)[-1] % k
    assert all(v == (2 if i in main else 1) for i, v in enumerate(visits))
    print("  exact rooted table, replay and visit counts passed")
    return {(j, exact(-v - 4 * j, D * m)) for j, lam, _, v, _ in main.values() if lam == 1}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    code = check_code()
    covered = set()
    for case in [(1, False, 1), (3, False, 0), (5, False, 6),
                 (7, True, 8), (9, True, 17), (13, True, 12), (19, True, 12)]:
        covered.update(test(code, *case))
    assert covered == set(product(range(D), range(5)))
    print("All 50 ordinary phase and carry pairs occurred in the replays.")
