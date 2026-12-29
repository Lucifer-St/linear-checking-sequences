"""Recover a rooted binary Mealy table from k and one finite record.

This module has no access to the emitter, grid permutations, run boundaries,
representatives, connector order, root position or local choices.
"""

from itertools import product
from math import isqrt
from typing import NamedTuple

P = 34
HUBS = (P, P + 1)
Color = tuple[int, int, int, int]


class Table(NamedTuple):
    root: int
    targets: tuple[list[int], list[int]]
    outputs: tuple[bytes, bytes]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def palette(m):
    """Public lexicographic numbering of the possible grid colors."""
    shifts = [(i, j) for i in range(-4, 5) for j in range(-4, 5)
              if abs(i) + abs(j) <= 4]
    base = product(range(2), range(-4, 1), range(2), range(-1, 4))
    colors = sorted({(m*u + 2*i, m*v + j - i, m*d, m*t)
                     for u, v, d, t in base for i, j in shifts})
    require(len(colors) <= 4100, "palette too large")
    return colors


def solve(a, b, offsets):
    """Solve b*x[i+1] = a*x[i] + offsets[i] cyclically over the integers."""
    constant, denominator = 0, 1
    for offset in offsets:
        constant = a * constant + offset * denominator
        denominator *= b
    x, rem = divmod(constant, denominator - a**len(offsets))
    require(rem == 0, "nonintegral cycle coordinate")
    answer = []
    for offset in offsets:
        answer.append(x)
        x, rem = divmod(a*x + offset, b)
        require(rem == 0, "nonintegral coordinate")
    require(x == answer[0], "coordinate cycle did not close")
    return answer


def named(colors, basic, extended):
    """Evaluate the three independent energy sums, then name the destinations."""
    n = len(colors)
    nxt = [(i+1) % n for i in range(n)]
    a = solve(2, 1, [-colors[y][0] for y in nxt])
    energy = sum(2*x*x + (x+u)*v for x, (u, v, _, _) in zip(a, colors))
    for cycle in basic:
        b = solve(2, 1, [-c[2] for c in cycle])
        energy += sum(2*x*x - 2*x*t + d*t for x, (_, _, d, t) in zip(b, cycle))
    for cycle in extended:
        c = solve(-1, 4, [2*y[1] - x[3] for x, y in zip(cycle, cycle[1:]+cycle[:1])])
        energy += sum(x*x + (-2*x+v)**2 + (d-2*u)*x
                      for x, (u, v, d, _) in zip(c, cycle))
    require(energy == 0, "nonzero energy")
    b = solve(1, 2, [-a[i] - 2*a[y] - colors[y][1] for i, y in enumerate(nxt)])
    index = {(x, y): i for i, (x, y) in enumerate(zip(a, b))}
    require(len(index) == n, "repeated coordinates")
    f = []
    for i, (_, _, d, t) in enumerate(colors):
        z = 2*b[i] - d
        half, rem = divmod(-a[i] - b[i] + t, 2)
        require(rem == 0 and (z-half, z) in index, "missing destination")
        f.append(index[z-half, z])
    require(len(set(f)) == n, "nonbijective reconstruction")
    return f


def windows(colors, action, r):
    index = {}
    for i in range(len(colors)):
        x, key = i, []
        for _ in range(r):
            key.append(colors[x])
            x = action[x]
        index[tuple(key)] = i
    require(len(index) == len(colors), "repeated color window")
    return index


class Counter:
    def __init__(self, k, word, response):
        ring = response[:k]
        twice = ring + ring
        self.starts = sorted((q + P) % k for q in range(k) if twice.startswith(b"1110", q))
        n = len(self.starts)
        m = isqrt(n)
        require(m >= 3 and m % 2 and m*m == n, "invalid grid size")
        self.r = 1 + (m-1).bit_length()
        self.gaps = [(self.starts[(i+1) % n] - s) % k for i, s in enumerate(self.starts)]
        require(min(self.gaps) >= 40, "short block")
        marks = {q for q in range(k) if twice.startswith(b"0110", q)}
        require(marks == {(s-1) % k for s in self.starts}, "incorrect boundary markers")

        colors = palette(m)
        self.colors, self.codes = [], {}
        flags = []
        for s, gap in zip(self.starts, self.gaps):
            pos = (s-P) % k
            code = twice[pos:pos+P]
            require(code[5::2] == b"0"*15, "bad code separators")
            require(twice[s:s+gap-P] == b"110" + b"0"*(gap-P-3), "invalid spacer")
            label, flag = divmod(int(code[4::2], 2), 4)
            require(label < len(colors) and flag < 3, "bad code")
            flags.append(flag)
            self.colors.append(colors[label])
            self.codes[code] = colors[label], gap
        self.d = min(self.gaps) if 0 in flags else min(self.gaps) // 4
        d = self.d
        remainder = (k - n*d) % (3*d)
        require(d >= 40 and flags.count(2) == 1, "invalid padding")
        for gap, flag in zip(self.gaps, flags):
            require(gap == (d, 4*d, 4*d+remainder)[flag], "invalid length flag")
        windows(self.colors, [(i+1) % n for i in range(n)], self.r)
        self.W = 7*d*(self.r+2)
        require(self.W < k, "these fixtures use W < k")
        self.index = {twice[q:q+self.W]: q for q in range(k)}
        require(len(self.index) == k, "repeated counter window")
        end = k + self.W
        require(word[:end] == b"0"*end and response[:end] == twice[:end], "bad prefix")


class Step(NamedTuple):
    first: int
    last: int
    color: Color


class Run(NamedTuple):
    steps: list[Step]
    cycle: tuple[Color, ...]
    connector: int


def read_family(word, response, pos, counter, j, extended):
    """Split on long zero gaps. The endpoint colors do not use a run's entry state."""
    n, r, d = len(counter.starts), counter.r, counter.d
    runs, seen = [], set()
    while len(seen) < n:
        steps = []
        previous_gap = None
        while True:
            first = word.find(b"1", pos)
            require(first >= 0, "missing jump")
            if word[first+1:first+1+counter.W] == b"0"*counter.W:
                require(steps, "empty run")
                require(first-pos == d + 2*j + extended, "bad connector advance")
                pos = first + 1 + counter.W
                break
            if j in HUBS:
                last = first
                gap = first - pos - j
            else:
                require(first-pos == j, "bad local advance")
                last = word.find(b"1", first+1)
                require(last >= 0, "missing second jump")
                gap = last - first - 1 + j - P
            require(gap in counter.gaps and previous_gap in (None, gap), "step length mismatch")
            pos = last + 1 + P
            require(word[last+1:pos] == b"0"*P, "bad code input")
            code = response[pos-P:pos]
            require(code in counter.codes, "missing intermediate code")
            if extended:
                end = pos + counter.codes[code][1]
                require(word[pos:end] == b"0"*(end-pos), "bad extension")
                pos = end
                code = response[pos-P:pos]
                require(code in counter.codes, "missing endpoint code")
            color, previous_gap = counter.codes[code]
            steps.append(Step(first, last, color))

        colors = tuple(step.color for step in steps)
        length = len(colors) - r
        require(length > 0 and colors[length:] == colors[:r], "open walk did not close")
        for i in range(length):
            key = colors[i:i+r]
            require(key not in seen, "duplicate observed window")
            seen.add(key)
        runs.append(Run(steps, colors[:length], first))
    require(len(seen) == n, "bad family size")
    return runs, pos


def decode(k, word, response):
    """Names in the recovered table are distances from the root along input zero."""
    require(len(word) == len(response) and len(word) >= k, "invalid record length")
    for sequence in (word, response):
        require(sequence.count(b"0") + sequence.count(b"1") == len(sequence), "nonbinary")
    counter = Counter(k, word, response)
    s, d, r, W = counter.starts, counter.d, counter.r, counter.W
    n = len(s)
    targets, outputs = [-1]*k, bytearray(k)
    inverse = [{}, {}]
    connectors = {}
    late = [0, 0]
    pos = k+W
    for j in (*HUBS, *(x for x in range(d) if x not in HUBS)):
        basic, pos = read_family(word, response, pos, counter, j, 0)
        extended, pos = read_family(word, response, pos, counter, j, 1)
        f = named(counter.colors, [run.cycle for run in basic], [run.cycle for run in extended])
        for test, family in enumerate((basic, extended)):
            action = [(y+test) % n for y in f]
            lookup = windows(counter.colors, action, r)
            # Check both directed readings against the named candidate, including closure.
            for run in family:
                length = len(run.cycle)
                colors = tuple(st.color for st in run.steps)
                names = [lookup.get(colors[t:t+r]) for t in range(length+1)]
                require(None not in names and names[-1] == names[0], "wrong named windows")
                require(all(action[x] == y for x, y in zip(names, names[1:])), "wrong edge")
                terminal = names[(len(colors)-1) % length]
                require(counter.gaps[terminal] >= 4*d, "unmarked terminal")
                connectors[run.connector] = (s[terminal] + d + 2*j + test) % k
                if test:
                    continue
                # The first endpoint supplies a source for the second step.
                for x, step in zip(names[:-1], run.steps[1:]):
                    dest = (s[f[x]] - P) % k
                    if j in HUBS:
                        source = (s[(x+1) % n] + j) % k
                        inverse[j-P][dest] = source
                    else:
                        source = (s[x] + j) % k
                        mid = response[step.first+1:step.last]
                        candidates = [e for e in (0, 1) if len(mid) >= P+e+1 and
                                      mid.startswith(b"0110", len(mid)-P-e-1)]
                        require(len(candidates) == 1, "missing local boundary marker")
                        e = candidates[0]
                        require(j+e < d, "illegal last offset")
                        require(dest in inverse[e], "missing inverse hub")
                        second = inverse[e][dest]
                        require(second == (s[(x+1) % n] + P + e) % k, "wrong hub source")
                        dest = (second-len(mid)) % k
                        require(dest == (source+e) % k, "wrong local target")
                        if counter.gaps[x] == d and j+e == d-1:
                            require(mid.startswith(b"0110"), "late marker must be first")
                            late[e] += 1
                    require(targets[source] == -1, "duplicate main source")
                    targets[source], outputs[source] = dest, response[step.first]
        if j in HUBS:
            require(len(inverse[j-P]) == n, "noninjective hub")
    require(targets.count(-1) == k-d*n, "missing main source")

    # Only now replay from the root, forcing routing targets from W-bit windows.
    tail = pos
    ring = response[:k] * 2
    pos, q = k+W, W
    while pos < len(word):
        jump = word.find(b"1", pos)
        end = len(word) if jump < 0 else jump
        require(response[pos:end] == ring[q:q+end-pos], "counter replay mismatch")
        if jump < 0:
            break
        q = (q + jump-pos) % k
        if jump in connectors or jump >= tail:
            if jump in connectors:
                require(q == connectors[jump], "wrong connector source")
            else:
                require(jump == tail, "bad residual input")
                tail += 1+W
            require(targets[q] == -1 and word[jump+1:jump+1+W] == b"0"*W, "bad route")
            key = response[jump+1:jump+1+W]
            require(key in counter.index, "unknown routing window")
            targets[q], outputs[q] = counter.index[key], response[jump]
        require(targets[q] >= 0 and outputs[q] == response[jump], "main replay mismatch")
        q, pos = targets[q], jump+1
    require(tail == len(word) and -1 not in targets, "incomplete table")
    table = Table(0, (list(range(1, k))+[0], targets), (response[:k], bytes(outputs)))
    return table, {"connectors": len(connectors), "residual": k-n*d-len(connectors),
                   "ordinary_last_self": late[0], "ordinary_penultimate_next": late[1]}
