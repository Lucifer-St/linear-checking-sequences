"""Finite checks for forest.md. Run with Python 3.9+ and assertions enabled."""

from itertools import combinations, product


def column(d, e, feedback):
    """Least significant bit first. Feedback is a truth table on the low bits."""
    out = []
    for x in range(4**d):
        a = [(x >> (2*i)) & 1 for i in range(d)]
        b = [(x >> (2*i+1)) & 1 for i in range(d)]
        u = [a[i+1] ^ (e & b[i]) for i in range(d-1)]
        u.append(b[-1] ^ feedback[x % (4**d // 2)])
        v = [z ^ (e & t) for z, t in zip([a[0]] + b[:-1], u)]
        out.append(sum((u[i] + 2*v[i]) << (2*i) for i in range(d)))
    assert sorted(out) == list(range(4**d))
    return out


def orbit(p, x):
    seen = set()
    while x not in seen:
        seen.add(x)
        x = p[x]
    return seen


def full_cycle(d, e):
    half = 4**d // 2
    f = [0] * half
    p = column(d, e, f)
    for x in range(half):
        if x + half not in orbit(p, x):
            p[x], p[x + half] = p[x + half], p[x]
            f[x] = 1
    assert column(d, e, f) == p and len(orbit(p, 0)) == 2*half
    return p


def level(pair):
    x = pair[0] ^ pair[1]
    return (x & -x).bit_length() - 1


def check_graph(t):
    """Check the undirected multigraph independently by union-find."""
    k = len(t[0])
    parent = {p: p for p in combinations(range(k), 2)}
    higher = dict.fromkeys(parent, 0)

    def find(p):
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p

    count = 0
    for p in parent:
        x, y = p
        if (x ^ y) & 1:
            continue
        for col in t:
            q = tuple(sorted((col[x], col[y])))
            a, b = find(p), find(q)
            assert a != b, (p, q)
            parent[a] = b
            count += 1
            assert level(p) != level(q)
            higher[p if level(p) < level(q) else q] += 1
    assert all(n == int(x ^ y != k // 2) for (x, y), n in higher.items())
    assert count == k * (k-2) // 2
    assert len({find(p) for p in parent}) == k // 2
    return len(parent), count


def check_separation(t, d):
    """All input words of length 2d, simultaneously from all states."""
    k = len(t[0])
    for word in product(range(2), repeat=2*d):
        outputs = set()
        for q in range(k):
            value = 0
            for e in word:
                value = 2*value + q % 2
                q = t[e][q]
            outputs.add(value)
        assert len(outputs) == k


def tour(t):
    """Euler circuit with vertices (state, previous input)."""
    available = {(q, r): [1, 0] for q in range(len(t[0])) for r in (0, 1)}
    stack = [(0, 0)]
    backward = []
    while stack:
        q, r = stack[-1]
        if available[q, r]:
            e = available[q, r].pop()
            stack.append((t[e][q], e))
        else:
            backward.append(stack.pop())
    circuit = backward[::-1]
    assert circuit[0] == circuit[-1]
    return tuple(e for _, e in circuit[1:])


def run(t, out, word):
    path = [0]
    bits = []
    for e in word:
        q = path[-1]
        bits.append(str(out[e][q]))
        path.append(t[e][q])
    return path, "".join(bits)


def check_twice(t, out, word):
    k = len(t[0])
    path, bits = run(t, out, word)
    assert len(word) == 4*k and path[0] == path[-1]
    cells = list(zip(path, word))
    assert len(set(cells)) == 2*k
    # Cyclic pairs use actual incoming cells, even for a competitor.
    assert len(set(zip(cells[-1:] + cells[:-1], cells))) == 4*k
    assert len(set(zip(cells, word[1:] + word[:1]))) == 4*k
    assert all(cells.count(c) == 2 for c in set(cells))
    return path, bits


def check_example():
    ref = ([1, 3, 0, 2], [3, 2, 0, 1])
    assert ref == (column(1, 0, [1, 1]), column(1, 1, [1, 0]))
    assert all(len(orbit(p, 0)) == 4 for p in ref)
    check_graph(ref)
    check_separation(ref, 1)
    alt = ([1, 2, 3, 0], [1, 2, 0, 3])
    low = ([0, 1, 0, 1],) * 2
    other = ([0, 1, 1, 0], [0, 1, 0, 1])
    word = tuple(map(int, "0000011110110101"))
    for t, out, expected, probe in (
        (ref, low, "01320120313120320", "011"),
        (alt, other, "01230120123330120", "010"),
    ):
        path, bits = check_twice(t, out, word)
        assert "".join(map(str, path)) == expected
        for pair in product(range(2), repeat=2):
            assert len({(out[pair[0]][q], out[pair[1]][t[pair[0]][q]]) for q in range(4)}) == 4
        assert bits == "0110010011110010"
        assert run(t, out, (1, 1, 1))[1] == probe
    print("Four-state witness and distinguishing probe passed.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_example()
    for d in (1, 2):
        cols = [[column(d, e, f) for f in product(range(2), repeat=4**d // 2)]
                for e in (0, 1)]
        for t in product(*cols):
            check_graph(t)
        print(f"d={d} all {len(cols[0])**2} feedback pairs passed.")
    for d in range(1, 5):
        t = tuple(full_cycle(d, e) for e in (0, 1))
        v, m = check_graph(t)
        check_separation(t, d)
        word = tour(t)
        check_twice(t, ([q % 2 for q in range(4**d)],) * 2, word)
        print(f"d={d} k={4**d} vertices={v} edges={m} steps={len(word)} passed.")


if __name__ == "__main__":
    main()
