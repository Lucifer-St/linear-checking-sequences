"""Independent finite checks for named permutations and rooted Mealy tables."""

from itertools import permutations, product
from math import factorial


def cycle_words(colours, perm):
    """Keep multiplicity and direction. Only rotations and cycle order are free."""
    seen = set()
    words = []
    for i in range(len(perm)):
        if i in seen:
            continue
        word = ""
        while i not in seen:
            seen.add(i)
            word += colours[i]
            i = perm[i]
        words.append(min(word[j:] + word[:j] for j in range(len(word))))
    return tuple(sorted(words))


def affine_colours(points, beta):
    """Names run in alpha order, so R(i) = i-1 and F(i) = beta(i)."""
    palette = {}
    for i, (a, b) in enumerate(points):
        ar, br = points[i - 1]
        af, bf = points[beta[i]]
        colour = (2 * ar - a, br - ar - 2 * (a + b),
                  2 * b - bf, 2 * (bf - af) + a + b)
        if colour not in palette:
            palette[colour] = chr(65 + len(palette))
        yield palette[colour], colour


def grid_three():
    """Build the 3 by 3 grid using direct orbits to decide each output swap."""
    grid = list(product(range(3), repeat=2))
    r = {(a, b): (2 * a % 3, (10 * a + 2 * b) % 3) for a, b in grid}
    f = {(a, b): ((2 * a + 10 * b) % 3, 2 * b % 3) for a, b in grid}

    def orbit(start, mapping):
        result = [start]
        while mapping[result[-1]] != start:
            result.append(mapping[result[-1]])
        return result

    for axis in (0, 1):
        for parity in (0, 1):
            for x in grid:
                if x[axis] != parity:
                    continue
                y = list(x)
                y[axis] += 1
                y = tuple(y)
                if y not in orbit(x, r):
                    swap = {x: y, y: x}
                    r = {p: swap.get(q, q) for p, q in r.items()}
    points = orbit((0, 0), {y: x for x, y in r.items()})
    assert len(points) == 9
    return points, tuple(points.index(f[x]) for x in points)


def check_readings(points, beta, expected, counts):
    n = len(points)
    assert len(set(points)) == n and sorted(beta) == list(range(n))
    data = list(affine_colours(points, beta))
    colours = "".join(label for label, colour in data)

    def alpha_after(p):
        return tuple((i + 1) % n for i in p)

    b = cycle_words(colours, beta)
    s = cycle_words(colours, alpha_after(beta))
    assert (colours, b, s) == expected
    print(f"n={n}  alpha={colours}  beta={b}  S={s}")
    print("palette", dict(data))
    count_b = count_s = count_both = 0
    for total, p in enumerate(permutations(range(n)), 1):
        has_b = cycle_words(colours, p) == b
        has_s = cycle_words(colours, alpha_after(p)) == s
        count_b += has_b
        count_s += has_s
        if has_b and has_s:
            count_both += 1
            assert p == beta
    assert total == factorial(n)
    assert (count_b, count_s, count_both) == counts
    print(f"{total} permutations  beta={count_b}  S={count_s}  both={count_both}")


def check_columns(k):
    """Two full tables agree on three runs, but differ on a shorter input."""
    def cycle(order):
        return dict(zip(order, order[1:] + order[:1]))

    normal = cycle(list(range(k)))
    changed = cycle([0, 2, 1, *range(3, k)])

    def run(one, word):
        state = 0
        output = []
        for bit in word:
            output.append("1" if state == k - 1 else "0")
            state = (normal if bit == "0" else one)[state]
        return "".join(output), state

    sample = "0" * k + "1" * k + "0" * k
    expected = ("0" * (k - 1) + "1") * 3
    assert run(normal, sample) == run(changed, sample) == (expected, 0)
    witness = "1" + "0" * (k - 2)
    assert run(normal, witness)[0][-1] == "0"
    assert run(changed, witness)[0][-1] == "1"


def check_segments():
    """Swapping whole private segments can amount to renaming the root."""
    inputs, outputs = "001001001", "000001110"

    def canonical(path):
        table = {}
        assert len(path) == len(inputs) + 1
        for state, bit, out, target in zip(path, inputs, outputs, path[1:]):
            action = out, target
            assert table.setdefault((state, bit), action) == action
        assert set(table) == set(product("012", "01"))
        names = {q: i for i, q in enumerate(dict.fromkeys(path))}
        return tuple(names[q] for q in path)

    original = "0001112222"
    swapped = original[3:6] + original[:3] + original[6:]
    switched = "0101012222"
    assert canonical(original) == canonical(swapped)
    assert canonical(original) != canonical(switched)
    print("private segments  whole swap: isomorphic  copy switch: distinct")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    assert cycle_words("ABCABC", (1, 2, 0, 4, 5, 3)) == ("ABC", "ABC")
    assert cycle_words("ABC", (2, 0, 1)) == ("ACB",)
    check_readings(
        [(2, 0), (0, 0), (0, 5), (1, 0), (1, 5), (2, 5), (3, 5)],
        (4, 2, 5, 0, 1, 6, 3),
        ("AABCDBD", ("ABBDCAD",), ("AB", "AC", "BDD")),
        (8, 8, 1),
    )
    check_readings(
        *grid_three(),
        ("ABCDEFGHI", ("A", "BGCEFH", "DI"), ("ABHCFIEGD",)),
        (1, 1, 1),
    )
    for size in range(4, 129):
        check_columns(size)
    print("two columns  k=4..128  matched samples and distinguished tables")
    check_segments()
