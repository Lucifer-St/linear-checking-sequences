"""Run from unique/global with python -B -m unittest -v core.test_affine."""
import unittest
from itertools import product
from random import Random

if __package__:
    from .affine import _rotation, build, decode, energy
else:
    from affine import _rotation, build, decode, energy


def _read_cycles(colors, perm):
    """Independent traversal. Require a permutation and exact coverage."""
    unseen = set(range(len(colors)))
    if sorted(perm) != list(range(len(colors))):
        raise AssertionError("bad permutation")
    words = []
    for start in range(len(colors)):
        if start in unseen:
            i, word = start, []
            while i in unseen:
                unseen.remove(i)
                word.append(colors[i])
                i = perm[i]
            if i != start:
                raise AssertionError("bad cycle")
            words.append(word)
    return words


def _scramble(words, rng):
    result = []
    for word in words:
        i = rng.randrange(len(word))
        result.append(word[i:] + word[:i])
    rng.shuffle(result)
    return result


def _label(points, beta):
    """Any distinct integral coordinates in alpha order, any beta."""
    colors = []
    for i, (a, b) in enumerate(points):
        u, v = points[i - 1]
        x, y = points[beta[i]]
        colors.append((2 * u - a, v - u - 2 * (a + b),
                       2 * b - y, 2 * (y - x) + a + b))
    return colors


def _reference(m):
    """Use pairs, modular equations and direct cycle walks, without a DSU."""
    half = {2 * x % m: x for x in range(m)}
    points = list(product(range(m), repeat=2))
    r = {(a, b): (half[a], half[(5 * a + 4 * b) % m]) for a, b in points}
    f = {(a, b): (half[(a + 5 * b) % m], 2 * b % m) for a, b in points}
    for axis, parity in product(range(2), repeat=2):
        for x in points:
            if x[axis] % 2 != parity or x[axis] == m - 1:
                continue
            y = (x[0] + 1, x[1]) if axis == 0 else (x[0], x[1] + 1)
            z = r[x]
            while z not in (x, y):
                z = r[z]
            if z == x:
                r = {s: y if t == x else x if t == y else t for s, t in r.items()}
    alpha = {y: x for x, y in r.items()}
    order = [(0, 0)]
    while alpha[order[-1]] != order[0]:
        order.append(alpha[order[-1]])
    if len(order) != m * m:
        raise AssertionError("failed to join the grid")
    beta = [order.index(f[x]) for x in order]
    return _label(order, beta), beta


def _window_count(words, r):
    # Count across the whole family. Short cycles wrap as often as needed.
    return len({tuple(word[(i + j) % len(word)] for j in range(r))
                for word in words for i in range(len(word))})


class AffineTests(unittest.TestCase):
    def test_reference(self):
        for m in range(3, 18, 2):
            with self.subTest(m=m):
                self.assertEqual(build(m), _reference(m))
        for m in (-3, 0, 1, 2, 4, 8, 3.0):
            with self.assertRaises(ValueError):
                build(m)

    def test_directed_rotation(self):
        for n in range(1, 11):
            for w in product(range(2), repeat=n):
                self.assertEqual(_rotation(w), min(w[i:] + w[:i] for i in range(n)))

    def test_grid_certificates(self):
        for m in [*range(3, 34, 2), 45, 63, 65, 81, 127, 255]:
            with self.subTest(m=m):
                colors, beta = build(m)
                n = m * m
                self.assertEqual(len(colors), n)
                sigma = [(i + 1) % n for i in beta]
                rng = Random(m)
                bw = _scramble(_read_cycles(colors, beta), rng)
                sw = _scramble(_read_cycles(colors, sigma), rng)
                r = 1 + (m - 1).bit_length()
                for family in ([colors], bw, sw):
                    self.assertEqual(_window_count(family, r), n)
                self.assertEqual(energy(colors, bw, sw), 0)
                self.assertEqual(decode(colors, bw, sw), beta)

    def test_decoder_without_grid(self):
        # Non-square size, negative coordinates, a large translation, arbitrary
        # permutations and a new choice of named starting point.
        rng = Random(816)
        for n in (1, 2, 7, 23, 100):
            points = [(i - 300, rng.randrange(-1000, 1000) + 2**80) for i in range(n)]
            rng.shuffle(points)
            beta = list(range(n))
            rng.shuffle(beta)
            colors = _label(points, beta)
            bw = _scramble(_read_cycles(colors, beta), rng)
            sw = _scramble(_read_cycles(colors, [(i + 1) % n for i in beta]), rng)
            j = rng.randrange(n)
            renamed = [(i - j) % n for i in beta[j:] + beta[:j]]
            self.assertEqual(decode(colors[j:] + colors[:j], bw, sw), renamed)

    def test_reject_malformed_certificates(self):
        z = [(0, 0, 0, 0)]
        w = [(0, 0, 1, 0)]
        self.assertEqual(energy(w, [w], [w]), 2)
        with self.assertRaisesRegex(ValueError, "nonzero energy"):
            decode(w, [w], [w])
        w = [(0, 0, 0, 1)]
        with self.assertRaisesRegex(ValueError, "nonintegral"):
            decode(w, [w], [w])
        with self.assertRaisesRegex(ValueError, "coordinates"):
            decode(z * 2, [z, z], [z * 2])
        for args in ((z, [z], []), (z, [z, z], [z]), (z, [z], [[]]), ([], [], [])):
            with self.assertRaises(ValueError):
                decode(*args)

    def test_energy_alone_is_insufficient(self):
        # Each splice changes just one family, without changing its energy.
        # The final directed multiset checks must reject both.
        for family, j in ((0, 3), (1, 2)):
            colors, beta = build(3)
            sigma = [(i + 1) % 9 for i in beta]
            p = (beta, sigma)[family]
            p[0], p[j] = p[j], p[0]
            bw, sw = _read_cycles(colors, beta), _read_cycles(colors, sigma)
            self.assertEqual(energy(colors, bw, sw), 0)
            with self.assertRaisesRegex(ValueError, "directed cycle words"):
                decode(colors, bw, sw)


if __name__ == "__main__":
    unittest.main()
