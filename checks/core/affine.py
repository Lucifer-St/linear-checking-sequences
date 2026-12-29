"""Three directed families of coloured cycles. Alpha is the named +1 cycle.

build(m) returns (colours, beta). To decode, supply the colours in alpha
order and two lists of cyclic colour words, for beta and alpha after beta.
Neither the order of the words nor their starting positions are significant.
The direction of every word is significant.
"""
from collections import Counter
from fractions import Fraction


def build(m):
    """Use (0,0) as name zero. Grid edges run along a, then b, even first."""
    if type(m) is not int or m < 3 or m % 2 == 0:
        raise ValueError("m must be odd and at least 3")
    n = m * m
    half = (m + 1) // 2
    grid = [divmod(i, m) for i in range(n)]
    r = [(a * half % m) * m + (5 * a * half + 2 * b) % m for a, b in grid]
    f = [((a + 5 * b) * half % m) * m + 2 * b % m for a, b in grid]

    # Each component is one current cycle of r. A swap joining two
    # components can never split a cycle.
    parent = list(range(n))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    alpha = [None] * n
    for i, j in enumerate(r):
        alpha[j] = i
        parent[root(i)] = root(j)
    for axis, step in enumerate((m, 1)):
        for parity in range(2):
            for i, point in enumerate(grid):
                if point[axis] == m - 1 or point[axis] % 2 != parity:
                    continue
                j = i + step
                left, right = root(i), root(j)
                if left != right:
                    # Left-compose r by (i j), so only the two preimages
                    # of the selected output values change their targets.
                    r[alpha[i]], r[alpha[j]] = j, i
                    alpha[i], alpha[j] = alpha[j], alpha[i]
                    parent[left] = right

    index = [None] * n
    colors, targets = [], []
    i = 0
    for name in range(n):
        if index[i] is not None:
            raise ArithmeticError("alpha closed early")
        index[i] = name
        a, b = grid[i]
        c = -a - b
        ar, br = grid[r[i]]
        af, bf = grid[f[i]]
        colors.append((2 * ar - a, br - ar + 2 * c,
                       2 * b - bf, 2 * (bf - af) - c))
        targets.append(f[i])
        i = alpha[i]
    return colors, [index[t] for t in targets]


def cycle_words(colors, perm):
    """Read one colour per vertex, following each cycle in its given direction."""
    n = len(colors)
    if len(perm) != n or set(perm) != set(range(n)):
        raise ValueError("not a permutation")
    seen = bytearray(n)
    words = []
    for i in range(n):
        if seen[i]:
            continue
        word = []
        while not seen[i]:
            word.append(colors[i])
            seen[i] = 1
            i = perm[i]
        words.append(word)
    return words


def _solve(p, offsets, *, backward=False):
    """Solve z[i+1] = p*z[i] + offsets[i] around an integral cycle.

    With backward=True solve z[i] = p*z[i+1] + offsets[i] instead.
    Here |p| >= 2. The maximum absolute coordinate is at most max|offset|.
    Compose until this bound divided by |p|^k is strictly below 1/2.
    Rounding then gives the sole possible integer start. Verify full closure.
    """
    steps = offsets[::-1] if backward else offsets
    bound = max(map(abs, steps))
    power, delta, k = 1, 0, 0
    while abs(power) <= 2 * bound:
        delta = p * delta + steps[k % len(steps)]
        power *= p
        k += 1
    start = (power - 2 * delta) // (2 * power)
    values = [start]
    for shift in steps:
        z = p * values[-1] + shift
        if abs(z) > bound:
            raise ValueError("nonintegral cycle")
        values.append(z)
    if values.pop() != start:
        raise ValueError("nonintegral cycle")
    if backward:
        values[1:] = values[:0:-1]
    return values


def _read_word(word):
    word = [tuple(color) for color in word]
    if not word or any(len(t) != 4 or any(type(v) is not int for v in t)
                       for t in word):
        raise ValueError("expected a nonempty word of integer quadruples")
    return word


def _measure(colors, beta_words, s_words):
    """Compute 4 times the energy entirely from the three separate projections."""
    counts = Counter(colors)
    for family in (beta_words, s_words):
        if Counter(t for word in family for t in word) != counts:
            raise ValueError("different colour multiplicities")
    n = len(colors)
    a = _solve(2, [-colors[(i + 1) % n][0] for i in range(n)])
    total = 4 * sum(2 * x * x + 2 * x * colors[(i + 1) % n][1]
                    for i, x in enumerate(a))
    for word in beta_words:
        b = _solve(2, [-t[2] for t in word])
        total += 4 * sum(2 * x * x - b[(i + 1) % len(word)] * word[i][3]
                         for i, x in enumerate(b))
    for word in s_words:
        shifts = [2 * word[(i + 1) % len(word)][1] - t[3]
                  for i, t in enumerate(word)]
        c = _solve(-4, shifts, backward=True)
        total += sum(4 * x * x + (x + t) ** 2 + 4 * (s - 2 * u) * x
                     for x, (u, _, s, t) in zip(c, word))
    return a, Fraction(total, 4)


def energy(colors, beta_words, s_words):
    """Exact projected energy for integral cycle data, before any matching."""
    return _measure(_read_word(colors), list(map(_read_word, beta_words)),
                    list(map(_read_word, s_words)))[1]


def _rotation(word):
    """Lexicographically least directed rotation, including periodic words."""
    n = len(word)
    doubled = word + word
    i, j = 0, 1
    while i < n and j < n:
        k = 0
        while k < n and doubled[i + k] == doubled[j + k]:
            k += 1
        if k == n:
            break
        # All starts through the first mismatch on the losing side
        # are beaten by the corresponding shifts on the winning side.
        if doubled[i + k] > doubled[j + k]:
            i += k + 1
            if i == j:
                i += 1
        else:
            j += k + 1
            if i == j:
                j += 1
    first = min(i, j)
    return tuple(doubled[first:first + n])


def decode(colors, beta_words, s_words):
    """Recover beta from a zero-energy certificate. No grid or m is supplied.

    This is a decoder for the integral, distinct-coordinate construction.
    ValueError means its certificate failed, not that general matching is
    impossible for the supplied three words.
    """
    colors = _read_word(colors)
    beta_words = list(map(_read_word, beta_words))
    s_words = list(map(_read_word, s_words))
    a, value = _measure(colors, beta_words, s_words)
    if value:
        raise ValueError("nonzero energy")
    n = len(colors)
    # Zero energy forces c = -a-b and b-a = V_next + 2*(a_next+b_next).
    shifts = [a[i] + 2 * a[(i + 1) % n] + colors[(i + 1) % n][1]
              for i in range(n)]
    b = _solve(2, shifts, backward=True)
    names = {(x, y): i for i, (x, y) in enumerate(zip(a, b))}
    if len(names) != n:
        raise ValueError("coordinates do not identify names")
    beta = []
    for i, (_, _, s, t) in enumerate(colors):
        c = -a[i] - b[i]
        y = 2 * b[i] - s
        x = y - (c + t) // 2
        if (c + t) % 2 or (x, y) not in names:
            raise ValueError("missing target")
        beta.append(names[x, y])
    sigma = [(j + 1) % n for j in beta]
    for perm, family in ((beta, beta_words), (sigma, s_words)):
        actual = cycle_words(colors, perm)
        if Counter(map(_rotation, actual)) != Counter(map(_rotation, family)):
            raise ValueError("directed cycle words disagree")
    return beta
