"""Generate finite sparse witnesses and compare every cell after blind decoding."""

from hashlib import sha256
import json

from decode import HUBS, P, Table, decode, palette, require


def cycles(perm):
    seen = set()
    for i in range(len(perm)):
        if i in seen:
            continue
        cycle = []
        while i not in seen:
            seen.add(i)
            cycle.append(i)
            i = perm[i]
        require(i == cycle[0], "not a permutation")
        yield cycle


def grid(m):
    points = [divmod(i, m) for i in range(m*m)]
    h = (m+1)//2
    R = [(a*h % m)*m + (5*a*h+2*b) % m for a, b in points]
    F = [((a+5*b)*h % m)*m + 2*b % m for a, b in points]
    original = R.copy()
    for axis, stride in enumerate((m, 1)):
        for parity in (0, 1):
            for i, point in enumerate(points):
                if point[axis] == m-1 or point[axis] % 2 != parity:
                    continue
                j = i + stride
                x = R[i]
                while x not in (i, j):
                    x = R[x]
                if x == i:
                    u, v = R.index(i), R.index(j)
                    R[u], R[v] = R[v], R[u]
    for u, v in zip(R, original):
        require(sum(abs(a-b) for a, b in zip(points[u], points[v])) <= 4, "bad splice")
    alpha = [R.index(i) for i in range(m*m)]
    require(len(list(cycles(alpha))) == 1, "splice failed")
    colors = []
    for i, (a, b) in enumerate(points):
        x, y = points[R[i]]
        z, w = points[F[i]]
        colors.append((2*x-a, y-x-2*(a+b), 2*b-w, 2*(w-z)+a+b))
    return alpha, F, colors


def emit(m, d, remainder):
    n, r = m*m, 1 + (m-1).bit_length()
    W = 7*d*(r+2)
    require(d >= 40 and 0 <= remainder < 3*d, "bad parameters")
    alpha, F, colors = grid(m)
    S = [alpha[x] for x in F]
    families = [list(cycles(F)), list(cycles(S))]
    marked = {c[r % len(c)] for family in families for c in family}
    pad = min(marked)
    gaps = [d + (3*d if i in marked else 0) + (remainder if i == pad else 0)
            for i in range(n)]
    k = sum(gaps)
    require(k == d*n + len(marked)*3*d + remainder and W < k, "bad size")

    # Lay out P_0 first, then rotate the linear order to start at s_0.
    labels = {c: i for i, c in enumerate(palette(m))}
    ring = bytearray()
    starts = [None]*n
    for i in next(cycles(alpha)):
        flag = 2 if i == pad else int(i in marked)
        bits = f"{labels[colors[i]]:013b}{flag:02b}"
        ring.extend(("1110" + "".join(b+"0" for b in bits)).encode("ascii"))
        starts[i] = len(ring)
        ring.extend(b"110" + b"0"*(gaps[i]-P-3))
    require(len(ring) == k, "counter length mismatch")
    ring = ring[P:] + ring[:P]
    starts = [s-P for s in starts]
    jumps = [-1]*k
    free = []
    for i in range(n):
        for j in range(d):
            if j in HUBS:
                jumps[starts[alpha[i]]+j] = (starts[F[i]]-P) % k
            else:
                q = starts[i]+j
                jumps[q] = q
                if j < d-1:
                    free.append(q)
    require(len(free) == (d-3)*n, "bad number of free cells")

    runs = []
    for j in (*HUBS, *(x for x in range(d) if x not in HUBS)):
        for test, family in enumerate(families):
            for c in family:
                runs.append((j, test, c))
    root = (starts[runs[0][2][0]]-W) % k
    word = bytearray(b"0"*(k+W))
    costs = dict(prefix=k+W, hub_steps=0, local_steps=0, connector_advances=0,
                 connector_windows=0, residual_windows=0)
    route = b"1" + b"0"*W
    first_boundary = None
    first_closing_code = None
    for ix, (j, test, c) in enumerate(runs):
        for t in range(len(c)+r):
            x = c[t % len(c)]
            before = len(word)
            if j in HUBS:
                word.extend(b"0"*(gaps[x]+j) + b"1")
                if ix == 0 and t == len(c)+r-1:
                    first_closing_code = len(word)
            else:
                word.extend(b"0"*j + b"1")
                if t and j == d-1 and gaps[x] == d and first_boundary is None:
                    first_boundary = len(word)
                word.extend(b"0"*(gaps[x]-j+P) + b"1")
            word.extend(b"0"*(P + test*gaps[F[x]]))
            costs["hub_steps" if j in HUBS else "local_steps"] += len(word)-before
        end = c[r % len(c)]
        advance = d + 2*j + test
        q = starts[end] + advance
        require(q < k and jumps[q] < 0 and advance < gaps[end]-P, "connector collision")
        word.extend(b"0"*advance + route)
        costs["connector_advances"] += advance
        costs["connector_windows"] += len(route)
        jumps[q] = (starts[runs[ix+1][2][0]] - W) % k if ix+1 < len(runs) else -2

    remaining = [x for x, target in enumerate(jumps) if target == -1]
    require(remaining and first_boundary is not None, "fixture lacks edge cases")
    jumps[jumps.index(-2)] = (remaining[0]-W) % k
    final = (root + 7) % k
    for q, successor in zip(remaining, remaining[1:]+[final]):
        jumps[q] = (successor-W) % k
        word.extend(route)
        costs["residual_windows"] += len(route)
    require(len(word) == sum(costs.values()), "cost ledger mismatch")
    require(len(runs)+len(remaining) == k-d*n, "routing count mismatch")
    table = Table(root, (list(range(1, k))+[0], jumps), (bytes(ring), b"0"*k))
    info = dict(m=m, n=n, d=d, k=k, r=r, W=W, u=remainder, marked=len(marked),
                ordinary=n-len(marked), colors=len(set(colors)), free_bits=len(free),
                cycles=[len(f) for f in families], connectors=len(runs), residual=len(remaining),
                length=len(word), costs=costs, long_bound=2*n+1+(k-d*n))
    return table, bytes(word), free, info, (first_boundary, first_closing_code, remaining[-1])


def simulate(table, word):
    """Literal letter-by-letter experiment. No step or routing shortcuts."""
    q = table.root
    result = bytearray(len(word))
    destinations, outputs = table.targets, table.outputs
    for i, symbol in enumerate(word):
        b = symbol - 48
        result[i] = outputs[b][q]
        q = destinations[b][q]
    return bytes(result), q


def compare(actual, recovered):
    k = len(actual.targets[0])
    require(recovered.root == 0, "incorrect root")
    for x in range(k):
        q = (x+actual.root) % k
        for b in (0, 1):
            require(recovered.targets[b][x] == (actual.targets[b][q]-actual.root) % k
                    and recovered.outputs[b][x] == actual.outputs[b][q], f"wrong cell {q},{b}")


def reject(k, word, response, reason):
    try:
        decode(k, word, response)
    except ValueError as error:
        require(str(error) == reason, f"unexpected failure: {error}")
        return reason
    raise AssertionError("decoder accepted the corrupted record")


def exercise(m, d, remainder):
    base, word, free, info, probes = emit(m, d, remainder)
    k = info["k"]
    info["word_sha256"] = sha256(word).hexdigest()
    info["cases"] = []
    for choice in ("self", "next", "alternating"):
        targets = base.targets[1].copy()
        for i, q in enumerate(free):
            targets[q] = q + int(choice == "next" or (choice == "alternating" and i % 2))
        table = Table(base.root, (base.targets[0], targets), base.outputs)
        long_count = sum(abs(q-target) > 1 for col in table.targets for q, target in enumerate(col))
        require(long_count <= info["long_bound"], "span budget exceeded")
        response, end = simulate(table, word)
        require(end == (table.root + 7) % k, "unexpected final state")
        recovered, stats = decode(k, word, response)
        compare(table, recovered)
        require(all(stats[key] == info[key] for key in ("connectors", "residual")), "coverage")
        require(stats["ordinary_last_self"] == info["ordinary"], "missing last-offset test")
        if choice == "next":
            require(stats["ordinary_penultimate_next"] == info["ordinary"], "missing next test")
        info["cases"].append(dict(choice=choice, checked_cells=2*k, long_cells=long_count,
                                  response_sha256=sha256(response).hexdigest(), **stats))
    require(len({case["response_sha256"] for case in info["cases"]}) == 3, "same response")

    boundary, closing, last = probes
    # A genuine pair of distinct rooted tables agrees on the truncated word.
    mutant_targets = table.targets[1].copy()
    mutant_targets[last] = (mutant_targets[last]+1) % k
    mutant = Table(table.root, (table.targets[0], mutant_targets), table.outputs)
    altered, end = simulate(mutant, word)
    prefix = len(word) - info["W"]
    require(end == (table.root+8) % k and word[prefix-1:] == b"1"+b"0"*info["W"],
            "wrong final test")
    require(memoryview(altered)[:prefix] == memoryview(response)[:prefix] and altered != response,
            "last-target mutation failed")
    info["equal_truncated_length"] = prefix
    del altered
    require(response[boundary:boundary+4] == b"0110", "missing edge witness")
    require(response[closing:closing+P] != b"0"*P, "missing closing code")
    changed = bytearray(response)
    changed[boundary+1] = ord("0")
    errors = [reject(k, word, bytes(changed), "missing local boundary marker")]
    # Substitute a valid but different last color at the first cycle's overlap.
    changed = bytearray(response)
    pos = response.find(b"1110", 0, k)
    while response[pos+4:pos+30] == response[closing+4:closing+30]:
        pos = response.find(b"1110", pos+1, k)
        require(pos >= 0, "missing distinct color")
    changed[closing:closing+P] = response[pos:pos+P]
    errors.append(reject(k, word, bytes(changed), "open walk did not close"))
    changed = bytearray(response)
    changed[-info["W"]:] = b"1"*info["W"]
    errors.append(reject(k, word, bytes(changed), "unknown routing window"))
    info["rejections"] = errors
    return info


if __name__ == "__main__":
    print(json.dumps([exercise(9, 40, 119), exercise(11, 73, 0)], indent=2))
