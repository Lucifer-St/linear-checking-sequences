# The local eight-bit code

[Eight.lean](Eight.lean) verifies the finite calculation in the “Local code” paragraph of [the eight-position construction](../../source/eight.tex). Every ordinary eight-bit observation determines its phase and outgoing label uniquely. No such observation can occur at a special boundary in the twelve-zero test.

## What Lean checks

The block with neighboring labels $u,v$ and bit $e$ is the byte $32F(u)+16+8e+G(v)$, with the most significant bit first. For two blocks $L,R$ and $p$ intervening zeros, the window at offset $j$ is

$$
\left\lfloor\frac{L\,2^{8+p}+R}{2^{8+p-j}}\right\rfloor\bmod 256.
$$

`Eight.Ordinary` states the hypotheses on $u,v,w,a,b,j$ explicitly. The labels range from 0 to 5, with $v>0$. Each nonzero neighbor differs from $v$ by at most one. The two bits satisfy $ab=0$. A first bit of one requires $u>0$ and $v\in\{2,4\}$. A second bit of one requires $w\in\{2,4\}$.

| Test | Padding | Offsets | Windows with multiplicities |
|---|---:|---|---:|
| Ordinary | 0 | 0 through 7 | 896 |
| Special, with $v=a=b=0$ | 12 | 0 through 19 | 720 |

* `ordinary_entry` proves that every context satisfying the hypotheses occurs in the ordinary enumeration. `sizes` verifies the two totals. `count_words` gives 118 distinct ordinary bytes.
* `read_ordinary` recovers $(j,v)$ and gives a Hamming weight of at least two. `minimum_attained` exhibits the byte `00010001`. Thus any word with at most one set bit is excluded.
* `unique_pair` allows different neighbors and synchronization bits in the two contexts. Equal bytes force equal phases and equal outgoing labels.
* `read_special` returns the sentinel $(0,0)$ for all 720 special windows. `separated` proves that these windows are disjoint from the ordinary ones.

Lean builds its own decoding table from the enumeration. For a word $z$ it combines the proposed values $8j+v$ by bitwise OR in byte $z$ of a natural number. A collision could corrupt this table. The kernel checks the decoded answer against **every** original ordinary entry and every special window using `decide +kernel`. No table or computation from [the Python replay](../../checks/eight.py) is imported.

The proof covers the finite test with twelve inserted zeros. The manuscript explains why it suffices at the ends of physical gaps and proves the spacing of ones inside those gaps. Marker recognition, long-window synchronization, the full machine construction and its cost are outside this module. [Named carry rigidity](../carry/README.md) is a separate algebraic result.

## Offline replay

Use Python 3 and an installed Lean 4.36.0 distribution including `leanchecker`. From this directory run

```sh
python -B verify.py --lean /path/to/bin/lean
```

The script builds both modules in a fresh temporary directory with warnings treated as errors, audits ten declarations against `propext`, `Classical.choice` and `Quot.sound`, then replays both modules with `leanchecker`. The default run leaves `replay.log` unchanged. Add `--record` to save a successful run with source hashes.
