# Small independent checks

Run `python -B tiny.py` in this directory with Python 3.9 or later. The script uses
only the standard library and writes its results to the terminal. It streams
one candidate permutation at a time.

## A seven-point instance with repeated colours

Name the points in the order of the known cycle $\alpha(i)=i+1\pmod 7$.
The last column lists the images of the reference permutation.

| $i$ | $(a_i,b_i)$ | Colour | $\beta(i)$ |
|---:|---:|:---:|---:|
| 0 | (2,0) | A | 4 |
| 1 | (0,0) | A | 2 |
| 2 | (0,5) | B | 5 |
| 3 | (1,0) | C | 0 |
| 4 | (1,5) | D | 1 |
| 5 | (2,5) | B | 6 |
| 6 | (3,5) | D | 3 |

For $r=i-1\pmod 7$ and $f=\beta(i)$ the integer colour is

$$
(U,V,D,T)_i=(2a_r-a_i,\ b_r-a_r-2(a_i+b_i),\,
             2b_i-b_f,\ 2(b_f-a_f)+a_i+b_i).
$$

The letters A, B, C and D stand respectively for $(4,-2,-5,10)$,
$(0,-10,5,11)$, $(-1,3,0,-3)$ and $(1,-13,10,6)$.
The named colour sequence is `AABCDBD`. The directed cycle words for
$\beta$ and $S=\alpha\circ\beta$ are respectively
$\{\mathtt{ABBDCAD}\}$ and $\{\mathtt{AB},\mathtt{AC},\mathtt{BDD}\}$.

The check freezes the colours, then tests **every** permutation $p$ of the
names by reading the words of $p$ and $\alpha\circ p$. It never tests affine
equations on a candidate. Each word is rotated to its lexicographically
least rotation. Sorting the list of words preserves multiplicities and
retains direction.

| Instance | Permutations | Match $\beta$ | Match $S$ | Match both |
|---|---:|---:|---:|---:|
| Seven points | 5,040 | 8 | 8 | 1 |
| Grid with $m=3$ | 362,880 | 1 | 1 | 1 |

Each of the first two match counts includes the simultaneous match.
For seven points the individual counts also follow by hand. Assign the
two names of each of A, B and D to its two occurrences independently.
Each word has distinct rotations and the words in each family are
pairwise distinct, so the $2^3$ assignments give different permutations.
For $S$ recover $p$ by applying $\alpha^{-1}$ to the images.

One can also check the intersection by hand. In `ABBDCAD`, choose the
names of the first A, B and D from $(0,1)$, $(2,5)$ and $(4,6)$,
respectively. In lexicographic order of these triples, the sorted cycle
lengths of $\alpha\circ p$ are

$$
(1,1,5),\ (7),\ (1,3,3),\ (7),\ (1,1,1,2,2),\ (2,2,3),\ (1,1,5),\ (7).
$$

Only the sixth triple $(1,2,6)$ gives the required lengths. Its cycle
$(1,2,5,6,3,0,4)$ for $p$ gives exactly the three required words for $S$.

For the grid, the script computes the two initial linear maps modulo 3,
then joins cycles of $R$ by swapping adjacent output values. It scans
the first coordinate before the second, even lower endpoints before odd,
and points in lexicographic order within a batch. It tests membership in a
cycle by following the current orbit. Naming starts at $(0,0)$ and follows
$R^{-1}$. All nine colours are distinct. The resulting image list is
$(0,6,4,8,5,7,2,1,3)$, with words `A`, `BGCEFH`, `DI` for $\beta$ and
`ABHCFIEGD` for $S$. Either family therefore suffices in this grid.

## Two full tables with a common trace

For $k\ge4$ start at 0 and emit 1 exactly at source $k-1$ on either input.
Initially both input columns follow the cycle $(0,1,\ldots,k-1)$.
In the second table change only the 1-column to
$(0,2,1,3,\ldots,k-1)$. On $0^k1^k0^k$ each run returns to 0 and emits
$0^{k-1}1$. Both tables use every 0-cell twice and every 1-cell once.
Even the first run requires $k$ distinct sources. A repeat before its
end would force an earlier 1 by determinism on input 0.

On $10^{k-2}$ the final output is 0 for the first table and 1 for the
second, since the leading 1 sends the root to 1 and 2 respectively.
This separates their rooted behaviours for every $k\ge4$.
The script replays both inputs for $4\le k\le128$.

## A swap that renames the root

Use the binary input `001001001` and output `000001110`. Each path below
includes the terminal state. The three source segments have length three.
Their last cells are used once and their internal cells are used twice.

| Operation | Path |
|---|---|
| Original | `0001112222` |
| Swap the first two source segments and reconnect | `1110002222` |
| Switch copies on each internal 0 in those segments | `0101012222` |

The first two segments of the original have identical input `001` and
internal output `00`. After a whole swap, exchanging names 0 and 1
restores the entire rooted table. The copy switch changes whether the
first two sources coincide. The script checks determinism and full
coverage for all three paths. With the input and output fixed, a path
normalised by first appearance determines the entire table here because
every cell is used.
