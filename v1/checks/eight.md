# Eight-bit code and exact reconstruction

Run `python -B eight.py` from this directory with Python 3.9 or later,
without `-O`. This standalone program uses the standard library and
streams responses in the prescribed order. It writes no trace files.

## Exhaustive local checks

Let $d=8$. Each block carries the eight bits
$C(u,v,a)=[P(u)]_3\,1a\,[Q(v)]_3$, with three-bit fields in decreasing
order of significance. The arrays, starting at index zero, are

$$
P=(0,3,2,1,4,7), \qquad Q=(0,1,3,6,4,5).
$$

The inputs of block $i$ are $(L_{i-1},L_i,e_i)$. Adjacent positive
labels differ by at most one. A bit $e_i=1$ requires $L_{i-1}>0$ and
$L_i\in\{2,4\}$. Adjacent bits cannot both be one.

* The program enumerates all legal pairs $C(u,v,a)C(v,w',b)$ with
  $v>0$, the labels ranging from 0 to 5 and both bits binary.
  There are 112 pairs. The **896** length-eight windows starting at
  $0\le j<8$ give **118** distinct words. Each identifies $(j,v)$ and
  has at least two ones.
* For $v=0$ both adjacent bits are zero. The 36 pairs with twelve
  intervening zeros give **720** windows at offsets $0,\ldots,19$.
  None occurs in the ordinary dictionary. These twelve zeros cover
  both ends of any gap. A window internal to a gap has at most one one.
* A gap begins with $0^{13}1\,0^{32}1$. The marker $1\,0^{32}1$
  starts at offset $21-j$ from phase $j$ of the preceding block.
  After the header come the long-gap bit and the two block addresses
  in physical order, each with two $w$-bit coordinates. The groups
  for zero and one are $0^{12}1\,0^{13}$ and $0^{13}1\,0^{12}$.
  A long gap has an additional final zero. The test covers all
  neighbouring group pairs and both tails. It also checks the complete
  set of marker locations on each actual counter.

Write $t=\lceil\log_2 n\rceil$ for $n$ blocks. Form an order-$t$ binary
de Bruijn cycle by concatenating the Lyndon words of lengths dividing $t$
in lexicographic order. Expand each bit $x$ to $010x00$. Take successive
bits of this expansion at eligible indices, truncate, and set the first
and last eligible bits to zero. All other indices carry zero.
The decoder re-extracts these bits in physical order using the marker
for block $(0,0)$ as origin. As a separate check of the truncation seam,
the script uses $t=10$ and 762 through 767 eligible slots. For each of
these six lengths all cyclic windows of $30(t+2)$ bits are distinct.

## Finite parameters and placement

The script fixes **$J=8$** for the small examples in place of the growing
threshold of the asymptotic proof. It chooses $m$ first and calculates
the resulting $k$ from the gaps. It uses the window sizes

$$
w=\lceil\log_2 m\rceil,\quad g=47+26(1+4w),\quad
W=(30(t+2)(J+2)+5)d+4(g+1),\quad W_s=2g+d+2.
$$

Put $s=dm$. Retain the rows $B$ with $\gcd(dB+1,s)=1$.
Start from $R_0(A,B)=(A,B+4A\bmod m)$ and skip deleted rows.
Rotate by one place the images of the lexicographic minima of the
remaining cycles to obtain $R$. Order blocks by $\alpha=R^{-1}$ from
$(0,0)$. The main jump $\beta$ keeps $B$ and adds $dB+1$ to $dA+j$
modulo $s$. It emits the carry. Write $S=\alpha\beta$.

Mark each changed edge and each boundary in a column satisfying
$J\min(4A\bmod m,-4A\bmod m)<m$. For the lexicographic minimum of each
$S$ or $\beta$ cycle, mark the preceding boundary, its own boundary
and the next $r=\lfloor(d-1+W)/(d+g)\rfloor+1$ boundaries. This compact
choice ensures $j+W<r(d+g)$ and leaves a gap in the next block for a
connecting jump. The indicated extra boundaries form the first available
contiguous interval of that size. Assign the longer gaps to the first
indicated number of marks. Marked boundaries have label zero. All other
labels are $1+h$ for $h=\lfloor(B+4A)/m\rfloor$ at the destination.

| $m$ | Rows | $S$ cycles | Blocks | Ordinary | Extra | Long gaps | Eligible | Ones in $e$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 2 | 6 | 0 | 0 | 0 | 0 | 0 |
| 5 | 4 | 2 | 20 | 0 | 0 | 6 | 0 | 0 |
| 11 | 10 | 6 | 110 | 33 | 0 | 8 | 12 | 2 |
| 17 | 16 | 8 | 272 | 86 | 5 | 9 | 38 | 6 |
| 19 | 18 | 8 | 342 | 120 | 3 | 17 | 54 | 9 |
| 29 | 28 | 16 | 812 | 376 | 2 | 12 | 174 | 33 |

## Decoding and replay

The decoder receives $m$, $k$, the ordinary dictionary and the response
bits grouped by public input cuts. The first $k+W$ zeros identify the
counter rooted at zero. An exact prefix index verifies distinctness at
all $k$ starts, including the cases $W>k$. The scan tests all three
advance lengths $d,d+g,d+g+1$ at every physical position. Each main
position admits exactly its intended length. Gap positions admit none.

For a connection that must end at $z$ inside a gap immediately following
a block whose predecessor also has a gap, jump to $z-W_s$ and read $W_s$
zeros. These bits contain the full preceding gap. The decoder locates
a complete header and its unique payload, subtracts the offset and checks
the whole response. Other connections jump to $z-W$ and use a full
counter window. The table counts the two kinds of checks after jumps.
The initial counter test and the closing checks of tours are separate.

| $m$ | $k$ | $W$ | $W_s$ | Short checks | Full checks | Steps |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1,734 | 13,168 | 572 | 1,682 | 4 | 1,098,542 |
| 5 | 7,866 | 18,384 | 780 | 7,700 | 6 | 6,324,481 |
| 11 | 38,541 | 23,600 | 988 | 34,222 | 3,439 | 115,763,520 |
| 17 | 112,483 | 28,816 | 1,196 | 102,574 | 7,733 | 347,361,056 |
| 19 | 134,399 | 28,816 | 1,196 | 123,335 | 8,328 | 389,614,330 |
| 29 | 265,056 | 31,216 | 1,196 | 241,319 | 17,241 | 830,876,385 |

Each tour closes at its identified start. On the $S$ tours each special
tag, comprising the two addresses and the phase, occurs once globally.
The final tag of every tour leads to its representative. Row words have
distinct weights coprime to $s$. The solver uses exact integer arithmetic
and checks all cyclic fixed points. For $y=\alpha x$ it recovers $a_y$
from $\lambda_y a_x-U_y$. On $S$ it uses
$\lambda_{Sx}c_{Sx}=V_{Sx}-T_x-c_x$, with $T_x$ equal to $2s$ times
the observed bit. The row value $b$ counts the ones in that row.
Before matching the lists the script verifies

$$
\sum_\alpha [2a^2+2(a+U)V/\lambda]
+\sum_\beta [2b^2-2bT]
+\sum_S [c^2+(c+T)^2-2Uc]=0.
$$

Then $\lambda_y b_y=b_x-a_x-\lambda_y a_y-V_y$ gives $b$ by name.
Division of $a+2b$ by $2s$ yields the bit and new first coordinate,
with the row unchanged. All six reconstructed rooted tables agree with
their references. Replay checks every response bit, the terminal state,
two visits per main 1-transition and one per gap 1-transition. The runs
cover all 40 ordinary phase and carry pairs. These finite examples test
the construction and inverse. The asymptotic and universal statements
require the arguments in the paper.
