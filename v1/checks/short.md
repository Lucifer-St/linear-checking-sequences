# Inverting the ten-bit construction

Run `python -B short.py` from this directory with Python 3.9 or later and
assertions enabled. The program uses only the standard library. It generates
the binary experiment and decodes its responses one input segment at a time.
The largest example has over a billion steps, so the program keeps the
segment lengths and streams the bits.

## Construction and code checks

For a positive odd $m$, set $d=10$, $s=dm$. Retain $0\le B<m$ when
$\gcd(dB+1,s)=1$.
The number of blocks $n$ is $m$ times the number of retained rows. Write
$w=\lceil\log_2 m\rceil$, $t=\lceil\log_2 n\rceil$ and

$$
g=47+26(1+4w), \qquad W=(3t+4)(d+g+1).
$$

Start with $R_0(A,B)=(A,B+4A\bmod m)$, iterating past deleted rows.
Rotate the images of the lexicographically first points of the remaining
cycles by one place to form $R$. Order blocks by $\alpha=R^{-1}$ starting
at $(0,0)$. A main position $x=(A,B,j)$ has coordinates
$a_x=2(dA+j)$, $b_x=dB+1$, $c_x=-a_x-b_x$. The map $\beta$ keeps $B$
and adds $b_x$ to $dA+j$ modulo $s$. The output bit records the carry,
and $T_x$ is $2s$ times that bit.

Physical block $i$ carries the label for the edge from $Rx$ to $x$ in
the physical order, where $Rx$ lies in block $i$ and $x$ in block $i+1$.
The label is zero on a special block. Otherwise it is $1+h$ with
$h=\lfloor(B+4A)/m\rfloor$ evaluated at $x$. With three-bit fields
written most significant bit first, the block starts with

$$
 C(L_{i-1},L_i,e_i)=f(L_{i-1})\,0\,e_i\,0\,1\,g_0(L_i),\qquad
 f=(0,2,3,1,5,4),\quad g_0=(0,6,7,5,1,4).
$$

The bits $e_i$ are the first $n$ bits of the order-$t$ binary de Bruijn
cycle formed by concatenating the binary Lyndon words of lengths dividing
$t$ in lexicographic order. The script checks the full cycle and then
extracts the bits again from the reconstructed counter. For the truncated
cycle it tests the distinctness of the $n$ cyclic windows of length $3t$
directly, including any wraps. The one-block example uses a single zero
and empty coordinate fields as an additional boundary test.

* For ordinary blocks, the script takes every length-ten window starting
  at offset $0\le j<10$ of $C(u,v,a)C(v,w',b)$, with $u,w'$ in $0,\ldots,5$,
  $v$ in $1,\ldots,5$ and $a,b$ binary. The **7,200** choices yield **220**
  distinct words. Each word determines $(v,j)$ and contains at least two ones.
* For $v=0$, inserting twelve zeros between the blocks gives **144** pairs
  and **3,168** windows at offsets $0,\ldots,21$. None occurs in the
  ordinary dictionary. Both ends of each real gap have at least twelve
  zeros, and a length-ten window inside a gap contains at most one one.
* A gap starts with $0^{13}1\,0^{32}1$. The marker $1\,0^{32}1$ starts
  at offset $23-j$ from a special main position. The payload stores the
  length flag followed by the two block addresses, first $Rx$ and then
  $x$. Each coordinate occupies $w$ bits. Zero and one use the groups
  $0^{12}1\,0^{13}$ and $0^{13}1\,0^{12}$ respectively. A set flag appends
  one zero. The script checks both tail lengths and all adjacent group
  pairs, then scans every physical start in each generated counter.

## The inverse

The decoder receives $m$, the state count $k$, the ordinary dictionary
and the output segments with their public input cuts. It receives no
addresses of tour representatives, permutation tables or list of special
blocks. Physical addresses start at the root. The response to $0^{k+W}$
determines the whole counter. An injective prefix index speeds up lookups,
and each lookup compares all $W$ bits. At every physical address the
decoder tries lengths $d,d+g,d+g+1$ against the dictionary extracted from
this counter. Exactly one length matches at each main position and none
matches inside a gap.

For $y=\alpha x$, the edge read from $x$ supplies the data of $y$. Set
$\lambda_y=1$ for ordinary edges and $2$ for special ones. The decoder
uses $(U_y,V_y)=(0,-sh-4j)$ on an ordinary edge. Both addresses in a
special gap and the phase give the general formulas

$$
 U_y=\lambda_y a_{Ry}-a_y,\qquad
 V_y=b_{Ry}-a_{Ry}+\lambda_y c_y.
$$

Every altered edge is special. For every cycle of $S=\alpha\beta$,
the block immediately preceding its representative in the physical
order is also special. Thus the final step of the tour emits a tag
consisting of two absolute addresses and $j$. The script checks that this
tag leads back to the representative, that every special tag appears
exactly once across the tours and that each tour closes at the address
specified by its $W$-bit response. A unique tag rules out a proper period
or a common cyclic phase with another tour. Each row word has length $s$
and a number of ones coprime to $s$. These counts exhaust the distinct
row values $b$.

The solver composes each cyclic list of affine equations, solves for its
fixed point and propagates once with exact integer divisions. On the
named cycles it uses $a_{\alpha x}=\lambda_{\alpha x}a_x-U_{\alpha x}$.
On the $S$ tours it uses $\lambda_{Sx}c_{Sx}=V_{Sx}-T_x-c_x$.
Each cycle contains a factor of two. Before aligning tours the script
checks

$$
 E=\sum_\alpha\left[2a^2+\frac{2(a+U)V}{\lambda}\right]
    +\sum_\beta [2b^2-2bT]
    +\sum_S [c^2+(c+T)^2-2Uc]=0.
$$

In the last sum, $U$ comes from the preceding step and $T$ from the
current one. With $y=\alpha x$ the inverse now solves
$\lambda_y b_y=b_x-a_x-\lambda_y a_y-V_y$ on the named cycles.
The resulting pairs $(a,b)$ must exhaust the product of the even
integers in $[0,2s)$ with the retained row values. Dividing $a+2b$ by
$2s$ gives the output bit and the new first coordinate as quotient and
remainder. Every gap jump is recovered from its bit and the following
$W$ counter bits.

## Reproducible runs

The representative of every tour is its lexicographic minimum. Mark its
block and the next $H$ blocks as special in addition to the markings above.
The full version uses $H=W+3$. The compact version uses $H=3t+6$ to
preserve ordinary blocks in small instances. The script checks
$d-1+W<H(d+g)$, so the first block start strictly after the closing
counter walk has a gap available for a connecting jump. Long gaps go to
the first indicated number of special blocks in physical order. The last
gap jump goes to the root. The final $W$ zeros reach the first tour start.

| $m$ | Version | Rows | $S$ cycles | Blocks | Ordinary | Long gaps | $k$ | $W$ | Steps |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | Full | 1 | 1 | 1 | 0 | 1 | 84 | 336 | 26,911 |
| 3 | Full | 2 | 2 | 6 | 0 | 0 | 1,746 | 3,796 | 6,441,202 |
| 5 | Full | 5 | 5 | 25 | 0 | 6 | 9,881 | 7,524 | 72,669,134 |
| 7 | Compact | 6 | 2 | 42 | 8 | 8 | 13,518 | 8,712 | 114,353,932 |
| 9 | Compact | 6 | 4 | 54 | 1 | 17 | 26,474 | 11,000 | 285,718,230 |
| 13 | Compact | 12 | 8 | 156 | 75 | 12 | 41,181 | 14,000 | 555,493,491 |
| 19 | Compact | 18 | 6 | 342 | 250 | 12 | 57,988 | 18,724 | 1,022,912,683 |

All seven runs give zero energy. Both reconstructed columns and the
decoded endpoint data agree exactly with the reference. Replay checks
every response bit, the final state and the visit counts. Each main
1-transition occurs twice and each gap 1-transition once. Together the
runs exercise all 50 ordinary $(j,h)$ pairs. These finite tests cover
the listed constructions and their inverse. Universal uniqueness and
the asymptotic estimate require the arguments in the paper.
