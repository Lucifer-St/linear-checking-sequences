# Why pair cycles alone cannot rule out two visits

Consider a rooted binary Mealy table with state set $Q$. At a cell
$(x,e)$ the table emits one bit and moves to $T_e x$. Each input column
in our reference tables is a permutation. Competitors are arbitrary total
binary tables with at most $|Q|$ states. A record specifies just the input
word and the emitted word. In particular it gives no final-state observation.

**Proposition.** For every $d\ge 1$ there is a table with $k=4^d$ states
and a $4k$-step walk with all of the following properties.

* Each column is a single cycle and has exactly $k/2$ ones.
* Every fixed input word of length $2d$ distinguishes all starting states.
* Each cell is used twice. Read cyclically, each incoming cell at each
  state is followed once by each of the two outgoing cells.
* The multigraph $G$ defined below is a forest. Even allowing every state
  pair before any deletions or choices of incoming-cell pairings, there
  is no cycle to switch.

The four-state instance below shows that all these properties together
can hold for a record admitting a second solution. The proposition is
an obstruction to a specific lower-bound argument. It neither constructs a
family of checking records nor rules such a family out.

## The graph and the table

Use one vertex for each unordered pair $p=\{x,z\}$ of distinct states.
For each input $e$ on which the outputs at $x,z$ coincide, add one edge
from $p$ to $\{T_e x,T_e z\}$. In testing for cycles forget the directions
but keep all edge identities, including loops and parallel edges. This is
$G$. A refinement $H$ can delete vertices or edges, then split each
remaining vertex into the two possible bijections between the incoming
cells at its two states. Each surviving edge attaches to just one copy at
each end. For example, at the source match the incoming cells according
to the input immediately after the departure, and at the target match
the two cells just used. A cycle in $H$ would project to a nonempty closed
trail of distinct edges in $G$. Hence a forest $G$ excludes every such
cycle and every subgraph of $H$ with more edges than vertices.

Write $n=d-1$ and use bit coordinates in the order
$(a_0,b_0,\ldots,a_n,b_n)$. All arithmetic on bits is over $\mathbb F_2$.
Both columns emit $a_0$. For each $e\in\{0,1\}$ choose a function $f_e$
of all coordinates except $b_n$. Put $T_e x=(u_0,v_0,\ldots,u_n,v_n)$,
where

$$
\begin{aligned}
u_i &= a_{i+1}+e b_i\quad(0\le i < n), & u_n &= b_n+f_e(x),\\
v_0 &= a_0+e u_0, & v_i &= b_{i-1}+e u_i\quad(1\le i\le n).
\end{aligned}
$$

The inverse first obtains $a_0=v_0+e u_0$. For $1\le i\le n$ it recovers
$b_{i-1}=v_i+e u_i$ and $a_i=u_{i-1}+e b_{i-1}$. Now it knows every
argument of $f_e$, so $b_n=u_n+f_e(x)$. This also handles $d=1$, where
the middle range is empty.

## The forest for arbitrary feedback

Give a pair the level of its first differing coordinate, numbering from
zero. Write $\Delta$ for the difference of the two values of a coordinate.
An outgoing edge exists in both columns precisely when the level is
positive. An incoming edge for column $e$ exists precisely when the
inverse pair agrees on $a_0$, or $\Delta v_0+e\Delta u_0=0$ when the
current pair is viewed as two images.

* At level zero there are no outgoing edges. Exactly one incoming edge
  exists. Its other endpoint has positive level.
* At level $2i$ with $i>0$, the first difference is at $a_i$. Both
  forward images first differ at $u_{i-1}$ and thus have level $2i-2$.
  Both inverse edges exist. In the inverse calculation the first possible
  difference is at $b_{i-1}$, with value $\Delta v_i+e$.
  Exactly one choice gives a difference there. For the other choice
  $a_i$ also agrees, and the inverse pair has strictly higher level.
  This holds even for $i=n$, where only $b_n$ remains to differ.
* At level $2i+1$ the first difference is at $b_i$. For $i=0$ there
  are no incoming edges. For $i>0$ both inverse pairs first differ at
  $b_{i-1}$ and have level $2i-1$. If $i < n$, the forward difference at
  $u_i$ is $\Delta a_{i+1}+e$. One choice gives a difference there.
  For the other choice $v_i$ also agrees and the level increases.
  If $i=n$, all arguments of $f_e$ agree, so both images first differ
  at $u_n$ and both levels decrease.

Thus there are no ties, and each vertex has just one incident edge
leading higher except at the top level, where there is none. A minimum-level
vertex of a cycle would need two such edges. This excludes parallel edges
as well. The $\binom{k}{2}$ vertices and $4\binom{k/2}{2}$ edges therefore
form $k/2$ trees, each with a unique top pair differing only in $b_n$.

The forward cases give an additional assertion. A pair first differing
at $a_i$ can match at most $i$ successive outputs on any common input.
For a first difference at $b_i$ the bound is $2d-1-i$. Indeed, when
$i=n$ the next difference is at $a_n$, giving $1+n=d$ matches at most.
Descending in $i$, one match leads either to a difference at some $a_j$
with $j\le n$, or to one at $b_j$ with $j>i$. Both respect the bound.
Consequently any $2d$ input bits give distinct responses at all states.
Since there are $2^{2d}$ states, each possible response occurs exactly once.

## Joining cycles and choosing the record

Fix $e$ and let $A$ be its linear permutation with $f_e=0$. Write $P_i,R_i$
for the unit vectors of $a_i,b_i$, and $D=R_n$. The span of $A^jD$
for $j\ge 0$ is invariant under $A$ and $A^{-1}$ by finite dimension and
invertibility. It contains $R_n$ and $P_n$ since $AD=P_n+eR_n$. For
$i>0$ direct substitution gives

$$
 A^{-1}R_i=R_{i-1}+eP_i,\qquad AP_i=P_{i-1}+eR_{i-1}.
$$

Descending in $i$ gives the entire space. In the undirected graph with
edges $x\!\leftrightarrow\! Ax$ and $x\!\leftrightarrow\! x+D$ one can
move from $x$ to $x+A^jD$ by applying $A^{-j}$, adding $D$, then applying
$A^j$. The graph is therefore connected.

Contract the cycles of $A$ and take a spanning tree of the remaining
edges $\{x,x+D\}$. For each tree edge exchange the images of its two
inputs. At each step the endpoints lie in different current cycles,
because the selected edges so far form a subforest of the tree and each
exchange joins its two cycles. The input pairs are disjoint. Each exchange
amounts exactly to setting one value of $f_e$ to one, since toggling
$b_n$ toggles $u_n$ and adds $e$ to $v_n$ without changing other image
coordinates. This produces a single cycle, independently in each column.
In particular the output around either cycle is a binary de Bruijn word
of order $2d$ by the preceding separation property.

Use vertices $(x,r)$ recording the current state and previous input, with
arcs $(x,r)\to(T_e x,e)$ for both choices of $e$. Indegree and outdegree
are two. Repeating the desired last input reaches any desired state with
that previous input, since its column is a single cycle. An Euler circuit
therefore exists. It gives $4k$ inputs and uses each triple $(x,r,e)$
once. As $T_r$ is invertible, the previous input at $x$ identifies the
incoming cell. This proves the claimed visit counts. Cutting at the root
removes one adjacency there when one counts only consecutive steps in the
open record. No extra symbol or wraparound test is supplied to a competitor.

## A consequence for switching two matching blocks

Consider two disjoint blocks avoiding the root, with no direct edges
between them. Suppose a bijection matches outputs and internal transitions
cell by cell, treating all exits as external. The internal undirected
multigraph of either block embeds in $G$ by pairing corresponding
states. In particular it is a forest.

Here is the parity argument for a switch that exchanges corresponding
targets. Assign one switch bit to each incoming cell from outside the
block and to each cell sourced in it. Require the xor along each visit
from entry through exit, including both boundary steps, to be zero.
At a state record the running parity just before departure in a
two-by-two array, indexed by incoming cell and outgoing input. Each slot
occurs once. An external incoming row has equal entries, as both visits
use the same entry bit. An exiting column has equal entries, as both
visits must cancel the same exit bit. Along an internal edge the source
column xor equals the target row xor, since the same bit is added twice.

Select internal edges with xor one. At every state their degree is even,
since summing all row and column xors counts each slot twice. A forest
has no nonempty even subgraph. Hence each array is constant, say $h_x$.
Internal bits are $h_x+h_y$ on edges from $x$ to $y$, and boundary bits
equal the adjacent state's value. For a common switch on two matching
blocks these values agree across copies. Indeed the two assignments
agree at exits and their difference is constant along each internal edge.
Every component has an exit because the table is strongly connected.
The switch therefore just exchanges the two copies at the states with
$h_x=1$. This excludes nontrivial switches of this specified form.

## A second solution at four states

Number the states by $a_0+2b_0$ and start at 0. Take $f_0=(1,1)$ and
$f_1=(1,0)$, indexed by $a_0$. Each list below is indexed by source state
in the order $0,1,2,3$.

| Table | $T_0$ | $T_1$ | Output on 0 | Output on 1 |
|---|---|---|---|---|
| Reference | 1302 | 3201 | 0101 | 0101 |
| Competitor | 1230 | 1203 | 0110 | 0101 |

For the input `0000011110110101` both emit `0110010011110010`.
Their respective paths, including the terminal state, are
`01320120313120320` and `01230120123330120`. Both meet the cyclic
two-step visit condition. On the separate input `111` their responses
are `011` and `010`, so no rooted isomorphism exists. The reference
alone must have the properties in the proposition. The competitor is
permitted to have a different cycle structure.

## Finite checks

Run `python -B forest.py` in this directory with Python 3.9 or later.
The script uses only the standard library. It replays the example,
checks acyclicity by union-find on all 16 feedback pairs for $d=1$ and
all 65,536 pairs for $d=2$, and checks the first-difference levels.
For one cycle-joined pair of columns per size below it also enumerates
all input words of length $2d$ from every state and checks the visit
counts of an Euler circuit.

| $d$ | $k$ | Vertices of $G$ | Edges of $G$ | Steps |
|---:|---:|---:|---:|---:|
| 1 | 4 | 6 | 4 | 16 |
| 2 | 16 | 120 | 112 | 64 |
| 3 | 64 | 2,016 | 1,984 | 256 |
| 4 | 256 | 32,640 | 32,512 | 1,024 |

These finite computations do not test uniqueness for the larger tables.
The assertions for general $d$ and the block argument are proved above.
