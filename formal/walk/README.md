# Recovering a permutation from open observations

This directory is a self-contained Lean 4.36.0 development. The endpoint
theorem is `OpenWalk.recover`. The binary Mealy theorem
`OpenWalk.Layout.identify` proves that **one matching bit transcript and
the state bound force a rooted isomorphism** for a reference machine and
word satisfying the stated layout and schedule conditions. It derives
the local endpoint records, including the landing positions of the
challenger. It does not assert the existence or length of a checking word.

## Replay

Run the following in this directory with Python 3 and Lean 4.36.0 on PATH.

```sh
python -B verify.py
```

Use `--lean PATH` to select an installed Lean executable. The script builds
all ten modules into `.build/` with warnings as errors. It checks the
transitive axiom dependencies of 22 affine and 40 open-walk declarations
and requires a replay confirmation from `leanchecker` for each module.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The script uses only the Python standard library and the Lean distribution.
Use `--record` to write `replay.log` after success. The log
includes the verification script and source hashes. The copied dependencies
[AffineEnergy.lean](AffineEnergy.lean) and [NamedRigidity.lean](NamedRigidity.lean)
are unchanged from the affine proof.

## Endpoint theorem

[OpenWalk.lean](OpenWalk.lean) uses two lists, a duplicate-free list of
reference names and a challenger pool of at most that length. The two state
types may differ. A test indexed by c has a main span of length ℓ and r
extra endpoint observations, where r is positive. The indexing convention
is important.

| Index | Meaning |
| --- | --- |
| 0 | First observed endpoint, with no constraint on its predecessor |
| 0 through ℓ−1 | Main span, normally a first lap |
| ℓ | First endpoint after the main span |
| ℓ+r−1 | Last endpoint used, with no observation of its outgoing edge |

The reference has a successor f that stays inside the list and a color at
each name. The main spans together hit every name. Repeated visits and
overlapping tests are allowed. The reference r-color windows, starting at
the current position, distinguish the names. In a matching `Record`, each
challenger endpoint lies in the pool and reports the required color. Each
consecutive pair within a test follows the same deterministic partial
step. A step may return `none` in the model. No edge joins separate tests.

`Record.identifies` proves that equal challenger states with a full window
remaining represent equal reference names. Choosing one main-span visit
per name now gives an injection. The size bound makes it surjective. Every
position through index ℓ still has a full window, so its challenger state
must equal the chosen image of its reference name. This determines the
outgoing edge from each chosen visit. Determinism then aligns the remaining
observations. The fallback argument to `recover` only defines the map
outside the finite list.

The result `Lock` includes the bijection, equality of colors, agreement
of all successor actions and alignment of the observed endpoints.
`Lock.closed` derives the return at index ℓ whenever the reference returns
there. `Lock.perm` proves that if f permutes the names, the challenger
succeeds everywhere in the pool and its targets permute the pool.

[SharpTail.lean](SharpTail.lean) proves sharpness in this abstract model
for **every r ≥ 1**. On the cycle 0 through r the only marked position is
r−1. Its r-windows distinguish all positions. A challenger that stays at r
instead of returning to 0 matches the first lap and r−1 extra endpoint
colors. This challenger is not a permutation. No choice of its starting
point can match the record with r extra colors. This example concerns
the endpoint hypotheses alone and gives no lower bound for other testing
strategies.

## From observations to the whole table

[WalkRigidity.lean](WalkRigidity.lean) inverts the placement to obtain the
challenger-to-reference `WordIso` used by `Named.named_rigidity`. The two
tests have separate plans, endpoint sequences and conjugacies. They share
the same partial first leg. The long test follows that leg by the known
successor α. Given a separated, balanced integer reference system,
`observed_rigidity` forces the short leg to succeed and equal β at every
name.

[ZeroReplay.lean](ZeroReplay.lean) models binary input and output, with
a designated root and a total deterministic transition function.
`zero_lock` assumes a reference counter of k states, distinguishable
W-bit zero windows and a challenger with at most k states. Equal output
on a word beginning with k+W zeros forces an isomorphism on the zero
column, the entire state count and a return to the root after k zeros.
Given the main 1-targets, `ZeroIso.replay` recovers the output and target
of every visited 1-cell along the fixed word. Each non-main 1 must be
followed by W zeros. The last such window may end with the word. No final
state is observed and no 1-output is prescribed in advance.

[LayerReplay.lean](LayerReplay.lean) connects these results. `Layers`
specifies physical source cells, distinct code starts, the reference
targets and the affine certificate. `Decoded` gives the block names at
the observed endpoints, their colors, reference coverage and separation,
and the following local property. From each endpoint with a following
segment, the actual challenger 1-target is a code start for some k. The
next endpoint is k for a short test or α(k) for a long test. The code
start may be unknown. `Layers.attempt` extracts this partial action from
the physical table. `Layers.recover_main` determines all main targets.
`Layers.identify` gives an intermediate implication from these records.

## Deriving the records from one input word

[CodeRead.lean](CodeRead.lean) defines `Layout` using only the specification.
Write P(i) for the code immediately before block start s(i), and Z(i) for
the spacer from s(i) up to the beginning of P(α(i)). A layer has an
offset j. From s(i), its segment sends j zeros and one 1. The remaining
input consists of the following zeros, with y = β(i).

| Segment | Number of zeros after the 1 |
| --- | --- |
| Basic | length of P(y) |
| Extended | lengths of P(y), Z(y) and P(α(y)) added together |

All lengths are computed from the reference. In `Layout.land`, the
marker seen after the 1 locates an actual code start by the proven
zero-column isomorphism. That code and P(y) must be comparable by prefix.
Prefix freedom forces equality, even if the two lengths initially seem
different. The same code can occur at different blocks. Equality of
codes determines the color and the length of the following spacer. In
the extended case `Layout.read_tail` therefore reaches the next code and
applies the prefix argument again. `Layout.read_segment` yields a block
endpoint with the required color from **any incoming challenger state**.

[BitSchedule.lean](BitSchedule.lean) represents a scheduled run as an
input prefix leading to a reference representative, followed by ℓ+r
literal segments. The entire string must be a prefix of the single test
word, so every run starts from the actual root after reading its own
preceding bits. The reference plan lists sources. `Covers.shift` proves
coverage of the endpoints after a one-step shift. `Runs.decoded` splits
the matching bit responses at the specified input boundaries and applies
the segment theorem, proving `Decoded`. `Runs.visits` proves that every
main source in the layer is tested.

The final theorem `Layout.identify` has the following reference hypotheses.

- The named affine certificate and the prescribed main 1-targets hold.
- The zero counter is covered in one lap, has distinct W-windows, and
  physically realizes the code starts, spacers, block starts and offsets.
  The codebook is prefix-free, carries the color and spacer length, and
  has a marker occurring only at code starts.
- The actual word starts with k+W zeros and contains both families of
  runs in every layer. The chosen main spans cover the reference names
  and the reference color windows separate them.
- Each non-main 1-cell is visited, and every such use is followed by W
  zeros. The final window can end exactly at the observation boundary.

These hypotheses leave the concrete grid and code construction, the
generation and placement of the runs, the verification of the stated
reference properties for a particular family, and the asymptotic cost
outside this development.
