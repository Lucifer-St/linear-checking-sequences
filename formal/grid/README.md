# A prescribed cycle on an odd square grid

[GridRename.lean](GridRename.lean) proves `AffineGrid.prescribed_grid`. Fix an odd
positive integer `m`, any set of `m²` distinct names, and **any prescribed single
cycle** α on them. There exist a permutation β and a coloring into `Fin 4100`
such that the following hold simultaneously.

* A competing permutation f equals β if its directed color readings for f
  and α ∘ f agree with those of β and α ∘ β, respectively.
* For **every** k with m ≤ 2ᵏ, the first k + 1 colors distinguish all starting
  points within each of α, β and α ∘ β. Starts on different cycles of the same
  permutation are included. Windows on short cycles continue periodically.

For m ≥ 2, `ceiling_iff` shows that m ≤ 2ᵏ is equivalent to
`(m - 1).log2 + 1 ≤ k`. Thus the length in the paper, 1 + ⌈log₂ m⌉, suffices.
The proof also works for m = 1. No primality assumption is needed.

## Formal definitions

A `Universe` enumerates every name exactly once. A `Permut` provides two
mutually inverse functions. The predicate `Long` means every point is
reachable from every other by forward steps. The proof of `single_tour`
turns it into an explicit directed cycle through the entire list.

In [GridWords.lean](GridWords.lean), `Cycles` requires a list of nonempty
tours using every name exactly once. Applying the successor to a tour must
rotate it one place to the left. `SameReading` asks for tours on both sides
whose lists of color lists agree. The order of tours and the choice of
starting point on each tour are free on both sides. Direction and
multiplicity are retained. The two readings in `Identifies` use independent
witnesses. Theorems `cycles_exist` and `reading_iff` establish existence of
tours and equivalence with a color-preserving conjugacy of positions.

The argument uses exact integer arithmetic. The copied base modules
[AffineEnergy.lean](AffineEnergy.lean) and [NamedRigidity.lean](NamedRigidity.lean)
give the energy identity and the named rigidity criterion. The field
`Color.s` represents D. Integer coordinates of a competing realization are
obtained by transporting the reference coordinates through the two
conjugacies. The competitor supplies only a permutation and its readings.

## Proof map

| File | Result |
| --- | --- |
| [GridSplice.lean](GridSplice.lean) | Swapping outputs from different cycles joins them while preserving all previous reachability. A pass can join every class of a prescribed key while preserving the key of each output. |
| [GridStitch.lean](GridStitch.lean) | Two horizontal and two vertical passes produce a single cycle and a Manhattan displacement of at most four for every image. This works for every starting permutation. |
| [GridMatrices.lean](GridMatrices.lean) | Explicit inverse maps for R₀ and F modulo odd m. All four original color components are multiples of m. |
| [GridPalette.lean](GridPalette.lean) | The four quotient ranges and a rank for the 41 possible displacements give an explicit decoding table indexed by `Fin 4100`. Every actual color is covered. |
| [GridWindows.lean](GridWindows.lean) | The integer row equations, both zero sums, and three exact pairs of projection recurrences. In α and β the expanding coordinate vanishes first. On its kernel the remaining coordinate doubles backward. In α ∘ β the two projections scale by −4 and −1/4. |
| [GridTheorem.lean](GridTheorem.lean) | Zero energy, reconstruction and short windows on the grid with a finite palette. |
| [GridRename.lean](GridRename.lean) | Align the grid order to the prescribed cycle. Transport the permutation, both readings, and the windows to the given names. |

The result is an existence theorem. The proof uses classical choice for
color codes. It gives an explicit table for decoding a code and allows
redundant entries. It does not certify a particular program's swap order,
the exact number of transpositions, real-valued solutions on arbitrary
data, the runtime of a decoder, or the later binary machine construction.

## Offline replay

Use Python 3 and the standard Lean **4.36.0** distribution with the bundled
`leanchecker`. No Mathlib, Lake project or package download is required.
From this directory run either command with an installed toolchain.

```sh
python -B verify.py
python -B verify.py --lean /path/to/bin/lean
```

The script builds all 11 modules in a fresh temporary directory with
warnings treated as errors. [GridAudit.lean](GridAudit.lean) checks the
transitive axiom dependencies of 77 declarations, including the main
theorem. The allowlist is `propext`, `Classical.choice` and `Quot.sound`.
The script separately runs `leanchecker -v` on each module and requires
an explicit replay confirmation. Add `--record` to replace
[replay.log](replay.log) after all checks succeed. The log records compiler
identity, source SHA-256 hashes, the audit and the individual replay results.
