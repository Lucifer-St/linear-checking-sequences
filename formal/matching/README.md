# Recovering a matching from source coincidences

The main theorem `MatchingSwitch.realizations` gives a family of complete rooted Mealy tables on the original state set. Every member produces the same response to the same preset word. For distinct matchings there is no map from one table to the other preserving the root and the two input-labelled transitions. This excludes rooted isomorphisms even before the outputs are considered.

## Model and hypotheses

The state type is the disjoint union of outside states `O` and selected blocks `B × V`. The local vertex type `V` is common to all selected blocks. Place all unpaired states in `O`. For the finite application take finite types and binary outputs. The proofs allow arbitrary output types and require no cardinality assumptions. The input is a function on natural numbers whose first `L` entries are used. Only positions `0 ≤ t < L` are sources.

A switch gives a fixed-point-free involution on `B` and a shared bit for each pair, local vertex and input. A bit of one exchanges the two **actual targets**, keeping the outputs unchanged. Bits at unused cells can be set to zero. The four fields of `Admissible` are hypotheses on the original trial.

- `comp` requires the same used cells in both blocks of a pair, with the same outputs and the same local targets on internal edges. The conditions in `Compatible` run in both directions because the partner map is an involution. Unused cells can have arbitrary outputs and targets. Exit destinations can coincide or lead directly into another selected block, including the partner.
- `even` requires XOR zero over each complete visit to a block, with repetitions. The first source in the block starts the sum. The last source contributes the departing edge. A visit may start at the root.
- `last` places the final target outside all selected blocks. The single-block lemma needs this exclusion only for the block whose gradient is being recovered.
- `nongradient` rules out a Boolean potential on the used cells of each block. For an internal edge the bit would equal the XOR of its endpoint labels. For a departure it would equal the source label.

## Proof map

1. [MatchingTrace.lean](MatchingTrace.lean) derives a zero offset at every entrance from visit parity. The departure bit cancels the incoming offset. Theorems `switched_path` and `same_output` prove the path formula and response equality for simultaneous exchanges.
2. [MatchingRecovery.lean](MatchingRecovery.lean) defines `Joined` by equality of two switched source states whose original sources lay in the two specified blocks. If the blocks are mates and never join, occurrences of the same local vertex on opposite sides must have equal offsets. Common support provides an opposite occurrence for every used vertex. This yields a potential. An internal successor is still a source because of the final-target exclusion. Theorems `gradient_of_no_join` and `join_of_nongradient` give the resulting implication and its contrapositive.
3. `recover_pair` proves that two different original blocks join exactly when paired. In `recover_matching`, even one-way preservation of source equalities forces the partner functions to coincide. A rooted transition map preserves those equalities. Theorems `no_hom_to_original` (for nonempty `B`) and `realizations` give the separation results. Recovery uses the original block membership and the switched path's equality relation. The response alone does not reveal the matching.
4. [MatchingExample.lean](MatchingExample.lean) checks a five-state instance on input `00101`. Each of two adjacent blocks contains an unused vertex with different outputs across the pair. The first block exits directly into its mate. The original states at source indices 2 and 3 are distinct and the switched states there coincide. The example proves all four hypotheses and the obstruction to mapping back.

The selection of blocks, existence of a common nongradient by dimension counting, enumeration of matchings and the asymptotic lower bound remain outside this formalization. A family must use one fixed set of selected blocks and distinct partner functions. Different masks on a single matching are not counted separately.

## Offline replay

Run from this directory with the Lean 4.36.0 distribution and Python 3.

```sh
python -B verify.py --lean /path/to/bin/lean
```

The two proof modules use only Lean's `Init` library. The example imports the proof modules. [MatchingAudit.lean](MatchingAudit.lean) uses the bundled Lean metaprogramming library to audit the transitive axioms of 25 theorems, allowing only `propext`, `Classical.choice` and `Quot.sound`. The script rebuilds in a fresh temporary directory with `-j1` and warnings as errors, then runs the distribution's `leanchecker -v` on all four modules. This is a kernel replay with the installed imports. No Mathlib, other project proofs, package downloads or external services are required. Add `--record` to save a successful run with source hashes to [replay.log](replay.log).
