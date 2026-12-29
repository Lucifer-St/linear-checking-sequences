# Recovering the ordinary transitions through two hub layers

The main result is `OpenWalk.Sparse.Scheme.identify` in
[HubIdentify.lean](HubIdentify.lean). It proves a **conditional checking
theorem** for binary Mealy machines. Given a specification and a single
input word satisfying the counter, layout, schedule and coverage
conditions below, every machine with at most as many states and the same
response is rooted-isomorphic to the specification. The challenger has
no geometric restriction. It need not enter a run at its designated
representative. The response contains no observation of the final state.

## Replay

Run with Python 3 and Lean 4.36.0 from this directory.

```sh
python -B verify.py
```

Use `--lean PATH` to select the executable and `--record` to regenerate
[replay.log](replay.log) on success. The script uses a fresh temporary
directory as `LEAN_PATH`, compiles with `-j1 -DwarningAsError=true`,
and requires a verbose `leanchecker` replay for every module. This is
Lean's replay from imports. [HubAudit.lean](HubAudit.lean) checks the
transitive axiom dependencies of 30 declarations against the allowlist
`propext`, `Classical.choice`, `Quot.sound`. All eight sources under
[walk/](walk/) are unchanged copies of the earlier open-walk development.
No mathlib, network access or prebuilt project objects are needed.

## Why the intervening window suffices

[BlindHub.lean](BlindHub.lean) contains a separate, local theorem
`blind_recovery`. In its notation, δ is the distance from the reference
start sᵢ to s_{αi}, d ≤ δ, p ≥ 3, and b ∈ {0,1} is the reference choice.
At an ordinary offset j, the allowed choices satisfy j + b < d.
Only the reference is required to use the transition to offset j + b.

* After the first 1 the prescribed zero run has length δ − j + p. Put
  n = δ − (j + b). The length is n + (p + b), with n ≥ 1.
* The four bits at indices n − 1 through n + 2 are 0110. The last index
  lies inside the window because p + b ≥ 3. The window may begin inside
  the next code. No complete code in this window is required.
* A matching zero response puts the competitor at offset p + b from
  some block start after the run. Since α permutes the names, this
  start has the form s_{αa}. The already determined hub at this offset
  followed by p zeros leads to s_{βa}. The named basic endpoint is
  s_{βi}, so injectivity gives a = i.
* Canceling the same number of zero steps recovers the competitor's
  unrestricted first target. It is exactly the state at offset j + b
  from the named source, under the zero-column isomorphism.

The local theorem assumes the zero-column isomorphism, injectivity of
the reference zero map, the global 0110 property, the permutation of
names by α, injectivity of the named β endpoints, the specified
reference distance, the matching intervening response, the hub action
for the selected bit, and the named basic endpoint. The separate
`last_two` lemma proves that j = d − 1 allows only b = 0 and j = d − 2
allows either bit. When δ = d, the marker begins at index 0 in the
last case with b = 1 and in the final self-loop case. These cases are
included in the universal proof.

## From literal outputs to named transitions

[HubMarkers.lean](HubMarkers.lean) proves the marker facts separately
from the parser. `Headers.of_words` takes a nonempty set of names closed
under α, the measured zero paths from the code entries to the starts
with outputs 1110 followed by arbitrary data bits each followed by zero,
and the paths from the starts to the next entries with outputs 110
followed by any number of zeros. Given the reference counter,
`Headers.markers` proves both global equivalences. A 1110 begins exactly
at a code entry. A 0110 begins exactly one zero step before a block
start. The argument covers the wraparound and does not assume uniqueness
of the data strings.

[HubSegments.lean](HubSegments.lean) defines the literal basic and
extended inputs. A hub prefix is a zero run of length δ + p + b.
An ordinary prefix is j zeros, a 1 and δ − j + p zeros. Each prefix
is followed by a 1 and the p zeros reading the destination code.
The extended test appends the complete distance to the next start.
`Scheme.read` extracts the terminal code from any incoming state.

[HubRuns.lean](HubRuns.lean) derives both records from the same input
word. Equal endpoint codes fix the next prefix even with variable block
lengths. The shared partial function `trial` models the destination of
the final 1 of a segment. Open-walk recovery and affine rigidity fix
this function for each layer. The color windows then locate the named
sources of the basic observations. [HubIdentify.lean](HubIdentify.lean)
recovers the hubs first and applies `blind_recovery` to every ordinary
offset. The existing zero-column and chronological replay theorems
finish the table, including outputs and connector destinations.

## Assumptions of the checking theorem

All construction conditions are on the specification and the fixed word.

* `Counter` gives an exhaustive duplicate-free state list, a zero path
  from the root covering it and returning at its length k, and separating
  zero windows of some positive length W. The input begins with k + W
  zeros. The challenger provides an exhaustive pool of length at most k
  and equality of the two full responses.
* `Layers M ι Empty` supplies distinct names, the affine system for α and
  β, zero row sums, separation and distinct code entries. The empty
  direct-layer type makes the earlier single-jump hypotheses vacuous.
* `Layout` provides the marker, prefix-free code words, the zero paths
  and bits at their entries, the paths across the gaps, and decoding of
  color and gap from a code. `Scheme` requires constant code length p ≥ 3,
  p + 1 < d, every distance at least d, the 0110 property, and the
  reference hub and ordinary targets with their allowed choices.
  The marker lemmas above can discharge the two marker conditions for
  the literal format. The checking theorem also accepts abstract layouts
  satisfying them.
* `Runs` supplies a basic and an extended family for every layer. Each
  has source coverage, separating r-color windows for the corresponding
  action with r positive, and actual reference prefixes witnessing the
  consecutive segments through the main span and r further steps.
  `Guarded` requires W following zeros for every 1 outside the first d
  offsets of each block. `UsesOne` requires every 1-cell to be exercised.

This development leaves the construction of these data for each desired
state count, existence of the required windows and schedules, and the
length, bandwidth and counting estimates to separate arguments.
