# Reproduction guide

Companion to *Checking Binary Mealy Machines with Few Branch Vertices* by Xingyun Liu. All commands run offline from the root of the extracted archive. Use a writable directory. Python 3.10 or newer suffices for the finite tests. They use only the standard library. The optional proof replay requires the official Lean 4.36.0 toolchain, including leanchecker. No Mathlib checkout is needed.

    python -B reproduce.py
    python -B reproduce.py --lean /absolute/path/to/bin/lean

On Windows use the path ending in lean.exe. The second command runs the finite tests and then all three proof replays. Each build starts in a fresh temporary directory and imports the bundled Lean libraries. The checkers compare the compiler version, make warnings fatal, audit the axioms of the listed declarations and replay the modules. The runner also compares source hashes and audit summaries to the accompanying logs. The audited axiom allowlist consists of propext, Classical.choice and Quot.sound. The counts are per build and can include overlapping dependencies. They do not count independent mathematical results.

## Finite tests

* Section 2. The script tests/pairings.py constructs eight adjacent two-state blocks on 17 states. The 41-letter word has a complete visit to each block. The script switches a loop and an exit, enumerates all 764 partial pairings including the empty pairing, and compares responses and equality patterns of source states. It reconstructs the pairing from the original blocks and the new path. The final-state assertion is a check on this example, never an observation supplied to an inference procedure.
* Section 3. The script tests/path_check.py explores every transition and output compatible with one record for each state bound from 2 to 6. It names states by first occurrence and branches on destinations, including an unseen one when possible. A surviving partial assignment with a missing state or untested cell would fail the test. The examples have one marked state on the cycle. They use the word from the paper, including windows that can wrap for small k. They do not use the asymptotic probability estimate.
* Section 5. The emitter and the decoder in tests/sparse/ are separate. The decoder receives the state bound, the input and the response. Six full tables are recovered. Parsed output must agree with results.json. Negative controls alter the overlap, a boundary, and the final target. See [the test description](tests/sparse/README.md) for the parameter choices. The fixtures exercise the layout at fixed d and m outside the asymptotic regime for d. No exhaustive search over arbitrary competitors is claimed for them.
* The separate script tests/sparse/no_marker.py reproduces a pair of nonisomorphic machines giving identical responses in a variant **without** the boundary markers. It checks that restoring the markers separates that pair. This test concerns a discarded variant of Section 5.

## Formal statements and assumptions

* [Matching](formal/matching/README.md) proves response preservation, the coincidence criterion and realization separation for compatible selected blocks. Block selection, dimension and counting estimates are mathematical arguments in Section 2.
* [Grid](formal/grid/README.md) proves the colored reconstruction result for every odd grid size in its domain, including a prescribed cycle. Its statements use explicit witnesses for the directed readings.
* [Hub recovery](formal/hub/README.md) gives a conditional checking theorem and proves local marker and recovery statements. The schedule and layout hypotheses are properties of the reference table and its input. In particular no alignment is required of the competitor's first step. Construction of complete schedules for every admissible parameter, the choice of asymptotic parameters and the tradeoff remain paper proofs.

The three successful builds report 11, 4 and 14 replayed modules and 77, 25 and 30 audited declarations, respectively in grid, matching and hub order. This is partial formal verification. No computational test is required as a premise of the paper.
