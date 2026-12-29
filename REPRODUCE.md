# Reproduction guide

**Linear Checking Sequences for Families of Binary Mealy Machines**  
Xingyun Liu

This supplement is self-contained for local testing with Python 3.10 or newer and Lean 4.36.0. No package installation, network access, random data download or external service is needed by the checks. Run from the directory containing this file. Keep Python assertions enabled. For a different Lean location, pass the absolute path to its executable.

~~~sh
python -B reproduce.py --part python
python -B reproduce.py --part formal --lean /absolute/path/to/lean
~~~

With Lean on PATH a single `python -B reproduce.py` runs both parts. The walk verifier writes intermediate objects to `formal/walk/.build`. The grid, carry and code verifiers use temporary directories. They verify the version, compile with warnings as errors, audit declarations for nonstandard axioms and invoke leanchecker. Run a verifier with `--record` to create its local `replay.log`. The two copies of the affine foundation in grid and walk belong to independent builds. Audit counts overlap.

## What is checked

* Sections 2 and 3. `checks/core` implements the affine certificate and tests both positive and malformed inputs. `checks/tiny.py` enumerates the seven-point example and a small grid, tests the two-column example and replays the singleton exchange. `formal/grid` proves the odd-square, prescribed-cycle theorem. The Lean reading relation uses explicit witnesses of directional color-preserving correspondence.
* Sections 4 and 5. `formal/walk` proves endpoint recognition and rooted-table recovery from one matching bit record **conditional on the reference layout and schedule hypotheses**. `checks/compact.py` uses helpers from binary_linear.py. Some small tests shorten the windows after checking injectivity directly. The checked cases use fixed 1-outputs. Independent output freedom is a mathematical argument.
* Section 6. `formal/carry` proves the reconciliation identity and named rigidity for independently matched readings, including variable multipliers. `formal/code` checks the local eight-bit rule. It verifies precisely the ordinary and zero-padded boundary words. The reduction of real gaps to those words is in the paper.
* `checks/short.py` tests the ten-bit construction. `checks/eight.py` tests the eight-bit construction with long and short checks. Both programs compare recovered and generated rooted tables. The step boundaries are public, since the input word is prepared in advance. The small test instances are selected to exercise the different branches. See the corresponding Markdown notes for the finite parameter choices. The sizes do not measure asymptotic constants.
* Sections 7 to 9. `checks/forest.py` checks both four-state machines, including all four two-letter probes. The separate note forest.md proves a limitation of one exchange method on an infinite family. It is exploratory supplementary work and is not needed by the paper.

## Limits and provenance

There is no end-to-end Lean theorem for the asymptotic bounds. The analytic selection of parameters, schedules, long-window arguments, counting of words, lower bounds and topology results depend on the written proofs. The programs use synthetic examples, not samples of competitors from a population. Agreement on examples is not a uniqueness proof. OpenAI Codex contributed the mathematics, writing, program development and internal checks as disclosed in the manuscript. No external peer review is represented here.
