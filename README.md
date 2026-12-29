# Linear Checking Sequences for Families of Binary Mealy Machines

**Xingyun Liu** · Author preprint · December 2026

[Read the paper (PDF)](Liu-Linear-Checking-Sequences.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25738488) · [LaTeX](source/main.tex) · [Reproduction guide](REPRODUCE.md) · [References](source/references.bib)

Can one fixed input word, without resets or a final-state observation, identify every transition and output of a machine? Here the experimenter can design the reference machine. Any competing binary Mealy machine with at most the same number of states is allowed.

## Main result

For the minimum length $U(k)$ over the choice of a rooted $k$-state machine and the word that checks it, the paper proves

$$
4k-(4+o(1))\frac{k}{\log_4 k}
\;\le\; U(k) \;\le\; 11k+O\!\left(\frac{k}{(\log k)^5}\right).
$$

A single word of the upper-bound length works for exponentially many nonisomorphic tables, each with its own response. If the bandwidth of the reference graph is bounded by any fixed integer at least two, the best possible order rises to $k\log k$. The optimal unrestricted leading constant remains open.

## A small experiment

The two readings in the paper are collections of directed cycle words. Each reading loses the correspondence to named positions. On seven points, either reading alone admits eight permutations, but together they identify one.

~~~sh
python -B checks/tiny.py
~~~

The script checks all 5,040 permutations for this example. [The worked example](checks/tiny.md) lists the coordinates and colors. For the eight-position construction, run [checks/eight.py](checks/eight.py).

## Evidence

| Question | Where to look |
|---|---|
| Why do unaligned readings suffice? | [Quadratic identity](source/rigidity.tex) and [formal grid theorem](formal/grid/README.md) |
| How are open observations converted into a table? | [Conditional Lean theorem](formal/walk/README.md) |
| What does modular addition contribute? | [Carry construction](source/carry.tex) and [formal identity](formal/carry/README.md) |
| Which finite code is checked in Lean? | [Eight-bit code](formal/code/README.md) |
| What can go wrong at two visits? | [Four-state counterexample and further experiments](checks/forest.md) |

The paper contains the proofs of the asymptotic bounds. Lean verifies selected parts. There is no end-to-end formal verification of those bounds. The preprint has not been peer reviewed. Its disclosure describes extensive use of OpenAI Codex in the research, writing and checks.

## Build and cite

From `source/`, run `pdflatex main.tex` three times using the included bibliography. If you change the references, run BibTeX on `main` after the first pass. For Python and Lean instructions see [REPRODUCE.md](REPRODUCE.md).

> Xingyun Liu. *Linear Checking Sequences for Families of Binary Mealy Machines*. Author preprint, version 1. Zenodo, 2026. [doi:10.5281/zenodo.25738488](https://doi.org/10.5281/zenodo.25738488).

## Rights

Copyright © 2026 Xingyun Liu. The author reserves the rights to the manuscript, figures and TeX source. The Python and Lean code is available under the [Apache License 2.0](LICENSE). See the [scope of the license](RIGHTS.md).
