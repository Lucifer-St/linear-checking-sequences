# Checking Binary Mealy Machines with Few Branch Vertices

**Xingyun Liu** · Author preprint · Version 3 · December 2026

[Read the paper](Liu-Checking-Binary-Mealy-Machines-v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25828997) · [LaTeX](source/main.tex) · [Reproduce the checks](REPRODUCE.md) · [Bibliography](source/refs.bib)

How much branching makes a short experiment possible? We may design both a binary Mealy machine and a single input word. Its response must identify the entire rooted table up to isomorphism, against **every** implementation with at most as many states. There are no resets, and we do not observe the final state.

For a specification with $k$ states and at most $t$ vertices of degree at least three in its underlying simple graph, the **minimum** checking length over allowed specifications and tests is

```math
B(k,t)=\Theta\left(k\min\left\lbrace\log_2 k,\frac{k}{t+1}\right\rbrace\right).
```

The bounds are uniform for $0\le t\le 2k$ as $k$ grows. The same order holds when deleting at most $t$ vertices leaves bounded bandwidth, or when all but $t$ transitions have bounded span in a common ordering. These restrictions apply only to the specification.

| Branch budget | Minimum length up to constant factors |
| --- | --- |
| A path, or up to order $k/\log k$ branch vertices | $k\log k$ |
| Order $k/\sqrt{\log k}$ | $k\sqrt{\log k}$ |
| Order $k$ | $k$ |

## Proofs and tests

* [Counting realizations](source/switch.tex). Many short records are ambiguous. A pairing of pieces of the original machine can be recovered from coincidences on a new path. [One finite example](tests/pairings.py) checks all 764 partial pairings of eight blocks.
* [A path](source/path.tex). Two alternating matchings realize a counter with unit edge span. [Exhaustive tests](tests/path_check.py) cover individual examples on two to six states.
* [Colored cycles](source/cycles.tex) and [sparse transitions](source/construction.tex). A small set of long transitions is used repeatedly. In the large-budget regime one word checks exponentially many different rooted input-labelled transition graphs with a common output function and different responses.
* [Recovery](source/recover.tex). The [finite decoder](tests/sparse/README.md) works from the state bound, input and response. A [negative control](tests/sparse/no_marker.py) exhibits a failure if the boundary markers are omitted.

The proofs of the asymptotic bounds are in the paper. Lean 4.36.0 covers [the grid](formal/grid/README.md), [pairing recovery](formal/matching/README.md) and [a conditional identification theorem](formal/hub/README.md). The latter assumes layout and schedule properties of the specification. This preprint has not been peer reviewed. Its disclosure describes the use of AI in the research, code, writing and checks.

## Versions and citation

| Version | Main contribution |
| --- | --- |
| [v3](https://doi.org/10.5281/zenodo.25828997) | A two-state example showing why transition coverage is insufficient, the consequence for subexponential lists of candidates, and expanded verification and author disclosures. The main theorems are unchanged. |
| [v2](https://doi.org/10.5281/zenodo.25773020) | Matching bounds throughout the structural budget range, a multiplicity theorem for short records, an excluded-minor bound for low ambiguity, and a family varying destinations with fixed outputs |
| [v1](https://doi.org/10.5281/zenodo.25738488) | Unrestricted linear bounds including the constants, the colored-cycle argument, and earlier results for bounded bandwidth and planar graphs |

Version 1 appeared under the title [Linear Checking Sequences for Families of Binary Mealy Machines](Liu-Linear-Checking-Sequences.pdf). Its [original repository snapshot](https://github.com/Lucifer-St/linear-checking-sequences/tree/ea56475ada484910b37cea40eb6eedadb15f99a4) preserves the original layout. Its code and TeX are also under [v1/](v1/). Use that version for the unrestricted constant estimates.

> Xingyun Liu. *Checking Binary Mealy Machines with Few Branch Vertices*. Author preprint, version 3. Zenodo, 2026. [doi:10.5281/zenodo.25828997](https://doi.org/10.5281/zenodo.25828997).

The [16-page v2 preprint](Liu-Checking-Binary-Mealy-Machines-v2.pdf) and its [source snapshot](https://github.com/Lucifer-St/linear-checking-sequences/tree/v2.0.0) remain available. The reproduction archive is unchanged and retains its name, `Liu-Reproduction-v2.zip`.

With the elsarticle package installed, run pdfLaTeX three times on main.tex in [source/](source/) using the supplied bibliography. Run BibTeX after the first pass if you change the references. See the [reproduction guide](REPRODUCE.md) for the Python tests and optional Lean replay.

Copyright © 2026 Xingyun Liu. The author reserves rights to the text, figures and TeX sources. The Python and Lean code is available under [Apache 2.0](LICENSE). See [RIGHTS.md](RIGHTS.md).
