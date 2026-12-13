# Hidden Parities in Multi-Follower Bayesian Stackelberg Games

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25140879.svg)](https://doi.org/10.5281/zenodo.25140879)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-4B5563)](LICENSE)

**Preprint by Yuanhongde Wang.** A negative answer to the uniform polynomial-regret question at the end of [Personnat, Lin, Hossain and Parkes, ICLR 2026, §5, p. 10](https://proceedings.iclr.cc/paper_files/paper/2026/file/abec40b2dce2284c2376a411de44e8f8-Paper-Conference.pdf). The question concerns action feedback with general joint type distributions. This preprint is independent work, not a publication at ICLR.

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](lean/HiddenParity/Rate.lean) · [Verification log](verification/lean-check.txt) · [Scope audit](AUDIT.md)

**Problem source:** [ICLR 2026 · §5, p. 10](https://proceedings.iclr.cc/paper_files/paper/2026/file/abec40b2dce2284c2376a411de44e8f8-Paper-Conference.pdf#page=10)

## Result

Take $2m$ followers, $2m$ leader actions, two types and three actions per follower. All payoffs are known. Set $M=\binom{2m}{m}$. For every horizon $T\ge1$ and every randomized action-feedback learner, some fixed, full-support joint type law gives

$$
\mathbf E[\mathrm{Reg}(T)]\ \ge\ \frac{1}{128}\min\{T,\sqrt{MT}\}.
$$

At $T=M$ the ratio to $\sqrt{T}$ is at least $\sqrt{M}/128$. This grows faster than any polynomial in the game dimensions, even with unlimited computation. Types are sampled independently **across rounds**, with correlation permitted **within a round**. The result does not concern independent follower types or direct type feedback.

## Why the extra feedback does not help

A leader commitment can make at most $m$ followers reveal their private bits. The hidden law biases the parity of just one size-$m$ set. Every other feasible query omits a relevant bit, which makes the entire observable action profile have the unperturbed law. Thus even seeing the followers individually leaves the leader with one informative experiment among $M$ possibilities.

## Verification

- [Formalization](lean/HiddenParity): six Lean modules. The [driver](lean/HiddenParity.lean) prints axiom dependencies for all 71 theorems. [Rate.lean](lean/HiddenParity/Rate.lean) includes both the all-horizon inequality and the eventual violation of every bound $C m^d \sqrt{T}$.
- [Physical game](verification/game.py): enumerate 1,968 feasible threshold cells for $m=1,2,3,4$, all type profiles, 1,505,128 strict tie comparisons and 36,966 action distributions. [Expected output](verification/game.json).
- [Exact adaptive decisions](verification/bellman.py): compare the labelled, full-observation Bayesian dynamic program with an independently implemented parity reduction on 25 common inputs. Six further cases use the reduced recursion. [Expected output](verification/bellman.json).

From a clean checkout, with Lean via elan and Python 3.10 or later:

~~~bash
(cd lean && lake exe cache get)
bash verification/replay.sh
~~~

The script reproduces both finite checks, compiles with warnings as errors, and checks every theorem's axiom list. The finite instances do not replace the general proof. To rebuild the manuscript, run Tectonic on `paper/main.tex` or run pdfLaTeX twice from the paper directory.

Research, drafting and formalization used AI assistance. The proof scope and the mathematical interpretation of the formal statements are documented in [AUDIT.md](AUDIT.md).
