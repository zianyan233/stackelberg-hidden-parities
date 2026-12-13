# Statement and proof audit

**Question.** [ICLR proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/hash/abec40b2dce2284c2376a411de44e8f8-Abstract-Conference.html), §5 after Corollary 5.1, printed page 10; model in §2, pp. 3–4. [Preprint counterpart](https://arxiv.org/abs/2510.01387). The issue is a uniform, distribution-free polynomial prefactor, not polynomial running time, or a logarithmic bound whose constant depends on a fixed instance. The answer to that explicit question is negative. Other questions in §6 are not implied.

## Attacks on the construction

| Possible failure | Check and formal interface |
|---|---|
| An exotic mixed strategy reveals more than one arm. | `Mix` allows arbitrary real masses. `budget` uses the strict inequality $(m+1)\tau>1$; `active_commit` realizes every maximal set with no best-response ambiguity. |
| A tie can leak the other bits or depend on private information a follower lacks. | `view_best` and `unique_favorable` treat every state and every joint best response. Adding one true report at a tie always strictly helps the leader, regardless of the unobserved bits, up to the capacity limit. |
| The leader utility encodes the secret through an unavailable signal. | `leader` uses the reported vector alone and `leader_mixed` proves the expected payoff identity. The pure payoff bounds hold even away from equilibrium. Utilities and action sets do not depend on the environment. |
| The type prior is invalid, or nonsecret reports reveal information despite identical mean rewards. | `density_pos` and `normalized` check full support and total mass against the uniform base law. `off_arm` proves equality for **every real test function** on the whole profile, not just the payoff. |
| The comparator is an unattained supremum, or a different benchmark. | `optimal` compares against every mixture. `value_hit`, `mixed_value` and `gap` connect the benchmark and pseudo-regret to the physical payoff. |
| A reduction silently restricts adaptive learners. | `compression` maps every deterministic history-to-mixture rule to a tree of full action profiles with exactly preserved expected regret. Its subtrees retain the entire history. All probabilities on these finitely many trees are admitted in `Learner`, even when the real-valued mixtures before compression had uncountable support. |
| The bad law is chosen after the learner's private seed or changes mid-game. | `aggregate` sums over every secret before randomization. `randomized` averages the same bound over trees, then extracts a single secret outside the expectation. `oracle` and `regret` use that law at every level with fresh draws. |
| A horizon or small-parameter error invalidates the separation. | `at_least_two` covers $m=1$. `tilt_bounds` and `tilt_budget` apply to every positive integer horizon. `lower_bound` gives the finite-horizon rate. `diagonal` fixes the tilt to $1/4$; `no_polynomial` quantifies over every real $C>0$ and natural $d$. |

## Exact boundaries

The formal probability space is finite after projection. The paper gives the private-random-tape interpretation: sample the learner's random source independently of all types, determine its actions on every possible finite report history, and group tapes by the resulting finite tree. This argument needs no discretization of the simplex. A distribution on that finite set is exactly the input to the randomized theorem. No general probability-space representation theorem is claimed as a Lean result.

The central binomial coefficient is at most $4^m$, so any fixed power of $\log(2T)$ at the diagonal is polynomial in $m$. The paper supplies this short algebraic extension. In Lean the endpoint is the strict violation of $C m^d\sqrt{T}$ for all sufficiently large $m$ when $T=\binom{2m}{m}$. This does not establish the optimal minimax rate over all games.

## Reproducibility

The [kernel log](verification/lean-check.txt) records a fresh project build against a pinned dependency cache. The [audit script](verification/audit.py) matches the dependency list against the actual theorem names. The verifier rejects missing declarations and nonstandard axioms. Exact Python calculations are separate sanity checks, not inputs to the proof.
