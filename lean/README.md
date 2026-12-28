# Theorems 2 and 4(d) of "The Price of Data-Driven Discovery" in Lean 4

This folder states and proves two results of the paper in Lean 4 with mathlib: Theorem 2 (exact size,
and optimality given the pool, of the secret-tilt test) and Theorem 4(d) (with secret rows of order
`√N` and effects of order `1/√N`, the power of the ideal test stays above `α` for all agents that name
the question with probability at least `ρ` under the null `P₀` next to the truth; the exact conditions
are in the table below). Everything else in the paper is outside this folder.

Lean and mathlib are pinned to v4.37.1.

## Build

You need [elan](https://github.com/leanprover/elan), the Lean version manager. If `lake` is not found
although elan is installed, add it to the path of the terminal first:

```bash
export PATH=$HOME/.elan/bin:$PATH
```

Then, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

`lake exe cache get` downloads compiled mathlib files (about 8 GB on disk after unpacking).
The first `lake` command also downloads Lean itself (about 3 GB).
`lake build` fails if any theorem listed below uses `sorry` or an axiom other than the three standard
ones, `propext`, `Classical.choice` and `Quot.sound` (see `PriceOfDiscovery/Axioms.lean`).

## What is proved

### Theorem 2

| Paper | Lean (`PriceOfDiscovery/Theorem2.lean`) | Content |
|---|---|---|
| Theorem 2(a) | `theorem2a` | Given the pool, `d` and the event `A` that the agent names `q`, the law of `(λ, S, U)` has density proportional to `r_μ(λ) = (1 - λμ/ℓ)^(m-d)` with respect to `K^A_{H,d}`. |
| Theorem 2(b), `μ = 0` | `theorem2b_eq` | Given the pool, `d` and `A`, `P(p ≤ α) = α`, for every number `B` of proposals and every `α` in `[0,1]`. |
| Theorem 2(b), `μ ≤ 0` | `theorem2b_le` | The same probability is at most `α`. |
| Conditional validity | `conditionally_valid` | If `μ ≤ 0`, `P(p ≤ α given A) ≤ α`. |
| Theorem 2(c), level | `idealTest_level` | If the tilt has a density and `0 < α < 1`, the ideal test has level exactly `α` under `K^A_{H,d}`, for almost every pool. |
| Theorem 2(c), optimality | `theorem2c` | If `μ > 0`, the tilt has a density and `0 < α < 1`: given the pool, `d` and `A`, no test that is a function of `(λ, S, U, H, d)` and an independent uniform variable, and has level at most `α` under `K^A_{H,d}`, rejects with larger probability than the ideal test. |
| Not stated in the paper | `idealTest_valid` | If `μ ≤ 0`, the tilt has a density and `0 < α < 1`: given the pool, `d` and `A`, the ideal test rejects with probability at most `α`. |

`PriceOfDiscovery/Bridge.lean` proves that the proposal law used in the code is display (1) of the
paper (the law `K_{H,d}` in step 4 of Protocol 1) followed by a uniformly random order of the remaining rows (`proposalLaw_eq_orders`; display
(1) alone is `law_tilt_dropped`).

### Theorem 4(d)

| Paper | Lean (`PriceOfDiscovery/Theorem4d.lean`) | Content |
|---|---|---|
| Theorem 4(d) | `theorem4d` | Let `0 < α < 1`, `0 < ρ ≤ 1`, let `ḡ` be a fixed bounded density on `[-1,1]`, and let the tilt have density `ḡ(λ/ℓ)/ℓ`. Let `m/√N → C > 0`, `ℓ → ℓ₀ > 0`, `E_P X² → s² > 0` and `μ = h_N s/√N` with `h_N → h > 0`. Then there are `ε > 0` and `N₀` such that for every `N ≥ N₀` and every agent with `P₀(A) ≥ ρ`, the ideal test has `E_P[φ given A] ≥ α + ε`. This is `liminf inf > α`. |
| Stronger than the paper's (d) | `theorem4d_uniform` | The same with an `ε` that depends only on `α`, `ρ`, the bound `K` of the density, and bounds for `m/√N`, `μ√N`, `ℓ` and `E_P X²`. It holds for all large `N` at once for all densities, designs, laws and agents within these bounds. It covers only `m` between two multiples of `√N`. |

**The proof is not the paper's proof.** It follows the paper's plan (good pools under `P₀`,
Cauchy–Schwarz to pass to `P`, power at least `α` on all other pools) but replaces the asymptotic
estimates by explicit bounds. In particular the local limit theorem (Lemma A1) is replaced by an
elementary two-sided bound for elementary symmetric polynomials (`Esymm.lean`):
`(A - 2d)₊^d ≤ d! e_d(a) ≤ A^d` for `0 ≤ aᵢ ≤ 2` with sum `A`. So Lean confirms the statement of (d), not
the text of the paper's proof or Lemma A1.

The gain `ε` that comes out is explicit but extremely small, for example about `10^(-40)` in the coin
example at `α = .05`. It shows that the power stays above `α`, not by how much in practice.

### Checks against empty statements

`PriceOfDiscovery/Sanity.lean` checks that the statements are not true for an empty reason: the
experiment given `A` is a probability law whenever `P(A) > 0`, and then `K_{H,d}` and `K^A_{H,d}` are
probability laws for almost every pool given `A`; a density on `[-ℓ,ℓ]` gives a valid tilt
law, and there is a concrete design with `P(A) > 0` for a law with `μ = 0` and for one with `μ > 0`.
`Example4.lean` gives a concrete sequence that meets all hypotheses of Theorem 4(d).

## How the hypotheses compare with the paper

The definitions are in `PriceOfDiscovery/Protocol.lean`, `Experiment.lean` and `Definitions4.lean`, and
the statements in `Theorem2.lean` and `Theorem4d.lean`. These five files are what a reader has to
compare with the paper; the proofs are checked by Lean.

The same as in the paper:

- rows are i.i.d. from an arbitrary law `P` on an arbitrary measurable space, and the law of the seed is arbitrary;
- the agent is an arbitrary measurable map from the ordered search file and a seed to a countable list of questions or "nothing";
- scores are measurable with values in `[-1,1]`, and `0 < ℓ ≤ 1`;
- repeated rows count separately. The pool is a multiset, and its σ-algebra contains exactly the information that does not depend on the order of the rows.

More general than the paper:

- In Theorem 2 the tilt may have any law on `[-ℓ,ℓ]` in (a) and (b). In (c) it needs a density, which need not be bounded.
- In Theorem 2(c) the level condition on the competing test is needed only for almost every pool.
- In Theorem 4(d) the density `ḡ` need not be continuous or positive, only bounded.

Narrower than the paper:

- **Fixed `B` only.** Step 4 of Protocol 1 also allows a stopping rule that depends on which proposals were kept, and the simulated search of Table 3 in the paper uses one. That sentence is not formalized.
- Theorem 2(c) is for `0 < α < 1`.

As in the paper, Theorem 4(d) is about the ideal test (`B = ∞`), not about the test with `B` proposals,
and about `m` of order `√N` from below and from above. That the power stays above `α` for every
`m ≥ C√N`, with the range `ℓ` and the condition on `n/N` that the paper gives after Theorem 4, also
needs part (c), which is not formalized. The
law `nullNextTo` is the paper's `P₀` when `|μ| < E_P X²`, so for all large `N` (`nullNextTo_eq` in
`NullLaw.lean`).

In Theorem 2, `P(A) > 0` is not written as a hypothesis, but this adds nothing: if `P(A) = 0`, Lean's
conditional law is the zero measure and the statements are empty. In Theorem 4(d) `P(A) > 0` is part of
what is proved.

Convention: `S` is the i.i.d. file in the order in which it was drawn. For i.i.d. rows this has the
same law as a file in random order.

## What is not proved

- Every other result of the paper: Theorems 1 and 3, Theorem 4(a) to (c), the lemmas of the appendix, the propositions, and the completed test.
- That the test with `B` proposals tends to the ideal test as `B → ∞`. The ideal test is defined directly, as in the paper.
- That any software implements the protocol correctly.

`THEOREM4.md` lists what a formal proof of the other parts of Theorem 4 would need.

## Checks made

- `lake build` from scratch (own files; mathlib from its official cache) with no `sorry`.
- Axioms of the 16 main results, as part of the build. A deliberate `sorry` makes the check fail.
- All modules re-checked with Lean's kernel by `leanchecker`.
- A separate Claude agent, which had not written the statements, compared the definitions and the statements with the paper and found no mathematical error. In a first pass it read `Protocol.lean`, `Experiment.lean` and the six theorems for Theorem 2, and evaluated the definitions exactly on a small finite example, where (a) and (b) hold and a wrong exponent in `r_μ` is detected. In a second pass it read `idealTest_valid`, `Bridge.lean` and `Sanity.lean`. In a third pass it compared the statement of Theorem 4(d) with the paper before it was proved; that statement has not changed since. In a fourth pass it read `theorem4d_uniform`, `Definitions4.lean`, `Example4.lean` and the two notes; `theorem4d_uniform` was then strengthened in the way it proposed. It is the same kind of system that wrote the code, so this is not an independent human check.
- A GPT model (OpenAI), which had no part in the Lean code, then compared the definitions and the statements of Theorems 2 and 4(d) with the paper. It found them faithful, with the differences listed above and a few harmless ones (the Lean experiment is also defined when the agent names nothing; the row space and the score may change with `N`), and found sentences in this file that claimed too much; they are corrected. This is not a human check either.

The statements and proofs were written by an AI system (Claude). Lean checks the proofs. It does not
check that the statements say what the paper says; a human reader still has to judge that.

## Files

| File | Content |
|---|---|
| `Protocol.lean` | Definitions: Protocol 1 as a probability space |
| `Experiment.lean` | The full experiment with reruns, and conditioning on the pool |
| `Theorem2.lean` | The statements and final proofs for Theorem 2 |
| `Accept.lean`, `Pool.lean`, `Kernels.lean`, `Core.lean`, `Conditional.lean` | Proof of (a): integrate out the rejected rows, exchangeability, normalization |
| `Rank.lean` | The randomized rank is exactly uniform |
| `Abstract.lean` | Neyman–Pearson lemma, quantiles, conditional laws |
| `PerPool.lean`, `Assemble.lean` | (b) and (c) for a fixed pool, then for the whole experiment |
| `Definitions4.lean`, `Theorem4d.lean` | Tilt law, `P₀` and power; the statements and final proofs for Theorem 4(d) |
| `Esymm.lean`, `Gain.lean`, `PoolBound.lean` | (d) for one pool: a lower bound for the gain in power, from the bounded density of the tilt and the number of rejected rows |
| `NullLaw.lean`, `GoodPools.lean`, `PowerGain.lean` | (d): good pools are likely enough, first under `P₀`, then under `P` |
| `Bridge.lean`, `Sanity.lean`, `Example4.lean`, `Axioms.lean` | Link to display (1), non-emptiness, axiom check |
