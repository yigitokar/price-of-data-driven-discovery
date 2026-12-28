# What a Lean proof of the rest of Theorem 4 would need

**Part (d) is proved** (`PriceOfDiscovery/Theorem4d.lean`, about 1,600 lines in eight files). Nothing else in this file is
proved in Lean: it is a judgement from reading the proof in Appendix C and searching mathlib
v4.37.1. Sizes are guesses in lines of Lean.

**Short answer for the rest.** Nothing in the proof is out of reach. The limit power in (a), (b) and (c)
needs no central limit theorem for the rows; (b) uses the conditional one for independent indicators
in Lemma A1(ii). The claims that no other test does better, in (a) and (b), do need one for the rows,
whose law changes with `N`; mathlib does not have it. The paper's proof of (a) to (c) uses the local
limit theorem of Lemma A1(ii), which mathlib lacks too. The bound that replaced it in (d) is not
enough here: the logarithm of its error factor grows like `m²/N`, so it is bounded only when `m` is at
most of order `√N`, while (a) to (c) have `ℓm/√N → ∞`; and they need a factor that tends to one.

The remaining pieces add up to roughly 4,800 to 7,400 lines, against about 5,000 for Theorem 2 and
part (d) together. The guess for (d) was 800 to 1,300 lines and it took 1,600, even with a shortcut, so
these numbers are more likely too low than too high.

## Piece by piece

| Piece | Verdict | Uses from mathlib | Missing | Guess |
|---|---|---|---|---|
| Display (A5), power formula | Easy | Theorem 2(a) and (c), done here | Measurability of the maximizer `λ̂` | 200–400 |
| Lower bound for `Π` in (c), `α + ½α(1-α)ρ²h√(2π)e^(-h²)` | Feasible, stands alone | Gaussian density, integrals | Derivative of `Φ`; `Φ⁻¹` | 300–500 |
| Lemma A1, sums of independent indicators | Feasible, stands alone | Characteristic functions, `∫ e^{ikx}dx` over a period, dominated convergence, complex log bounds | A local limit theorem; the lemma proves its own | 500–800 |
| Lemma A2, the pool | Feasible, long | Chebyshev, variance of independent sums | `O_P` and `o_P` notation with rules of calculation; central limit theorem for rows whose law changes with `N` | 700–1,000 |
| Lemma A3, the kernel | Feasible, hardest single lemma | Dominated convergence | Uniform control over random pools | 700–1,000 |
| Lemma A4, likelihood ratio | Feasible after A2 and A3 | Theorem 2(a), total variation distance | Density of the pool under `P` relative to `P₀`; extends `Core.lean` | 500–800 |
| Part (a), limit power | Follows from Lemmas A1–A4 and display (A5) | | | 100–200 |
| Part (a), "the full-sample envelope" | Feasible | Neyman–Pearson (done here), Lévy continuity | Central limit theorem as above | 300–400 |
| Part (b), limit power | Feasible | Lemma A1(ii) in full, portmanteau | Limits given a pool and `t` | 500–800 |
| Part (b), upper bound for every valid test | Hardest part | Cramér–Wold, Slutsky, uniform integrability | Joint central limit theorem with changing laws; expansion of `log dP^N/dP₀^N` | 600–900 |
| Part (c), limit inequality | Follows from Lemmas A3, A4 and display (A5) | Jensen, Cauchy–Schwarz | Infimum over random functions, statement needs care | 400–600 |
| Part (d), power at `m ~ C√N` | **Proved** | Theorem 2(a) and (c), Chebyshev, Cauchy–Schwarz | Nothing | 1,600 (actual) |

## Findings about the structure of the proof

1. **The normal limit in Lemma A2(iv) is not needed for the limit power in any part.** The proofs use
   only that `t₀` is bounded in probability and that `G(λ̂) = 0` with probability near one, on
   `|λ₀| ≤ (1-η)ℓ`. Chebyshev's inequality gives both, together with Lemma A2(iii) and `τ/ℓ → 0`. The
   central limit theorem is needed for the envelope in (a) and the upper bound in (b).
2. **Part (d) needs no local limit theorem.** The paper uses Lemma A1 to show that the factor `Q(λ)` is
   nearly constant. It is enough that `∑_{|D|=d} ∏_D (1+λX)` changes by a bounded factor over
   `|λ| ≤ ℓ`, and this follows from `(A - 2d)₊^d ≤ d! e_d(a) ≤ A^d` with `A = ∑ aᵢ = n + d + λ ∑_H X`:
   `d` and `∑_H X` are of order `√N` and `A` is of order `N`. This gives an alternative proof of (d)
   with explicit constants, in a few lines on paper.
3. **"Almost surely along a further subsequence" should be replaced.** In Lean it is simpler to prove
   Lemma A3 for a fixed pool: if `n̄/N`, `p`, `pℓ`, `τ/ℓ`, `ΣX/N` and `ΣX²/(Ns²)` are within δ of their
   limits and `|λ̂| ≤ (1-η)ℓ`, then the density is within ε of normal. Then show once that random pools
   satisfy the condition with probability near one.
4. **"inf over agents" has to be written out.** In (c): for every ε there is an N₀ such that for all
   N ≥ N₀ and all agents the power is at least the bound minus ε. In (d): there are an ε > 0 and an N₀
   such that for all N ≥ N₀ and all agents the power is at least α + ε. The proofs already give this
   uniformity.

## What mathlib v4.37.1 has and lacks

Has: central limit theorem for i.i.d. sequences with one fixed law, Lévy's continuity theorem,
Cramér–Wold, Slutsky, portmanteau, Vitali convergence, total variation distance, log-likelihood
ratios, infinite products of laws, complex logarithm bounds.

Not found by text search: a central limit theorem for triangular arrays (Lindeberg), any local limit theorem,
`O_P` notation (tightness and convergence in measure exist), the derivative and the inverse of the
Gaussian distribution function (the function itself is `cdf (gaussianReal 0 1)`), Skorokhod representation,
Neyman–Pearson, contiguity or local asymptotic normality.

## Suggested order

1. Display (A5) and the lower bound for `Π`.
2. Lemma A1.
3. Lemmas A2 to A4, then the limit power in (a) and part (c).
4. A central limit theorem for changing laws, then the envelope in (a) and part (b).

Theorem 3(a) is not part of Theorem 4 but follows from Theorem 2(c) in a few lines on
paper (for `μ = 0` it needs that the ideal test has size exactly `α`). It would be cheap to add.

Two AI readings of the proof (the author of this note and a separate Claude agent) turned up no error.
That is not a verification.
