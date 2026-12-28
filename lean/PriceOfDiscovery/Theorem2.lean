import PriceOfDiscovery.Assemble

/-!
# Theorem 2 of the paper

`𝒵` (rows) and `𝒰` (seeds) are arbitrary measurable spaces, `P` is an arbitrary law on `𝒵`, and the
agent is an arbitrary measurable map to a countable list of questions.

All statements are about the experiment conditioned on `A = {the agent names q}`; `μ[|A]` is
mathlib's conditional measure.  Conditioning on the pool `H` is conditioning on the σ-algebra that
`H` generates (it includes `d`, because `d = card H - n`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] [Countable 𝒬]
  (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)

/-- **Theorem 2(a).** Given the pool and `A`, the law of `(λ, S, U)` is the one with density
proportional to `r_μ(λ)` with respect to `K^A_{H,d}`. -/
theorem theorem2a :
    HasCondDistrib D.trueDraw D.thePool (D.tiltedKernel q (∫ z, D.score q z ∂P))
      ((D.stage1Law P)[|D.named q]) := by
  exact D.hasCondDistrib_trueDraw P q

/-- **Theorem 2(b), `μ = 0`.** Given the pool and `A` the p-value is at most `α` with probability
exactly `α`, for every number `B` of proposals. -/
theorem theorem2b_eq (hμ : ∫ z, D.score q z ∂P = 0) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ((D.fullLaw P B)[|D.namedFull q B])⟦{ω | D.thePValue ω ≤ α} | D.poolInfo B⟧
      =ᵐ[(D.fullLaw P B)[|D.namedFull q B]] fun _ => α := by
  refine (D.condProb_reject P q B α).trans ?_
  filter_upwards [D.tilted_ae_full P q B] with ω hω
  rw [hμ] at hω ⊢
  rw [D.rejectProb_eq hω B h0 h1, ENNReal.toReal_ofReal h0]

/-- **Theorem 2(b), `μ ≤ 0`.** -/
theorem theorem2b_le (hμ : ∫ z, D.score q z ∂P ≤ 0) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ((D.fullLaw P B)[|D.namedFull q B])⟦{ω | D.thePValue ω ≤ α} | D.poolInfo B⟧
      ≤ᵐ[(D.fullLaw P B)[|D.namedFull q B]] fun _ => α := by
  refine (D.condProb_reject P q B α).trans_le ?_
  filter_upwards [D.tilted_ae_full P q B] with ω hω
  exact ENNReal.toReal_le_of_le_ofReal h0
    (D.rejectProb_le (D.abs_mean_le P q) hμ hω B h0 h1)

/-- **Validity.** Under the null hypothesis, given that the question was asked, Protocol 1 rejects
with probability at most `α`. -/
theorem conditionally_valid (hμ : ∫ z, D.score q z ∂P ≤ 0) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    ((D.fullLaw P B)[|D.namedFull q B]).real {ω | D.thePValue ω ≤ α} ≤ α := by
  set ν := (D.fullLaw P B)[|D.namedFull q B] with hν
  have hS : MeasurableSet {ω | D.thePValue (B := B) ω ≤ α} :=
    D.measurable_thePValue B measurableSet_Iic
  have hm : D.poolInfo B ≤ (inferInstance : MeasurableSpace (D.Stage1 × D.Stage2 B)) :=
    (D.measurable_thePool.comp measurable_fst).comap_le
  have h := D.theorem2b_le P q hμ B h0 h1
  have e : ν.real {ω | D.thePValue ω ≤ α}
      = ∫ ω, (ν⟦{ω | D.thePValue ω ≤ α} | D.poolInfo B⟧) ω ∂ν := by
    rw [integral_condExp hm, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [e]
  calc ∫ ω, (ν⟦{ω | D.thePValue ω ≤ α} | D.poolInfo B⟧) ω ∂ν ≤ ∫ _, α ∂ν :=
        integral_mono_ae integrable_condExp (integrable_const _) h
    _ = ν.real univ * α := by simp
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right (by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact prob_le_one)) h0
    _ = α := one_mul α

/-- The ideal test is a genuine random variable with values in `[0,1]`. -/
lemma measurable_idealTest_ext {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Measurable fun p : Multiset 𝒵 × D.Draw × ℝ => D.idealTest q α p.1 p.2.1 := by
  have h := D.measurable_idealTest q h0 h1
  generalize D.idealTest q α = Φ at h ⊢
  have hg : Measurable fun p : Multiset 𝒵 × D.Draw × ℝ => (p.1, p.2.1) := by fun_prop
  exact h.comp hg

omit [Countable 𝒬] in
lemma idealTest_mem (α : ℝ) (p : Multiset 𝒵 × D.Draw × ℝ) :
    D.idealTest q α p.1 p.2.1 ∈ Icc (0 : ℝ) 1 := by
  unfold idealTest; split_ifs <;> simp

/-- **Theorem 2(c), level.** The ideal test has level exactly `α` under `K^A_{H,d}`, for almost
every pool. -/
theorem idealTest_level (hG : D.tiltLaw ≪ volume) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∀ᵐ H ∂((D.stage1Law P)[|D.named q]).map D.thePool,
      ∫ y, D.idealTest q α H y ∂D.keptLaw q H = α := by
  filter_upwards [D.tiltedLaw_univ_ae P q] with H hH
  exact D.integral_idealTest hG hH h0 h1

/-- **Theorem 2(c), optimality.** Let `μ > 0`.  Let `ψ` be any test that is a function of the pool,
of `(λ, S, U)` and of an independent uniform variable, with level at most `α` under `K^A_{H,d}`.
Then given the pool and `A` the ideal test is at least as likely to reject. -/
theorem theorem2c (hG : D.tiltLaw ≪ volume) (hμ : 0 < ∫ z, D.score q z ∂P) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (ψ : Multiset 𝒵 × D.Draw × ℝ → ℝ) (hψ : Measurable ψ)
    (hψ01 : ∀ p, ψ p ∈ Icc (0 : ℝ) 1)
    (hlevel : ∀ᵐ H ∂((D.stage1Law P)[|D.named q]).map D.thePool,
      ∫ y, ∫ w, ψ (H, y, w) ∂unif ∂D.keptLaw q H ≤ α) :
    (D.testLaw P q)[fun ω => ψ (D.thePool ω.1, D.trueDraw ω.1, ω.2) | D.poolInfoW]
      ≤ᵐ[D.testLaw P q]
    (D.testLaw P q)[fun ω => D.idealTest q α (D.thePool ω.1) (D.trueDraw ω.1) | D.poolInfoW] := by
  have hφm := D.measurable_idealTest_ext q h0 h1
  have hφ01 := D.idealTest_mem q α
  have hφ := D.condExp_test P q hφm hφ01
  refine ((D.condExp_test P q hψ hψ01).trans_le ?_).trans hφ.symm.le
  have hl : ∀ᵐ ω ∂D.testLaw P q,
      ∫ y, ∫ w, ψ (D.thePool ω.1, y, w) ∂unif ∂D.keptLaw q (D.thePool ω.1) ≤ α := by
    unfold testLaw
    exact Measure.quasiMeasurePreserving_fst.ae
      (ae_of_ae_map D.measurable_thePool.aemeasurable hlevel)
  filter_upwards [D.tilted_ae_test P q, hl] with ω hω hlω
  have h := D.power_le hG (D.abs_mean_le P q) hμ hω h0 h1
    (ψ := fun y => ∫ w, ψ (D.thePool ω.1, y, w) ∂unif) ?_ ?_ hlω
  · simpa using h
  · have hm : Measurable fun p : D.Draw × ℝ => ψ (D.thePool ω.1, p.1, p.2) :=
      hψ.comp measurable_prodMk_left
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · intro y
    refine ⟨integral_nonneg fun w => (hψ01 _).1, ?_⟩
    calc ∫ w, ψ (D.thePool ω.1, y, w) ∂unif ≤ ∫ _, (1 : ℝ) ∂unif := by
          refine integral_mono_of_nonneg (ae_of_all _ fun w => (hψ01 _).1) (integrable_const _)
            (ae_of_all _ fun w => (hψ01 _).2)
      _ = 1 := by simp

/-- **The ideal test is valid too.** Under the null hypothesis, given the pool and `A`, it rejects
with probability at most `α`.  (The paper does not state this separately; it follows from (a).) -/
theorem idealTest_valid (hG : D.tiltLaw ≪ volume) (hμ : ∫ z, D.score q z ∂P ≤ 0) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    (D.testLaw P q)[fun ω => D.idealTest q α (D.thePool ω.1) (D.trueDraw ω.1) | D.poolInfoW]
      ≤ᵐ[D.testLaw P q] fun _ => α := by
  refine (D.condExp_test P q (D.measurable_idealTest_ext q h0 h1)
    (D.idealTest_mem q α)).trans_le ?_
  filter_upwards [D.tilted_ae_test P q] with ω hω
  simpa using D.ideal_size_le hG (D.abs_mean_le P q) hμ hω h0 h1

end PriceOfDiscovery.Design
