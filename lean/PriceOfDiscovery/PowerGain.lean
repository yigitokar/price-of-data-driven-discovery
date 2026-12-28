import PriceOfDiscovery.GoodPools
import PriceOfDiscovery.NullLaw

/-!
# Theorem 4(d): a lower bound for the power with explicit constants, for one design
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] [Countable 𝒬]
  (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)

/-- The power is the mean over the pools of the power given the pool. -/
lemma power_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    D.power P q α = ∫ ω, ∫ y, D.idealTest q α (D.thePool ω) y
      ∂D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω) ∂(D.stage1Law P)[|D.named q] := by
  have hm := D.measurable_idealTest q h0 h1
  have hb : ∀ p : Multiset 𝒵 × D.Draw, ‖D.idealTest q α p.1 p.2‖ ≤ 1 := by
    intro p; unfold idealTest; split_ifs <;> simp
  have h := condExp_of_hasCondDistrib D.measurable_thePool D.measurable_trueDraw
    (D.hasCondDistrib_trueDraw P q) hm hb
  have h2 := integral_congr_ae h
  rw [integral_condExp D.measurable_thePool.comap_le] at h2
  exact h2

/-- If the power given the pool is at least `α + ε` on a set of pools that occurs together with `A`
with probability at least `η`, the power is at least `α + ε η`. -/
lemma power_ge_of_good (hG : D.tiltLaw ≪ volume) (hμ : 0 < ∫ z, D.score q z ∂P) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) {S : Set (Multiset 𝒵)}
    (hS : MeasurableSet S) (hgain : ∀ H ∈ S, D.tiltedLaw q (∫ z, D.score q z ∂P) H univ = 1 →
      α + ε ≤ ∫ y, D.idealTest q α H y ∂D.tiltedLaw q (∫ z, D.score q z ∂P) H)
    (hP : η ≤ (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S)) :
    α + ε * η ≤ D.power P q α := by
  have hA := D.measurableSet_named q
  have hS' : MeasurableSet (D.thePool ⁻¹' S) := D.measurable_thePool hS
  have hA0 : D.stage1Law P (D.named q) ≠ 0 := by
    intro h
    have : (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) = 0 := by
      rw [measureReal_def, measure_mono_null inter_subset_left h, ENNReal.toReal_zero]
    linarith
  have : IsProbabilityMeasure ((D.stage1Law P)[|D.named q]) := cond_isProbabilityMeasure hA0
  have hcond : η ≤ ((D.stage1Law P)[|D.named q]).real (D.thePool ⁻¹' S) := by
    have hcr : ((D.stage1Law P)[|D.named q]).real (D.thePool ⁻¹' S)
        = ((D.stage1Law P).real (D.named q))⁻¹
          * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) := by
      rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [hcr]
    have h2 : (D.stage1Law P).real (D.named q) ≤ 1 := measureReal_le_one
    have h3 : 0 < (D.stage1Law P).real (D.named q) :=
      ENNReal.toReal_pos hA0 (measure_ne_top _ _)
    have h4 : 1 ≤ ((D.stage1Law P).real (D.named q))⁻¹ := (one_le_inv₀ h3).2 h2
    calc η ≤ 1 * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) := by rwa [one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 measureReal_nonneg
  rw [D.power_eq P q h0 h1]
  set pw : D.Stage1 → ℝ := fun ω => ∫ y, D.idealTest q α (D.thePool ω) y
      ∂D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω) with hpw
  have hae := D.tiltedLaw_univ_ae' P q
  have hpt : ∀ᵐ ω ∂(D.stage1Law P)[|D.named q],
      α + (D.thePool ⁻¹' S).indicator (fun _ => ε) ω ≤ pw ω := by
    filter_upwards [hae] with ω hω
    by_cases hs : ω ∈ D.thePool ⁻¹' S
    · rw [indicator_of_mem hs]; exact hgain _ hs hω
    · rw [indicator_of_notMem hs, add_zero]
      have hprob : IsProbabilityMeasure (D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω)) := ⟨hω⟩
      have := D.isProbabilityMeasure_keptLaw hω
      have h5 := D.power_le hG (D.abs_mean_le P q) hμ hω h0 h1 (ψ := fun _ => α) measurable_const
        (fun _ => ⟨h0.le, h1.le⟩) (by simp)
      simpa using h5
  have hpwi : Integrable pw ((D.stage1Law P)[|D.named q]) := by
    have hm := D.measurable_idealTest q h0 h1
    have hsm : StronglyMeasurable fun H => ∫ y, D.idealTest q α H y
        ∂D.tiltedKernel q (∫ z, D.score q z ∂P) H :=
      hm.stronglyMeasurable.integral_kernel_prod_right'
    refine Integrable.of_bound (hsm.comp_measurable D.measurable_thePool).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with ω hω
    have hprob : IsProbabilityMeasure (D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω)) := ⟨hω⟩
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans (by simp)
    unfold idealTest; split_ifs <;> simp
  calc α + ε * η ≤ α + ε * ((D.stage1Law P)[|D.named q]).real (D.thePool ⁻¹' S) := by
        have := mul_le_mul_of_nonneg_left hcond hε
        linarith
    _ = ∫ ω, (α + (D.thePool ⁻¹' S).indicator (fun _ => ε) ω) ∂(D.stage1Law P)[|D.named q] := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hS'),
          integral_indicator_const _ hS', smul_eq_mul, mul_comm ε]
        simp
    _ ≤ ∫ ω, pw ω ∂(D.stage1Law P)[|D.named q] :=
        integral_mono_ae ((integrable_const _).add ((integrable_const _).indicator hS')) hpwi hpt

/-- **Power bound with explicit constants.** -/
theorem power_gain {gbar : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (hgK : ∀ u, gbar u ≤ K)
    (hG : D.tiltLaw = scaledTilt gbar D.ℓ) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ)
    (hm : 0 < D.m) {c b w₁ w₂ w₃ : ℝ} (hc : 0 < c)
    -- the mean score is positive and small
    (hμ0 : 0 < ∫ z, D.score q z ∂P) (hμ1 : ∫ z, D.score q z ∂P ≤ 1 / 2)
    (hβ : ∫ z, D.score q z ∂P < ∫ z, D.score q z ^ 2 ∂P)
    (hβ2 : (∫ z, D.score q z ∂P) ^ 2 / (∫ z, D.score q z ^ 2 ∂P) ≤ 1 / 2)
    -- the search file is large compared with `c` and `m`
    (hn : 0 < (D.n : ℝ) - c - 3 * D.m)
    (hb : D.m * ((2 * c + 4 * D.m) / (D.n - c - 3 * D.m)) ≤ b)
    -- the expected number of rejected rows times the mean score is of order one
    (hw0 : 0 < w₁) (hw₁ : w₁ ≤ D.m * (D.ℓ / (1 + D.ℓ)) / 2 * ∫ z, D.score q z ∂P)
    (hw₂ : D.m * (∫ z, D.score q z ∂P) ≤ w₂)
    (hw₃ : (D.n + D.m : ℕ) * (2 * ((∫ z, D.score q z ∂P) ^ 2 / ∫ z, D.score q z ^ 2 ∂P)) ≤ w₃)
    -- the exceptional pools have small probability
    (hsmall : D.n / c ^ 2 + 4 / (D.m * (D.ℓ / (1 + D.ℓ)) ^ 2) ≤ ρ / 4)
    (hρ : ρ ≤ (D.stage1Law (nullNextTo P (D.score q))).real (D.named q)) :
    α + min α (1 - α) * (w₁ * Real.exp (-(3 * w₂))) * (ρ / 4) / (8 * (Real.exp b * K))
        * ((ρ / 2) ^ 2 * Real.exp (-w₃)) ≤ D.power P q α := by
  have hl := D.ℓ_pos
  set μ := ∫ z, D.score q z ∂P with hμdef
  set β := ∫ z, D.score q z ^ 2 ∂P with hβdef
  have hβ0 : 0 < β := hμ0.trans hβ
  have hμβ : |μ| < β := by rwa [abs_of_pos hμ0]
  have hμ2 : μ ^ 2 < β := by nlinarith
  obtain ⟨hprob, hmean, -⟩ := nullNextTo_eq P (D.score_measurable q) (D.score_mem q) hμβ hμ2
  have hdom := D.sqDom_stage1 (sqDom_nullNextTo P (D.score_measurable q) (D.score_mem q) hμβ hμ2)
  have hac : D.tiltLaw ≪ volume := by rw [hG]; exact scaledTilt_ac _ _
  set r := D.m * (D.ℓ / (1 + D.ℓ)) / 2 with hr
  set S : Set (Multiset 𝒵) := {H | D.Good q (c + D.m) r (ρ / 4) H} with hS
  have hSm : MeasurableSet S := D.measurableSet_good q _ _ _
  have hBm : MeasurableSet (D.named q ∩ D.thePool ⁻¹' S) :=
    (D.measurableSet_named q).inter (D.measurable_thePool hSm)
  -- good pools under the null
  have hgood := D.named_good (nullNextTo P (D.score q)) q hmean hm (p₀ := ρ / 4) hc (by positivity) hρ
  have hgood' : ρ / 2 ≤ (D.stage1Law (nullNextTo P (D.score q))).real
      (D.named q ∩ D.thePool ⁻¹' S) := le_trans (by linarith) hgood
  -- good pools under `P`
  have hPgood : (ρ / 2) ^ 2 * Real.exp (-w₃) ≤ (D.stage1Law P).real
      (D.named q ∩ D.thePool ⁻¹' S) := by
    have h1 := hdom.measure hBm
    set y := μ ^ 2 / β with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : 0 < 1 - y := by linarith
    have h2 : (D.stage1Law (nullNextTo P (D.score q))).real (D.named q ∩ D.thePool ⁻¹' S) ^ 2
        ≤ (1 / (1 - y)) ^ (D.n + D.m) * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) := by
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity)] at h3
      exact h3
    have h4 : (1 / (1 - y)) ^ (D.n + D.m) ≤ Real.exp w₃ := by
      refine le_trans ?_ (Real.exp_le_exp.2 hw₃)
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [one_div, ← inv_inv (Real.exp (2 * y)), ← Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (exp_neg_le hy0 hβ2)
    have h5 : (ρ / 2) ^ 2 ≤ Real.exp w₃ * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) :=
      (pow_le_pow_left₀ (by positivity) hgood' 2).trans
        (h2.trans (mul_le_mul_of_nonneg_right h4 measureReal_nonneg))
    calc (ρ / 2) ^ 2 * Real.exp (-w₃)
        ≤ Real.exp w₃ * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) * Real.exp (-w₃) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp w₃ * Real.exp (-w₃) * (D.stage1Law P).real (D.named q ∩ D.thePool ⁻¹' S) := by
          ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hmin : 0 ≤ min α (1 - α) := le_min hα0.le (by linarith)
  refine D.power_ge_of_good P q hac hμ0 hα0 hα1 (by positivity) (by positivity) hSm ?_ hPgood
  -- the gain for a good pool
  rintro H ⟨⟨hH1, hH2⟩, hH3, hH4, hH5⟩ hH
  set d := Multiset.card H - D.n with hd
  have hdm : (d : ℝ) ≤ D.m := by exact_mod_cast hH2
  have hcard : (D.n : ℝ) ≤ Multiset.card H := by exact_mod_cast hH1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hden : (D.n : ℝ) - c - 3 * D.m ≤ (Multiset.card H : ℝ) - (c + D.m) - 2 * (d : ℝ) := by
    linarith
  have hbd : (d : ℝ) * ((2 * (c + D.m) + 2 * (d : ℝ))
      / ((Multiset.card H : ℝ) - (c + D.m) - 2 * (d : ℝ))) ≤ b := by
    refine le_trans ?_ hb
    refine mul_le_mul hdm ?_ (div_nonneg (by positivity) (hn.le.trans hden)) (by positivity)
    exact div_le_div₀ (by positivity) (by linarith) hn hden
  set L := 1 / (ρ / 4) * (Real.exp b * (K / D.ℓ)) with hL
  have hL0 : 0 < L := by positivity
  have hdens : ∀ a b' : ℝ, D.keptLaw q H {y | y.1.1 ∈ Icc a b'} ≤ ENNReal.ofReal (L * (b' - a)) := by
    intro a b'
    have h1 := D.proposalLaw_tilt_le (D.score_mem q) hH1 hH3 (hn.trans_le hden) hbd
      (measurableSet_Icc (a := a) (b := b'))
    have h2 := D.keptLaw_tilt_le q measurableSet_Icc h1 (by positivity : 0 < ρ / 4) hH5
    refine h2.trans ?_
    rw [hG]
    calc ENNReal.ofReal (1 / (ρ / 4)) * (ENNReal.ofReal (Real.exp b)
          * scaledTilt gbar D.ℓ (Icc a b'))
        ≤ ENNReal.ofReal (1 / (ρ / 4)) * (ENNReal.ofReal (Real.exp b)
          * ENNReal.ofReal (K / D.ℓ * (b' - a))) :=
          mul_le_mul_right (mul_le_mul_right (scaledTilt_Icc_le hgK hK.le hl a b') _) _
      _ = ENNReal.ofReal (L * (b' - a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), hL]
          congr 1; ring
  have hgain := D.ideal_gain hac hH hα0 hα1 hμ0 hμ1 hL0 hdens rfl
  set w := ((D.m - (Multiset.card H - D.n) : ℕ) : ℝ) * μ with hw
  have hw1 : w₁ ≤ w := hw₁.trans (mul_le_mul_of_nonneg_right hH4 hμ0.le)
  have hw2 : w ≤ w₂ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hμ0.le) hw₂
    exact_mod_cast Nat.sub_le _ _
  refine le_trans ?_ hgain
  have h6 : w₁ * Real.exp (-(3 * w₂)) ≤ w * (Real.exp (-(2 * w)) * Real.exp (-w)) := by
    rw [← Real.exp_add]
    refine mul_le_mul hw1 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (hw0.le.trans hw1)
  have e : min α (1 - α) * (w * Real.exp (-(2 * w)) / D.ℓ) / (8 * L) * Real.exp (-w)
      = min α (1 - α) * (w * (Real.exp (-(2 * w)) * Real.exp (-w))) * (ρ / 4)
        / (8 * (Real.exp b * K)) := by
    rw [hL]; field_simp
  rw [e]
  have h7 := mul_le_mul_of_nonneg_left h6 hmin
  have h8 : min α (1 - α) * (w₁ * Real.exp (-(3 * w₂))) * (ρ / 4) / (8 * (Real.exp b * K))
      ≤ min α (1 - α) * (w * (Real.exp (-(2 * w)) * Real.exp (-w))) * (ρ / 4)
        / (8 * (Real.exp b * K)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (by positivity)) (by positivity)
  linarith

end PriceOfDiscovery.Design
