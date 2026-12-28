import Mathlib

/-!
# A quantitative Neyman–Pearson gain, and a second-moment comparison of laws
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

section Gain

variable {Y : Type*} [MeasurableSpace Y]

/-- A variable whose law has density at most `L` is not concentrated near any point. -/
lemma spread (Q : Measure Y) [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : 0 < L)
    (hd : ∀ a b : ℝ, Q (f ⁻¹' Icc a b) ≤ ENNReal.ofReal (L * (b - a))) (c : ℝ)
    (hi : Integrable (fun y => |f y - c|) Q) : 1 / (8 * L) ≤ ∫ y, |f y - c| ∂Q := by
  set δ := 1 / (4 * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hms : MeasurableSet (f ⁻¹' Icc (c - δ) (c + δ)) := hf measurableSet_Icc
  have h1 : Q.real (f ⁻¹' Icc (c - δ) (c + δ)) ≤ 1 / 2 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((hd _ _).trans (le_of_eq ?_))
    congr 1
    rw [hδ]; field_simp; ring
  have h2 : 1 / 2 ≤ Q.real (f ⁻¹' Icc (c - δ) (c + δ))ᶜ := by
    rw [measureReal_compl hms]
    have : Q.real univ = 1 := by simp
    linarith
  calc 1 / (8 * L) = δ * (1 / 2) := by rw [hδ]; field_simp; norm_num
    _ ≤ δ * Q.real (f ⁻¹' Icc (c - δ) (c + δ))ᶜ := mul_le_mul_of_nonneg_left h2 hδ0.le
    _ = ∫ y, (f ⁻¹' Icc (c - δ) (c + δ))ᶜ.indicator (fun _ => δ) y ∂Q := by
        rw [integral_indicator_const _ hms.compl, smul_eq_mul, mul_comm]
    _ ≤ ∫ y, |f y - c| ∂Q := by
        refine integral_mono ((integrable_const δ).indicator hms.compl) hi fun y => ?_
        by_cases hy : y ∈ (f ⁻¹' Icc (c - δ) (c + δ))ᶜ
        · simp only [indicator_of_mem hy]
          by_contra hlt
          have := abs_lt.1 (not_le.1 hlt)
          exact hy ⟨by linarith [this.1], by linarith [this.2]⟩
        · simp only [indicator_of_notMem hy]
          exact abs_nonneg _

/-- Let `φ = 1{f < c}` have mean `α` under `Q` and let `g` decrease at rate at least `κ`.  Then
reweighting by `g` raises the mean of `φ` by a definite amount. -/
lemma tilt_gain (Q : Measure Y) [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) {a b c α κ L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hsupp : ∀ᵐ y ∂Q, f y ∈ Icc a b) (hc : c ∈ Icc a b)
    (hgR : ∀ t ∈ Icc a b, g t ∈ Icc 0 R)
    (hslope : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → κ * (t' - t) ≤ g t - g t')
    (hφ : Q.real {y | f y < c} = α)
    (hd : ∀ a b : ℝ, Q (f ⁻¹' Icc a b) ≤ ENNReal.ofReal (L * (b - a))) :
    α * (∫ y, g (f y) ∂Q) + min α (1 - α) * κ / (8 * L)
      ≤ ∫ y, g (f y) * (if f y < c then 1 else 0) ∂Q := by
  have hms : MeasurableSet {y | f y < c} := measurableSet_lt hf measurable_const
  have hφm : Measurable fun y => (if f y < c then (1 : ℝ) else 0) :=
    Measurable.ite hms measurable_const measurable_const
  have hφi : ∫ y, (if f y < c then (1 : ℝ) else 0) ∂Q = α := by
    rw [← hφ, ← integral_indicator_one hms]
    rfl
  have hgi : Integrable (fun y => g (f y)) Q := by
    refine Integrable.of_bound (hg.comp hf).aestronglyMeasurable R ?_
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hgR _ hy).1]
    exact (hgR _ hy).2
  have hφint : Integrable (fun y => (if f y < c then (1 : ℝ) else 0)) Q :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      split_ifs <;> simp)
  have hgφ : Integrable (fun y => g (f y) * (if f y < c then 1 else 0)) Q := by
    refine Integrable.of_bound ((hg.comp hf).mul hφm).aestronglyMeasurable R ?_
    filter_upwards [hsupp] with y hy
    have h1 := hgR _ hy
    split_ifs
    · rw [mul_one, Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2
    · rw [mul_zero, norm_zero]; exact h1.1.trans h1.2
  have habs : Integrable (fun y => |f y - c|) Q := by
    refine Integrable.of_bound (hf.sub measurable_const).abs.aestronglyMeasurable (b - a) ?_
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hy.1, hy.2, hc.1, hc.2]
  have hsp := spread Q hf hL hd c habs
  have hmin0 : 0 ≤ min α (1 - α) := le_min hα0.le (by linarith)
  have key : ∫ y, min α (1 - α) * κ * |f y - c| ∂Q
      ≤ ∫ y, (g (f y) * (if f y < c then 1 else 0) - α * g (f y)
          - (g c * (if f y < c then 1 else 0) - α * g c)) ∂Q := by
    refine integral_mono_ae (habs.const_mul _)
      ((hgφ.sub (hgi.const_mul α)).sub ((hφint.const_mul _).sub (integrable_const _))) ?_
    filter_upwards [hsupp] with y hy
    by_cases h : f y < c
    · have h1 := hslope _ hy _ hc h.le
      have h2 : κ * |f y - c| ≤ g (f y) - g c := by
        rw [abs_of_nonpos (by linarith)]; linarith
      have h3 : 0 ≤ κ * |f y - c| := by positivity
      simp only [h, if_true]
      calc min α (1 - α) * κ * |f y - c| = min α (1 - α) * (κ * |f y - c|) := by ring
        _ ≤ (1 - α) * (κ * |f y - c|) := mul_le_mul_of_nonneg_right (min_le_right _ _) h3
        _ ≤ (1 - α) * (g (f y) - g c) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    · have h' : c ≤ f y := not_lt.1 h
      have h1 := hslope _ hc _ hy h'
      have h2 : κ * |f y - c| ≤ g c - g (f y) := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have h3 : 0 ≤ κ * |f y - c| := by positivity
      simp only [h, if_false]
      calc min α (1 - α) * κ * |f y - c| = min α (1 - α) * (κ * |f y - c|) := by ring
        _ ≤ α * (κ * |f y - c|) := mul_le_mul_of_nonneg_right (min_le_left _ _) h3
        _ ≤ α * (g c - g (f y)) := mul_le_mul_of_nonneg_left h2 hα0.le
        _ = _ := by ring
  have e1 : ∫ y, (g (f y) * (if f y < c then 1 else 0) - α * g (f y)
          - (g c * (if f y < c then 1 else 0) - α * g c)) ∂Q
      = (∫ y, g (f y) * (if f y < c then 1 else 0) ∂Q - ∫ y, α * g (f y) ∂Q)
        - (∫ y, g c * (if f y < c then 1 else 0) ∂Q - ∫ _y, α * g c ∂Q) := by
    rw [← integral_sub hgφ (hgi.const_mul α),
      ← integral_sub (hφint.const_mul _) (integrable_const _)]
    exact integral_sub (hgφ.sub (hgi.const_mul α)) ((hφint.const_mul _).sub (integrable_const _))
  rw [e1, integral_const_mul, integral_const_mul, integral_const_mul, hφi] at key
  have h5 : min α (1 - α) * κ / (8 * L) ≤ min α (1 - α) * κ * ∫ y, |f y - c| ∂Q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hsp (mul_nonneg hmin0 hκ)
  have h6 : ∫ _y : Y, α * g c ∂Q = α * g c := by simp
  rw [h6] at key
  linarith

/-- `(1 - xμ)^k` decreases at rate at least `kμ(1-μ)^k` on `[-1,1]`. -/
lemma slope_pow {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < 1) (k : ℕ) {x y : ℝ} (hy : y ≤ 1) (hxy : x ≤ y) :
    k * μ * (1 - μ) ^ k * (y - x) ≤ (1 - x * μ) ^ k - (1 - y * μ) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hb : 1 - μ ≤ 1 - y * μ := by nlinarith
    have hb0 : 0 ≤ 1 - μ := by linarith
    have hab : 1 - y * μ ≤ 1 - x * μ := by nlinarith
    have hyb : 0 ≤ 1 - y * μ := hb0.trans hb
    -- `a^(k+1) - b^(k+1) ≥ (k+1)(a-b) b^k`
    have key : ∀ j : ℕ, ((j : ℝ) + 1) * ((1 - x * μ) - (1 - y * μ)) * (1 - y * μ) ^ j
        ≤ (1 - x * μ) ^ (j + 1) - (1 - y * μ) ^ (j + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h2 : (1 - y * μ) ^ (j + 1) ≤ (1 - x * μ) ^ (j + 1) := pow_le_pow_left₀ hyb hab _
        have h3 := mul_le_mul_of_nonneg_left ih hyb
        have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)
        push_cast
        calc _ = (1 - y * μ) * (((j : ℝ) + 1) * ((1 - x * μ) - (1 - y * μ)) * (1 - y * μ) ^ j)
              + ((1 - x * μ) - (1 - y * μ)) * (1 - y * μ) ^ (j + 1) := by ring
          _ ≤ (1 - y * μ) * ((1 - x * μ) ^ (j + 1) - (1 - y * μ) ^ (j + 1))
              + ((1 - x * μ) - (1 - y * μ)) * (1 - x * μ) ^ (j + 1) := add_le_add h3 h4
          _ = _ := by ring
    refine le_trans ?_ (key k)
    have h5 : (1 - μ) ^ (k + 1) ≤ (1 - y * μ) ^ k :=
      (pow_le_pow_of_le_one hb0 (by linarith) (Nat.le_succ k)).trans (pow_le_pow_left₀ hb0 hb k)
    have h6 : 0 ≤ ((k : ℝ) + 1) * μ * (y - x) :=
      mul_nonneg (mul_nonneg (by positivity) h0) (sub_nonneg.2 hxy)
    have := mul_le_mul_of_nonneg_left h5 h6
    push_cast
    calc _ = ((k : ℝ) + 1) * μ * (y - x) * (1 - μ) ^ (k + 1) := by ring
      _ ≤ _ := this
      _ = _ := by ring

end Gain

/-! ## Second-moment comparison -/

section SqDom

/-- `ν₀` is dominated by `ν` in second moment with constant `c`: `(∫ F dν₀)² ≤ c ∫ F² dν`. -/
def SqDom {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) (ν₀ ν : Measure X) : Prop :=
  ∀ F : X → ℝ≥0∞, Measurable F → (∫⁻ x, F x ∂ν₀) ^ 2 ≤ c * ∫⁻ x, F x ^ 2 ∂ν

variable {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']

/-- Cauchy–Schwarz: the constant is the second moment of the density. -/
lemma sqDom_withDensity (ν : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    SqDom (∫⁻ x, f x ^ 2 ∂ν) (ν.withDensity f) ν := by
  intro F hF
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.two_two)
    hf.aemeasurable hF.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hF]
  calc (∫⁻ x, (f * F) x ∂ν) ^ 2
      ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) * (∫⁻ x, F x ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (∫⁻ x, f x ^ 2 ∂ν) * ∫⁻ x, F x ^ 2 ∂ν := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

lemma sqDom_self (ν : Measure X) [IsProbabilityMeasure ν] : SqDom 1 ν ν := by
  have h := sqDom_withDensity ν (f := fun _ => 1) measurable_const
  have e : ν.withDensity (fun _ => 1) = ν := withDensity_one
  rw [e] at h
  simpa using h

lemma SqDom.prod {c c' : ℝ≥0∞} {ν₀ ν : Measure X} {ν₀' ν' : Measure X'} [SFinite ν₀'] [SFinite ν']
    (h : SqDom c ν₀ ν) (h' : SqDom c' ν₀' ν') : SqDom (c * c') (ν₀.prod ν₀') (ν.prod ν') := by
  intro F hF
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ (hF.pow_const 2).aemeasurable]
  have hG : Measurable fun x => ∫⁻ y, F (x, y) ∂ν₀' := hF.lintegral_prod_right'
  calc (∫⁻ x, ∫⁻ y, F (x, y) ∂ν₀' ∂ν₀) ^ 2
      ≤ c * ∫⁻ x, (∫⁻ y, F (x, y) ∂ν₀') ^ 2 ∂ν := h _ hG
    _ ≤ c * ∫⁻ x, c' * ∫⁻ y, F (x, y) ^ 2 ∂ν' ∂ν :=
        mul_le_mul_right (lintegral_mono fun x => h' _ (hF.comp measurable_prodMk_left)) c
    _ = c * c' * ∫⁻ x, ∫⁻ y, F (x, y) ^ 2 ∂ν' ∂ν := by
        rw [lintegral_const_mul _ (hF.pow_const 2).lintegral_prod_right', mul_assoc]

lemma SqDom.map {c : ℝ≥0∞} {ν₀ ν : Measure X} (h : SqDom c ν₀ ν) {φ : X → X'} (hφ : Measurable φ) :
    SqDom c (ν₀.map φ) (ν.map φ) := by
  intro F hF
  rw [lintegral_map hF hφ, lintegral_map (hF.pow_const 2) hφ]
  exact h _ (hF.comp hφ)

lemma SqDom.pi {c : ℝ≥0∞} {ν₀ ν : Measure X} [SigmaFinite ν₀] [SigmaFinite ν] (h : SqDom c ν₀ ν)
    (d : ℕ) : SqDom (c ^ d) (Measure.pi fun _ : Fin d => ν₀) (Measure.pi fun _ : Fin d => ν) := by
  induction d with
  | zero =>
    intro F _
    have e : ∀ ρ : Measure X, (Measure.pi fun _ : Fin 0 => ρ) = Measure.dirac (fun i => i.elim0) :=
      fun ρ => Measure.pi_of_empty _ _
    rw [e, e, lintegral_dirac, lintegral_dirac, pow_zero, one_mul]
  | succ d ih =>
    have h1 := (h.prod ih).map (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm.measurable
    rw [((measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν₀) 0).symm _).map_eq,
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν) 0).symm _).map_eq] at h1
    rwa [pow_succ']

lemma SqDom.measure {c : ℝ≥0∞} {ν₀ ν : Measure X} (h : SqDom c ν₀ ν) {B : Set X}
    (hB : MeasurableSet B) : ν₀ B ^ 2 ≤ c * ν B := by
  have h1 := h (B.indicator 1) (measurable_one.indicator hB)
  rw [lintegral_indicator_one hB] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [← lintegral_indicator_one hB]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B <;> simp [hx]

end SqDom

end PriceOfDiscovery
