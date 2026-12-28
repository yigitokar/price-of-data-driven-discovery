import PriceOfDiscovery.Gain
import PriceOfDiscovery.Definitions4
import PriceOfDiscovery.Abstract

/-!
# The null `P₀` next to `P`

`P₀` is a probability law with mean score zero, and its likelihood ratio has second moment
`1/(1 - μ²/β)`, `β = E_P X²`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

section
variable {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) [IsProbabilityMeasure P] {x : 𝒵 → ℝ}

/-- For `|μ| < β` (true for large `N`) `nullNextTo` is the paper's `P₀`: exact density,
probability law, mean zero. -/
theorem nullNextTo_eq (hx : Measurable x) (hx1 : ∀ z, x z ∈ Icc (-1 : ℝ) 1)
    (hb : |∫ z, x z ∂P| < ∫ z, x z ^ 2 ∂P) (hc : (∫ z, x z ∂P) ^ 2 < ∫ z, x z ^ 2 ∂P) :
    IsProbabilityMeasure (nullNextTo P x) ∧ ∫ z, x z ∂(nullNextTo P x) = 0 ∧
    nullNextTo P x = P.withDensity fun z => ENNReal.ofReal
      ((1 - (∫ z, x z ∂P) * x z / ∫ z, x z ^ 2 ∂P) / (1 - (∫ z, x z ∂P) ^ 2 / ∫ z, x z ^ 2 ∂P)) := by
  set μ := ∫ z, x z ∂P with hμ
  set β := ∫ z, x z ^ 2 ∂P with hβ
  have hβ0 : 0 < β := (abs_nonneg _).trans_lt hb
  have hab : ∀ z, |x z| ≤ 1 := fun z => abs_le.2 (hx1 z)
  have hi : Integrable x P := (integrable_const (1:ℝ)).mono' hx.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using hab z)
  have hi2 : Integrable (fun z => x z ^ 2) P := (integrable_const (1:ℝ)).mono'
    (hx.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hab z))
  have hpos : ∀ z, 0 ≤ 1 - μ * x z / β := fun z => by
    have h1 : μ * x z ≤ |μ| := by
      calc μ * x z ≤ |μ * x z| := le_abs_self _
        _ = |μ| * |x z| := abs_mul _ _
        _ ≤ |μ| * 1 := mul_le_mul_of_nonneg_left (hab z) (abs_nonneg _)
        _ = |μ| := mul_one _
    have : μ * x z / β ≤ 1 := (div_le_one hβ0).2 (h1.trans hb.le)
    linarith
  have hid : Integrable (fun z => 1 - μ * x z / β) P :=
    (integrable_const _).sub ((hi.const_mul μ).div_const β)
  have hm : ∫ z, (1 - μ * x z / β) ∂P = 1 - μ ^ 2 / β := by
    rw [integral_sub (integrable_const _) ((hi.const_mul μ).div_const β), integral_div,
      integral_const_mul]
    simp [← hμ, sq]
  have hM : 0 < 1 - μ ^ 2 / β := by
    have := (div_lt_one hβ0).2 hc
    linarith
  have hmass : (P.withDensity fun z => ENNReal.ofReal (1 - μ * x z / β)) univ
      = ENNReal.ofReal (1 - μ ^ 2 / β) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hid (ae_of_all _ hpos), hm]
  have hmeas : Measurable fun z => ENNReal.ofReal (1 - μ * x z / β) :=
    (measurable_const.sub ((hx.const_mul μ).div_const β)).ennreal_ofReal
  have he : nullNextTo P x = P.withDensity fun z => ENNReal.ofReal
      ((1 - μ * x z / β) / (1 - μ ^ 2 / β)) := by
    unfold nullNextTo normalize
    rw [hmass, ← withDensity_smul _ hmeas]
    congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hM, ENNReal.div_eq_inv_mul]
  refine ⟨⟨?_⟩, ?_, he⟩
  · unfold nullNextTo normalize
    rw [Measure.smul_apply, hmass, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top
  · have hmd : Measurable fun z => ENNReal.ofReal ((1 - μ * x z / β) / (1 - μ ^ 2 / β)) := by
      fun_prop
    rw [he, integral_withDensity_eq_integral_toReal_smul hmd
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    have : ∀ z, (ENNReal.ofReal ((1 - μ * x z / β) / (1 - μ ^ 2 / β))).toReal • x z
        = (x z - μ / β * x z ^ 2) / (1 - μ ^ 2 / β) := fun z => by
      rw [ENNReal.toReal_ofReal (div_nonneg (hpos z) hM.le), smul_eq_mul]; ring
    simp only [this]
    rw [integral_div, integral_sub hi (hi2.const_mul _), integral_const_mul, ← hμ, ← hβ,
      div_mul_cancel₀ _ hβ0.ne', sub_self, zero_div]

/-- Second moment of the likelihood ratio, as a comparison of laws. -/
lemma sqDom_nullNextTo (hx : Measurable x) (hx1 : ∀ z, x z ∈ Icc (-1 : ℝ) 1)
    (hb : |∫ z, x z ∂P| < ∫ z, x z ^ 2 ∂P) (hc : (∫ z, x z ∂P) ^ 2 < ∫ z, x z ^ 2 ∂P) :
    SqDom (ENNReal.ofReal (1 / (1 - (∫ z, x z ∂P) ^ 2 / ∫ z, x z ^ 2 ∂P))) (nullNextTo P x) P := by
  have he := (nullNextTo_eq P hx hx1 hb hc).2.2
  set μ := ∫ z, x z ∂P with hμ
  set β := ∫ z, x z ^ 2 ∂P with hβ
  have hβ0 : 0 < β := (abs_nonneg _).trans_lt hb
  have hab : ∀ z, |x z| ≤ 1 := fun z => abs_le.2 (hx1 z)
  have hi : Integrable x P := (integrable_const (1:ℝ)).mono' hx.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using hab z)
  have hi2 : Integrable (fun z => x z ^ 2) P := (integrable_const (1:ℝ)).mono'
    (hx.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hab z))
  have hM : 0 < 1 - μ ^ 2 / β := by
    have := (div_lt_one hβ0).2 hc
    linarith
  have hpos : ∀ z, 0 ≤ 1 - μ * x z / β := fun z => by
    have h1 : μ * x z ≤ |μ| := by
      calc μ * x z ≤ |μ * x z| := le_abs_self _
        _ = |μ| * |x z| := abs_mul _ _
        _ ≤ |μ| * 1 := mul_le_mul_of_nonneg_left (hab z) (abs_nonneg _)
        _ = |μ| := mul_one _
    have : μ * x z / β ≤ 1 := (div_le_one hβ0).2 (h1.trans hb.le)
    linarith
  have hmd : Measurable fun z => ENNReal.ofReal ((1 - μ * x z / β) / (1 - μ ^ 2 / β)) := by
    fun_prop
  have h := sqDom_withDensity P hmd
  rw [← he] at h
  have e : ∫⁻ z, ENNReal.ofReal ((1 - μ * x z / β) / (1 - μ ^ 2 / β)) ^ 2 ∂P
      = ENNReal.ofReal (1 / (1 - μ ^ 2 / β)) := by
    have h1 : ∀ z, ENNReal.ofReal ((1 - μ * x z / β) / (1 - μ ^ 2 / β)) ^ 2
        = ENNReal.ofReal ((1 - 2 * μ / β * x z + μ ^ 2 / β ^ 2 * x z ^ 2) / (1 - μ ^ 2 / β) ^ 2) := by
      intro z
      rw [← ENNReal.ofReal_pow (div_nonneg (hpos z) hM.le)]
      congr 1
      field_simp
      ring
    simp only [h1]
    have hi3 : Integrable (fun z => 1 - 2 * μ / β * x z + μ ^ 2 / β ^ 2 * x z ^ 2) P :=
      ((integrable_const _).sub (hi.const_mul _)).add (hi2.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi3.div_const _) (ae_of_all _ fun z => by
      have : 1 - 2 * μ / β * x z + μ ^ 2 / β ^ 2 * x z ^ 2 = (1 - μ * x z / β) ^ 2 := by
        field_simp; ring
      change 0 ≤ (1 - 2 * μ / β * x z + μ ^ 2 / β ^ 2 * x z ^ 2) / (1 - μ ^ 2 / β) ^ 2
      rw [this]; positivity)]
    congr 1
    have hi4 : Integrable (fun z => 1 - 2 * μ / β * x z) P := (integrable_const _).sub (hi.const_mul _)
    rw [integral_div, integral_add hi4 (hi2.const_mul _),
      integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const_mul,
      ← hμ, ← hβ]
    have h2 : ∫ _z : 𝒵, (1 : ℝ) ∂P = 1 := by simp
    rw [h2, div_eq_div_iff (by positivity) hM.ne']
    field_simp
    ring
  rwa [e] at h

end

end PriceOfDiscovery
