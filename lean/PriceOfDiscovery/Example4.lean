import PriceOfDiscovery.Theorem4d
import PriceOfDiscovery.Sanity

/-!
# Theorem 4(d) is not empty: a concrete sequence that meets all its hypotheses

Rows are tosses of a coin with values `±1` and mean `min(1, 1/√N)`, `m = ⌊√N⌋`, `ℓ = 1`, the tilt is
uniform on `[-1,1]`, and the agent always asks the question.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace PriceOfDiscovery.Example4

noncomputable def gb : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun _ => 1 / 2
lemma gb_meas : Measurable gb := measurable_const.indicator measurableSet_Icc
lemma gb_nn (u : ℝ) : 0 ≤ gb u := indicator_nonneg (fun _ _ => by norm_num) u
lemma gb_le (u : ℝ) : gb u ≤ 1 / 2 := by
  unfold gb; by_cases h : u ∈ Icc (-1 : ℝ) 1 <;> simp [h]
lemma gb_zero (u : ℝ) (h : u ∉ Icc (-1 : ℝ) 1) : gb u = 0 := indicator_of_notMem h _
lemma gb_int : ∫ u, gb u = 1 := by
  unfold gb
  rw [integral_indicator measurableSet_Icc]
  simp
  norm_num

/-- mean of the coin at `N` -/
noncomputable def mn (N : ℕ) : ℝ := min 1 (√N)⁻¹
lemma mn0 (N : ℕ) : 0 ≤ mn N := le_min zero_le_one (by positivity)
lemma mn1 (N : ℕ) : mn N ≤ 1 := min_le_left _ _
noncomputable def Pc (N : ℕ) : Measure Bool :=
  ENNReal.ofReal ((1 + mn N) / 2) • Measure.dirac true
    + ENNReal.ofReal ((1 - mn N) / 2) • Measure.dirac false
instance (N : ℕ) : IsProbabilityMeasure (Pc N) := ⟨by
  have := mn0 N; have := mn1 N
  simp only [Pc, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num
  ring_nf⟩
def Xc : Bool → ℝ := fun b => if b then 1 else -1
lemma int_Pc (N : ℕ) (f : Bool → ℝ) :
    ∫ z, f z ∂Pc N = (1 + mn N) / 2 * f true + (1 - mn N) / 2 * f false := by
  have := mn0 N; have := mn1 N
  unfold Pc
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
lemma mean_c (N : ℕ) : ∫ z, Xc z ∂Pc N = mn N := by rw [int_Pc]; simp [Xc]; ring
lemma sq_c (N : ℕ) : ∫ z, Xc z ^ 2 ∂Pc N = 1 := by rw [int_Pc]; simp [Xc]; ring

lemma sqrt_top : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma h_m : Tendsto (fun N : ℕ => ((⌊√(N : ℝ)⌋₊ : ℕ) : ℝ) / √N) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp sqrt_top
lemma h_h : Tendsto (fun N : ℕ => (∫ z, Xc z ∂Pc N) * √N / 1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  rw [mean_c, mn, min_eq_right (inv_le_one_of_one_le₀ h1), div_one,
    inv_mul_cancel₀ (by positivity)]

lemma tilt_ok : IsProbabilityMeasure (scaledTilt gb 1) ∧ scaledTilt gb 1 (Icc (-1) 1)ᶜ = 0 := by
  have h := Design.tilt_of_density (ℓ := 1) (g := gb) gb_nn gb_zero gb_int
  have e : scaledTilt gb 1 = volume.withDensity fun t => ENNReal.ofReal (gb t) := by
    unfold scaledTilt; simp
  rw [e]; exact ⟨h.1, h.2.1⟩

noncomputable def Dc (N : ℕ) : Design Bool Unit Unit where
  n := N - ⌊√(N : ℝ)⌋₊
  m := ⌊√(N : ℝ)⌋₊
  ℓ := 1
  ℓ_pos := one_pos
  ℓ_le_one := le_rfl
  tiltLaw := scaledTilt gb 1
  tiltLaw_prob := tilt_ok.1
  tiltLaw_support := tilt_ok.2
  seedLaw := Measure.dirac ()
  seedLaw_prob := inferInstance
  score := fun _ => Xc
  score_measurable := fun _ => measurable_of_countable _
  score_mem := fun _ b => by cases b <;> simp [Xc]
  agent := fun _ => some ()
  agent_measurable := fun _ => by simp

/-- For large `N` the design `Dc N` meets every constraint of `theorem4d`, with `ρ = 1`. -/
theorem premises : ∀ᶠ N in atTop, (Dc N).n + (Dc N).m = N ∧
    1 ≤ ((Dc N).stage1Law (nullNextTo (Pc N) Xc)).real ((Dc N).named ()) := by
  filter_upwards [eventually_ge_atTop 2] with N h2
  have hs : (1 : ℝ) < √N := by rw [Real.lt_sqrt zero_le_one]; norm_num; exact_mod_cast h2
  have hlt : mn N < 1 := (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ hs)
  have hP := (nullNextTo_eq (Pc N) (x := Xc) (measurable_of_countable _)
    (fun b => by cases b <;> simp [Xc])
    (by rw [mean_c, sq_c, abs_of_nonneg (mn0 N)]; exact hlt)
    (by rw [mean_c, sq_c]; exact pow_lt_one₀ (mn0 N) hlt two_ne_zero)).1
  refine ⟨?_, ?_⟩
  · change N - ⌊√(N : ℝ)⌋₊ + ⌊√(N : ℝ)⌋₊ = N
    refine Nat.sub_add_cancel (Nat.floor_le_of_le ?_)
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  · have hu : (Dc N).named () = univ := by ext ω; simp [Design.named, Design.answer, Dc]
    have : IsProbabilityMeasure ((Dc N).stage1Law (nullNextTo (Pc N) Xc)) := by
      unfold Design.stage1Law; infer_instance
    rw [hu]; simp

/-- All hypotheses of `theorem4d` are met by a coin sequence and an agent that
always asks, so the theorem gives a bound on real designs. -/
theorem applies {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ ε > 0, ∀ᶠ N in atTop, α + ε ≤ (Dc N).power (Pc N) () α := by
  obtain ⟨ε, he, H⟩ := theorem4d (𝒵 := fun _ => Bool) gb_meas gb_nn gb_le gb_zero gb_int h0 h1
    (ρ := 1) one_pos le_rfl (C := 1) one_pos (ℓ₀ := 1) one_pos (s := 1) one_pos (h := 1) one_pos
    (fun N => ⌊√(N : ℝ)⌋₊) (fun _ => 1) Pc (fun _ => Xc) h_m tendsto_const_nhds
    (by simp only [sq_c]; simp) h_h
  refine ⟨ε, he, ?_⟩
  filter_upwards [H, premises] with N hN hp
  exact hN Unit Unit (Dc N) () hp.1 rfl rfl rfl rfl hp.2

end PriceOfDiscovery.Example4
