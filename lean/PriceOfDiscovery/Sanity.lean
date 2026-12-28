import PriceOfDiscovery.Theorem2

/-!
# Checks that the statements are not empty

Lean gives default values to undefined expressions.  These lemmas exclude that the theorems hold
because of such defaults.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]

section
variable [Countable 𝒬] (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)

/-- Conditioning on the pool is conditioning on a genuine sub-σ-algebra. -/
lemma poolInfo_le (B : ℕ) :
    D.poolInfo B ≤ (inferInstance : MeasurableSpace (D.Stage1 × D.Stage2 B)) :=
  (D.measurable_thePool.comp measurable_fst).comap_le

lemma poolInfoW_le : D.poolInfoW ≤ (inferInstance : MeasurableSpace (D.Stage1 × ℝ)) :=
  (D.measurable_thePool.comp measurable_fst).comap_le

/-- The pool has `n + d` rows, `d` the number of accepted rows; so `d` is a function of the pool
and the natural-number subtractions in `ratio` and `rawK` are never truncated. -/
lemma card_thePool (ω : D.Stage1) : Multiset.card (D.thePool ω)
    = D.n + (D.accepted (D.scoreOf (D.answer ω)) ω.2.1 ω.2.2).card := by
  simp [thePool, poolWith, pool]

lemma card_accepted_le (x : 𝒵 → ℝ) (t : ℝ) (r : Fin D.m → 𝒵 × ℝ) :
    (D.accepted x t r).card ≤ D.m := by
  simpa using Finset.card_le_univ (D.accepted x t r)

/-- If the question is asked with positive probability, the experiment given `A` is a genuine
probability law, also after the reruns. -/
lemma isProbabilityMeasure_full (hA : D.stage1Law P (D.named q) ≠ 0) (B : ℕ) :
    IsProbabilityMeasure ((D.fullLaw P B)[|D.namedFull q B]) := by
  have : IsProbabilityMeasure ((D.stage1Law P)[|D.named q]) := cond_isProbabilityMeasure hA
  rw [D.fullLaw_cond P q B]
  constructor
  rw [Measure.compProd_apply MeasurableSet.univ, lintegral_congr_ae (g := fun _ => 1)]
  · simp
  · filter_upwards [D.tiltedLaw_univ_ae' P q] with ω hω
    rw [preimage_univ]
    exact D.proposalsKernel_univ q B hω

/-- For almost every pool given `A`, `K_{H,d}` and `K^A_{H,d}` are genuine probability laws. -/
lemma laws_ae : ∀ᵐ H ∂((D.stage1Law P)[|D.named q]).map D.thePool,
    IsProbabilityMeasure (D.proposalLaw (D.score q) H) ∧ IsProbabilityMeasure (D.keptLaw q H) := by
  filter_upwards [D.tiltedLaw_univ_ae P q] with H hH
  exact ⟨D.isProbabilityMeasure_proposalLaw hH, D.isProbabilityMeasure_keptLaw hH⟩

end

/-! ## The tilt of the paper: a density on `[-ℓ, ℓ]` -/

/-- If `g ≥ 0` vanishes outside `[-ℓ,ℓ]` and integrates to one, `g(λ)dλ` satisfies everything that
is asked of the law of the tilt, in `Design` and in part (c).  Boundedness of `g` is not needed. -/
lemma tilt_of_density {ℓ : ℝ} {g : ℝ → ℝ} (h0 : ∀ t, 0 ≤ g t)
    (hs : ∀ t, t ∉ Icc (-ℓ) ℓ → g t = 0) (h1 : ∫ t, g t = 1) :
    IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (g t)) ∧
    (volume.withDensity fun t => ENNReal.ofReal (g t)) (Icc (-ℓ) ℓ)ᶜ = 0 ∧
    (volume.withDensity fun t => ENNReal.ofReal (g t)) ≪ volume := by
  have hi : Integrable g := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  refine ⟨⟨?_⟩, ?_, withDensity_absolutelyContinuous _ _⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]
  · rw [withDensity_apply _ measurableSet_Icc.compl,
      setLIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => 0) fun t ht => by
        change ENNReal.ofReal (g t) = 0
        rw [hs t ht, ENNReal.ofReal_zero]]
    simp

/-! ## A concrete instance -/

/-- The uniform law on `[-1,1]`. -/
noncomputable def uniformTilt : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure uniformTilt := ⟨by
  simp only [uniformTilt, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma uniformTilt_ac : uniformTilt ≪ volume :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

/-- Two rows in the search file, two secret rows, rows with score `±1`, `ℓ = 1`, uniform tilt, and
an agent that names the question if the first row of its file has score `1`. -/
noncomputable def example₀ : Design Bool Unit Unit where
  n := 2
  m := 2
  ℓ := 1
  ℓ_pos := one_pos
  ℓ_le_one := le_rfl
  tiltLaw := uniformTilt
  tiltLaw_prob := inferInstance
  tiltLaw_support := by
    simp only [uniformTilt, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply measurableSet_Icc.compl]; simp
  seedLaw := Measure.dirac ()
  seedLaw_prob := inferInstance
  score := fun _ b => if b then 1 else -1
  score_measurable := fun _ => measurable_of_countable _
  score_mem := fun _ b => by cases b <;> simp
  agent := fun y => if y.1 0 then some () else none
  agent_measurable := fun _ => by
    have h : Measurable fun y : (Fin 2 → Bool) × Unit => y.1 0 := by fun_prop
    have := h (measurableSet_singleton true)
    convert this using 1
    ext y
    simp

/-- In the example the question is asked with probability `P {true}`. -/
lemma example₀_named (P : Measure Bool) [IsProbabilityMeasure P] :
    example₀.stage1Law P (example₀.named ()) = P {true} := by
  have h1 : example₀.named () = Prod.fst ⁻¹' (Prod.fst ⁻¹' ((fun S : Fin 2 → Bool => S 0) ⁻¹'
      {true}) : Set ((Fin 2 → Bool) × Unit)) := by
    ext ω
    simp only [named, answer, example₀, mem_ofPred_eq, ite_eq_left_iff, reduceCtorEq, imp_false,
      not_not]
    exact Iff.rfl
  have m0 : MeasurableSet ((fun S : Fin 2 → Bool => S 0) ⁻¹' {true}) :=
    (measurable_pi_apply 0) (measurableSet_singleton true)
  have a : (Measure.pi fun _ : Fin 2 => P) ((fun S : Fin 2 → Bool => S 0) ⁻¹' {true}) = P {true} :=
    (measurePreserving_eval (fun _ : Fin 2 => P) 0).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet
  rw [h1]
  have b := (measurePreserving_fst (μ := (Measure.pi fun _ : Fin example₀.n => P).prod
      example₀.seedLaw) (ν := example₀.tiltLaw.prod
        (Measure.pi fun _ : Fin example₀.m => P.prod unif))).measure_preimage
      (measurable_fst m0).nullMeasurableSet
  have c := (measurePreserving_fst (μ := Measure.pi fun _ : Fin example₀.n => P)
      (ν := example₀.seedLaw)).measure_preimage m0.nullMeasurableSet
  exact b.trans (c.trans a)

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- For a fair coin the null hypothesis `μ = 0` holds and `A` has positive probability, so the
hypotheses of the theorems can be met. -/
theorem example₀_nonempty :
    ∫ z, example₀.score () z ∂coin = 0 ∧ example₀.stage1Law coin (example₀.named ()) ≠ 0 := by
  constructor
  · unfold coin
    rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp))
        (Integrable.of_finite.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [example₀]
  · rw [example₀_named]
    simp [coin]

/-- If every row has score `1`, then `μ > 0`, `A` has probability one and the tilt has a density, so
the hypotheses of part (c) can be met. -/
theorem example₀_pos :
    0 < ∫ z, example₀.score () z ∂(Measure.dirac true) ∧
      example₀.stage1Law (Measure.dirac true) (example₀.named ()) = 1 ∧
      example₀.tiltLaw ≪ volume := by
  refine ⟨?_, ?_, uniformTilt_ac⟩
  · rw [integral_dirac]
    simp [example₀]
  · rw [example₀_named]
    simp

end PriceOfDiscovery.Design
