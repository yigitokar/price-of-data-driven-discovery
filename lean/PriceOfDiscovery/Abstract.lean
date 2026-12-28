import PriceOfDiscovery.Rank

/-!
# General facts: conditional laws, a covariance inequality, quantiles, Neyman–Pearson
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

/-! ## Normalization -/

section
variable {Y : Type*} [MeasurableSpace Y]

lemma lintegral_normalize (μ : Measure Y) [IsFiniteMeasure μ] (f : Y → ℝ≥0∞) :
    (∫⁻ y, f y ∂normalize μ) * μ univ = ∫⁻ y, f y ∂μ := by
  unfold normalize
  rw [lintegral_smul_measure]
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h]; simp
  · rw [smul_eq_mul, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top μ _), one_mul]

lemma normalize_smul (μ : Measure Y) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) :
    normalize (c • μ) = normalize μ := by
  unfold normalize
  rw [Measure.smul_apply, smul_smul, smul_eq_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl h1),
    mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 h1, mul_one]

lemma normalize_univ {μ : Measure Y} [IsFiniteMeasure μ] (h : μ ≠ 0) :
    normalize μ univ = 1 := by
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.1 h) (measure_ne_top μ _)

lemma normalize_eq_self (μ : Measure Y) [IsProbabilityMeasure μ] : normalize μ = μ := by
  unfold normalize; simp

/-- **Covariance inequality.** If `r` increases and `R` decreases then `∫ r R ≤ ∫ r ∫ R`. -/
lemma lintegral_mul_le_of_monovary (Q : Measure Y) [IsProbabilityMeasure Q] {r R : Y → ℝ≥0∞}
    (hr : Measurable r) (hR : Measurable R)
    (h : ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q, (r y ≤ r y' ∧ R y' ≤ R y) ∨ (r y' ≤ r y ∧ R y ≤ R y')) :
    ∫⁻ y, r y * R y ∂Q ≤ (∫⁻ y, r y ∂Q) * ∫⁻ y, R y ∂Q := by
  have alg : ∀ {a b c d : ℝ≥0∞}, a ≤ b → c ≤ d → a * d + b * c ≤ a * c + b * d := by
    intro a b c d hab hcd
    obtain ⟨e, rfl⟩ := exists_add_of_le hab
    obtain ⟨f, rfl⟩ := exists_add_of_le hcd
    calc a * (c + f) + (a + e) * c ≤ a * (c + f) + (a + e) * c + e * f := le_self_add
      _ = a * c + (a + e) * (c + f) := by ring
  have pt : ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q, r y * R y + r y' * R y' ≤ r y * R y' + r y' * R y := by
    filter_upwards [h] with y hy
    filter_upwards [hy] with y' hy'
    rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact alg h1 h2
    · have := alg h1 h2
      calc r y * R y + r y' * R y' = r y' * R y' + r y * R y := add_comm _ _
        _ ≤ r y' * R y + r y * R y' := this
        _ = _ := add_comm _ _
  have hrR := hr.mul hR
  have l : ∫⁻ y, ∫⁻ y', (r y * R y + r y' * R y') ∂Q ∂Q = 2 * ∫⁻ y, r y * R y ∂Q := by
    have : ∀ y, ∫⁻ y', (r y * R y + r y' * R y') ∂Q = r y * R y + ∫⁻ y', r y' * R y' ∂Q := by
      intro y
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rw [lintegral_congr this, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, mul_one, two_mul]
  have rr : ∫⁻ y, ∫⁻ y', (r y * R y' + r y' * R y) ∂Q ∂Q
      = 2 * ((∫⁻ y, r y ∂Q) * ∫⁻ y, R y ∂Q) := by
    have : ∀ y, ∫⁻ y', (r y * R y' + r y' * R y) ∂Q
        = r y * (∫⁻ y', R y' ∂Q) + (∫⁻ y', r y' ∂Q) * R y := by
      intro y
      rw [lintegral_add_left (hR.const_mul _), lintegral_const_mul _ hR, lintegral_mul_const _ hr]
    rw [lintegral_congr this, lintegral_add_left (hr.mul_const _), lintegral_mul_const _ hr,
      lintegral_const_mul _ hR, two_mul]
  have key : 2 * ∫⁻ y, r y * R y ∂Q ≤ 2 * ((∫⁻ y, r y ∂Q) * ∫⁻ y, R y ∂Q) := by
    rw [← l, ← rr]
    exact lintegral_mono_ae (pt.mono fun y hy => lintegral_mono_ae hy)
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 key

lemma ne_of_normalize_univ {μ : Measure Y} (h : normalize μ univ = 1) :
    μ univ ≠ 0 ∧ μ univ ≠ ∞ := by
  unfold normalize at h
  rw [Measure.smul_apply, smul_eq_mul] at h
  constructor
  · intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  · intro h0; rw [h0, ENNReal.inv_top, zero_mul] at h; exact zero_ne_one h

/-- Tilting `Q` by an increasing `r` lowers the mean of a decreasing `R`. -/
lemma lintegral_tilt_le (Q : Measure Y) [IsProbabilityMeasure Q] {r R : Y → ℝ≥0∞}
    (hr : Measurable r) (hR : Measurable R)
    (h : ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q, (r y ≤ r y' ∧ R y' ≤ R y) ∨ (r y' ≤ r y ∧ R y ≤ R y'))
    (hn : normalize (Q.withDensity r) univ = 1) :
    ∫⁻ y, R y ∂normalize (Q.withDensity r) ≤ ∫⁻ y, R y ∂Q := by
  obtain ⟨h0, h1⟩ := ne_of_normalize_univ hn
  have hmass : Q.withDensity r univ = ∫⁻ y, r y ∂Q := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : IsFiniteMeasure (Q.withDensity r) := ⟨lt_top_iff_ne_top.2 h1⟩
  refine (ENNReal.mul_le_mul_iff_left h0 h1).1 ?_
  rw [lintegral_normalize, lintegral_withDensity_eq_lintegral_mul _ hr hR, hmass, mul_comm (∫⁻ y, R y ∂Q)]
  exact lintegral_mul_le_of_monovary Q hr hR h

end

/-! ## Quantiles -/

/-- The `α`-quantile is the smallest `x` with `μ (Iic x) ≥ α`. -/
lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (x : ℝ) : quantile μ α ≤ x ↔ α ≤ μ.real (Iic x) := by
  set S := {x | α ≤ μ.real (Iic x)} with hS
  have hmono : Monotone fun x => μ.real (Iic x) := fun x y h =>
    measureReal_mono (Iic_subset_Iic.2 h)
  have hcdf : (fun x => μ.real (Iic x)) = cdf μ := by funext x; exact (cdf_eq_real μ x).symm
  have hbot : Filter.Tendsto (fun x => μ.real (Iic x)) Filter.atBot (nhds 0) := by
    rw [hcdf]; exact tendsto_cdf_atBot μ
  have htop : Filter.Tendsto (fun x => μ.real (Iic x)) Filter.atTop (nhds 1) := by
    rw [hcdf]; exact tendsto_cdf_atTop μ
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := (htop.eventually (lt_mem_nhds h1)).exists
    exact ⟨x, le_of_lt hx⟩
  obtain ⟨b, hb⟩ := (hbot.eventually (gt_mem_nhds h0)).exists
  have hbdd : BddBelow S := ⟨b, fun x hx => by
    by_contra hlt
    exact absurd (le_trans hx (hmono (le_of_lt (not_le.1 hlt)))) (not_le.2 hb)⟩
  have hq : quantile μ α = sInf S := rfl
  constructor
  · intro hx
    refine le_trans ?_ (hmono hx)
    have hrc : ContinuousWithinAt (fun x => μ.real (Iic x)) (Ici (quantile μ α)) (quantile μ α) := by
      rw [hcdf]; exact (cdf μ).right_continuous (quantile μ α)
    have ht : Filter.Tendsto (fun x => μ.real (Iic x)) (nhdsWithin (quantile μ α)
        (Ioi (quantile μ α))) (nhds (μ.real (Iic (quantile μ α)))) :=
      hrc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne (hq ▸ hx)
    exact le_trans hy (hmono hyx.le)
  · exact fun hx => csInf_le hbdd hx

/-- A law without atoms puts mass exactly `α` below its `α`-quantile. -/
lemma measure_lt_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : μ.real (Iio (quantile μ α)) = α := by
  have hIio : μ.real (Iic (quantile μ α)) = μ.real (Iio (quantile μ α)) := by
    rw [measureReal_def, measureReal_def, ← measure_congr (Iio_ae_eq_Iic' (hμ _))]
  apply le_antisymm
  · -- every `x` below the quantile has `μ (Iic x) < α`
    have hlt : ∀ x < quantile μ α, μ.real (Iic x) ≤ α := fun x hx =>
      le_of_lt (not_le.1 fun h => absurd ((quantile_le_iff μ h0 h1 x).2 h) (not_le.2 hx))
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto (quantile μ α)
    have hU : ⋃ n, Iic (u n) = Iio (quantile μ α) := iUnion_Iic_eq_Iio_of_lt_of_tendsto hu2 hu3
    have ht : Filter.Tendsto (fun n => μ (Iic (u n))) Filter.atTop
        (nhds (μ (Iio (quantile μ α)))) := by
      rw [← hU]
      exact tendsto_measure_iUnion_atTop fun i j h => Iic_subset_Iic.2 (hu1.monotone h)
    have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
    exact le_of_tendsto' ht' fun n => hlt _ (hu2 n)
  · rw [← hIio]
    exact (quantile_le_iff μ h0 h1 _).1 le_rfl

/-- Quantiles depend measurably on the law, for laws that are probability laws or zero. -/
lemma measurable_quantile {X : Type*} [MeasurableSpace X] {κ : X → Measure ℝ} (hκ : Measurable κ)
    (h : ∀ x, κ x = 0 ∨ IsProbabilityMeasure (κ x)) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Measurable fun x => quantile (κ x) α := by
  refine measurable_of_Iic fun c => ?_
  have hz : ∀ x, κ x = 0 ↔ κ x univ = 0 := fun x => Measure.measure_univ_eq_zero.symm
  have hq0 : quantile (0 : Measure ℝ) α = 0 := by
    have : {x : ℝ | α ≤ (0 : Measure ℝ).real (Iic x)} = ∅ := by
      ext x; simp [h0]
    unfold quantile
    rw [this, Real.sInf_empty]
  have hu : MeasurableSet {x | κ x univ = 0} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hκ) (measurableSet_singleton 0)
  have hF : MeasurableSet {x | α ≤ (κ x).real (Iic c)} :=
    measurableSet_le measurable_const
      ((Measure.measurable_coe measurableSet_Iic).comp hκ).ennreal_toReal
  have e : (fun x => quantile (κ x) α) ⁻¹' Iic c
      = ({x | κ x univ = 0} ∩ {_x | (0 : ℝ) ≤ c}) ∪ ({x | κ x univ = 0}ᶜ
          ∩ {x | α ≤ (κ x).real (Iic c)}) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    rcases h x with hx | hx
    · simp [hx, hq0]
    · rw [quantile_le_iff (κ x) h0 h1 c]
      simp
  rw [e]
  exact (hu.inter (MeasurableSet.const _)).union (hu.compl.inter hF)

/-! ## Neyman–Pearson -/

/-- If the likelihood ratio `r` is at least `k` where `φ = 1` and at most `k` where `φ = 0`, then
`φ` beats every test `ψ` with a level that is not larger. -/
lemma neyman_pearson {Y : Type*} [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q]
    {r φ ψ : Y → ℝ} {k α : ℝ} (hk : 0 ≤ k) (hr : Integrable r Q)
    (hφ : Measurable φ) (hψ : Measurable ψ) (hφ01 : ∀ y, φ y = 0 ∨ φ y = 1)
    (hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ᵐ y ∂Q, φ y = 1 → k ≤ r y) (h0 : ∀ᵐ y ∂Q, φ y = 0 → r y ≤ k)
    (hφα : ∫ y, φ y ∂Q = α) (hψα : ∫ y, ψ y ∂Q ≤ α) :
    ∫ y, r y * ψ y ∂Q ≤ ∫ y, r y * φ y ∂Q := by
  have bφ : ∀ y, ‖φ y‖ ≤ 1 := fun y => by rcases hφ01 y with h | h <;> simp [h]
  have bψ : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 y).1]; exact (hψ01 y).2
  have iφ : Integrable φ Q := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ bφ)
  have iψ : Integrable ψ Q := Integrable.of_bound hψ.aestronglyMeasurable 1 (ae_of_all _ bψ)
  have irφ : Integrable (fun y => r y * φ y) Q :=
    hr.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ bφ)
  have irψ : Integrable (fun y => r y * ψ y) Q :=
    hr.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ bψ)
  have pos : 0 ≤ ∫ y, (r y - k) * (φ y - ψ y) ∂Q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h1, h0] with y hy1 hy0
    rcases hφ01 y with h | h
    · have := hy0 h
      have := (hψ01 y).1
      simp only [Pi.zero_apply, h]
      nlinarith
    · have := hy1 h
      have := (hψ01 y).2
      simp only [Pi.zero_apply, h]
      nlinarith
  have e : ∫ y, (r y - k) * (φ y - ψ y) ∂Q
      = (∫ y, r y * φ y ∂Q - ∫ y, r y * ψ y ∂Q) - k * (∫ y, φ y ∂Q - ∫ y, ψ y ∂Q) := by
    rw [← integral_sub irφ irψ, ← integral_sub iφ iψ, ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub (irφ.sub irψ) ((iφ.sub iψ).const_mul k))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [e] at pos
  have : 0 ≤ k * (∫ y, φ y ∂Q - ∫ y, ψ y ∂Q) := mul_nonneg hk (by linarith)
  linarith

/-! ## Conditional expectations from conditional laws -/

section
variable {Ω 𝓧 𝓨 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  [MeasurableSpace 𝓦]

/-- If `κ` is a conditional law of `Y` given `X`, the conditional expectation of `f(X,Y)` given the
information in `X` is `∫ f(X,y) κ(X,dy)`. -/
lemma condExp_of_hasCondDistrib {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsFiniteKernel κ] (hX : Measurable X) (hY : Measurable Y)
    (h : HasCondDistrib Y X κ μ) {f : 𝓧 × 𝓨 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p, ‖f p‖ ≤ C) :
    μ[fun ω => f (X ω, Y ω) | MeasurableSpace.comap X inferInstance]
      =ᵐ[μ] fun ω => ∫ y, f (X ω, y) ∂κ (X ω) := by
  have hm : MeasurableSpace.comap X inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hX.comap_le
  have hfi : Integrable (fun ω => f (X ω, Y ω)) μ :=
    Integrable.of_bound (hf.comp (hX.prodMk hY)).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have hfi' : Integrable f (μ.map X ⊗ₘ κ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hg : StronglyMeasurable fun x => ∫ y, f (x, y) ∂κ x :=
    hf.stronglyMeasurable.integral_kernel_prod_right'
  have hgi : Integrable (fun ω => ∫ y, f (X ω, y) ∂κ (X ω)) μ := by
    have h1 : Integrable (fun x => ∫ y, f (x, y) ∂κ x) (μ.map X) := by
      refine ((Measure.integrable_compProd_iff hfi'.aestronglyMeasurable).1 hfi').2.mono'
        hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      exact norm_integral_le_integral_norm fun y => f (x, y)
    exact h1.comp_measurable hX
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfi (fun s _ _ => hgi.integrableOn) ?_ ?_
  · rintro s ⟨t, ht, rfl⟩ _
    have hpre : (fun ω => (X ω, Y ω)) ⁻¹' (t ×ˢ univ) = X ⁻¹' t := by ext; simp
    rw [← hpre, ← setIntegral_map (ht.prod MeasurableSet.univ) hf.aestronglyMeasurable
      (hX.prodMk hY).aemeasurable, h.map_eq, Measure.setIntegral_compProd ht MeasurableSet.univ
      hfi'.integrableOn, hpre, ← setIntegral_map ht hg.aestronglyMeasurable hX.aemeasurable]
    simp
  · exact (hg.comp_measurable (comap_measurable X)).aestronglyMeasurable

/-- Attach to the experiment a further stage whose law depends only on `X`. -/
lemma hasCondDistrib_extend {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsFiniteKernel κ] (hX : Measurable X) (hY : Measurable Y)
    (h : HasCondDistrib Y X κ μ) (η : Kernel 𝓧 𝓦) [IsFiniteKernel η] (hη : ∀ᵐ ω ∂μ, η (X ω) univ = 1) :
    HasCondDistrib (fun p : Ω × 𝓦 => (Y p.1, p.2)) (fun p => X p.1) (κ ×ₖ η)
      (μ ⊗ₘ η.comap X hX) where
  aemeasurable := by fun_prop
  map_eq := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hXY : Measurable fun p : Ω × 𝓦 => (X p.1, (Y p.1, p.2)) :=
      (hX.comp measurable_fst).prodMk ((hY.comp measurable_fst).prodMk measurable_snd)
    have hG : Measurable fun q : 𝓧 × 𝓨 => ∫⁻ w, F (q.1, (q.2, w)) ∂η q.1 := by
      have h1 : Measurable fun p : (𝓧 × 𝓨) × 𝓦 => F (p.1.1, (p.1.2, p.2)) :=
        hF.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact h1.lintegral_kernel_prod_right' (κ := η.comap Prod.fst measurable_fst)
    have hmap : (μ ⊗ₘ η.comap X hX).map (fun p => X p.1) = μ.map X := by
      ext t ht
      rw [Measure.map_apply (show Measurable fun p : Ω × 𝓦 => X p.1 from hX.comp measurable_fst) ht,
        Measure.map_apply hX ht,
        Measure.compProd_apply (show MeasurableSet ((fun p : Ω × 𝓦 => X p.1) ⁻¹' t) from
          measurable_fst (hX ht)), ← lintegral_indicator_one (hX ht)]
      refine lintegral_congr_ae ?_
      filter_upwards [hη] with ω hω
      by_cases hx : X ω ∈ t
      · have : Prod.mk ω ⁻¹' ((fun p : Ω × 𝓦 => X p.1) ⁻¹' t) = univ := by ext; simp [hx]
        simp [indicator, hx, this, Kernel.comap_apply, hω]
      · have : Prod.mk ω ⁻¹' ((fun p : Ω × 𝓦 => X p.1) ⁻¹' t) = ∅ := by ext; simp [hx]
        simp [indicator, hx, this]
    have hinner : Measurable fun x => ∫⁻ z, F (x, z) ∂(κ ×ₖ η) x := hF.lintegral_kernel_prod_right'
    have hGκ : Measurable fun x => ∫⁻ y, (fun q : 𝓧 × 𝓨 => ∫⁻ w, F (q.1, (q.2, w)) ∂η q.1) (x, y)
        ∂κ x := hG.lintegral_kernel_prod_right'
    rw [lintegral_map hF hXY, Measure.lintegral_compProd (f := fun p : Ω × 𝓦 =>
      F (X p.1, (Y p.1, p.2))) (hF.comp hXY), Measure.lintegral_compProd hF, hmap]
    calc ∫⁻ ω, ∫⁻ w, F (X ω, (Y ω, w)) ∂(η.comap X hX) ω ∂μ
        = ∫⁻ ω, (fun q : 𝓧 × 𝓨 => ∫⁻ w, F (q.1, (q.2, w)) ∂η q.1) (X ω, Y ω) ∂μ := by
          simp only [Kernel.comap_apply]
      _ = ∫⁻ q, (∫⁻ w, F (q.1, (q.2, w)) ∂η q.1) ∂(μ.map fun ω => (X ω, Y ω)) :=
          (lintegral_map hG (hX.prodMk hY)).symm
      _ = ∫⁻ x, ∫⁻ y, ∫⁻ w, F (x, (y, w)) ∂η x ∂κ x ∂(μ.map X) := by
          rw [h.map_eq, Measure.lintegral_compProd hG]
      _ = ∫⁻ x, ∫⁻ z, F (x, z) ∂(κ ×ₖ η) x ∂(μ.map X) := by
          refine lintegral_congr fun x => ?_
          rw [Kernel.prod_apply, lintegral_prod (fun z => F (x, z))
            (hF.comp measurable_prodMk_left).aemeasurable]

end

end PriceOfDiscovery
