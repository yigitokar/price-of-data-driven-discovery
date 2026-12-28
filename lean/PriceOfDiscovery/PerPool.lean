import PriceOfDiscovery.Conditional

/-!
# Pool by pool: size of the rank test, optimality of the ideal test
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

lemma normalize_univ_eq {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) :
    normalize μ univ = 0 ∨ normalize μ univ = 1 := by
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h0 : μ univ = 0
  · left; simp [h0]
  by_cases h1 : μ univ = ∞
  · left; simp [h1]
  · right; exact ENNReal.inv_mul_cancel h0 h1

namespace Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

section PerPool

variable {q : 𝒬} {μ : ℝ} {H : Multiset 𝒵}

lemma proposal_ne_zero (h : D.tiltedLaw q μ H univ = 1) :
    D.proposalLaw (D.score q) H (D.namedDraw q) ≠ 0 := by
  intro h0
  have : D.keptLaw q H = 0 := by
    unfold keptLaw ProbabilityTheory.cond
    rw [Measure.restrict_eq_zero.2 h0, smul_zero]
  unfold tiltedLaw at h
  rw [this] at h
  simp [normalize] at h

lemma isProbabilityMeasure_proposalLaw (h : D.tiltedLaw q μ H univ = 1) :
    IsProbabilityMeasure (D.proposalLaw (D.score q) H) := by
  have := D.isFiniteMeasure_rawK (D.score_mem q) (listing H)
  have hr : D.rawK (D.score q) (listing H) ≠ 0 := by
    intro h0
    apply D.proposal_ne_zero h
    unfold proposalLaw normalize
    rw [h0]; simp
  constructor
  unfold proposalLaw
  rw [← univ_prod_univ, Measure.prod_prod, normalize_univ hr, measure_univ, mul_one]

lemma isProbabilityMeasure_keptLaw (h : D.tiltedLaw q μ H univ = 1) :
    IsProbabilityMeasure (D.keptLaw q H) :=
  cond_isProbabilityMeasure (D.proposal_ne_zero h)

lemma keptLaw_absolutelyContinuous : D.keptLaw q H ≪ D.base q H := by
  have h1 : D.keptLaw q H ≪ D.proposalLaw (D.score q) H := cond_absolutelyContinuous
  rw [D.proposalLaw_eq] at h1
  exact h1.trans Measure.smul_absolutelyContinuous

lemma keptLaw_support : ∀ᵐ y ∂D.keptLaw q H, y.1.1 ∈ Icc (-D.ℓ) D.ℓ :=
  D.keptLaw_absolutelyContinuous.ae_le (D.base_support q H)

/-- The rejection probability of the p-value for the tilt `t` in the pool `H`. -/
noncomputable def rejectProb (q : 𝒬) (B : ℕ) (α : ℝ) (H : Multiset 𝒵) (t : ℝ) : ℝ≥0∞ :=
  rankProb (D.proposalLaw (D.score q) H) (D.namedDraw q) (fun y => y.1.1) B α t

lemma rejectProb_antitone (q : 𝒬) (B : ℕ) (α : ℝ) (H : Multiset 𝒵) :
    Antitone (D.rejectProb q B α H) := by
  have h := rankProb_antitone (D.proposalLaw (D.score q) H) (D.namedDraw q)
    (fun y : D.Draw => y.1.1) B α
  exact h

lemma rejectProb_kept (h : D.tiltedLaw q μ H univ = 1) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    ∫⁻ y, D.rejectProb q B α H y.1.1 ∂D.keptLaw q H = ENNReal.ofReal α := by
  have := D.isProbabilityMeasure_proposalLaw h
  have hne := D.proposal_ne_zero h
  unfold keptLaw ProbabilityTheory.cond rejectProb
  rw [lintegral_smul_measure, rank_exact _ (D.measurableSet_namedDraw q)
    (f := fun y : D.Draw => y.1.1) (measurable_fst.comp measurable_fst) B h0 h1, smul_eq_mul,
    mul_comm, mul_assoc, ENNReal.mul_inv_cancel hne (measure_ne_top _ _), mul_one]

/-- `μ = 0`: exact size, pool by pool. -/
lemma rejectProb_eq (h : D.tiltedLaw q 0 H univ = 1) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫⁻ y, D.rejectProb q B α H y.1.1 ∂D.tiltedLaw q 0 H = ENNReal.ofReal α := by
  have := D.isProbabilityMeasure_keptLaw h
  have e : D.tiltedLaw q 0 H = D.keptLaw q H := by
    have h1 : (fun y : D.Draw => ENNReal.ofReal (D.ratio 0 H y.1.1)) = 1 := by
      funext y; simp [ratio]
    unfold tiltedLaw
    rw [h1, withDensity_one, normalize_eq_self]
  rw [e, D.rejectProb_kept h B h0 h1]

lemma ratio_mono (hμ1 : |μ| ≤ 1) (hμ : μ ≤ 0) {t t' : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ)
    (htt : t ≤ t') : D.ratio μ H t ≤ D.ratio μ H t' := by
  refine pow_le_pow_left₀ (D.ratio_mem hμ1 H ht).1 ?_ _
  have : t' * μ / D.ℓ ≤ t * μ / D.ℓ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right htt hμ) D.ℓ_pos.le
  linarith

/-- `μ ≤ 0`: size at most `α`, pool by pool. -/
lemma rejectProb_le (hμ1 : |μ| ≤ 1) (hμ : μ ≤ 0) (h : D.tiltedLaw q μ H univ = 1) (B : ℕ) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫⁻ y, D.rejectProb q B α H y.1.1 ∂D.tiltedLaw q μ H ≤ ENNReal.ofReal α := by
  have := D.isProbabilityMeasure_keptLaw h
  have := D.isProbabilityMeasure_proposalLaw h
  have hRa : Antitone (D.rejectProb q B α H) := D.rejectProb_antitone q B α H
  have hsupp := D.keptLaw_support (q := q) (H := H)
  have hk := D.rejectProb_kept h B h0 h1
  have hmono : ∀ {t t' : ℝ}, t ∈ Icc (-D.ℓ) D.ℓ → t ≤ t' → D.ratio μ H t ≤ D.ratio μ H t' :=
    fun ht htt => D.ratio_mono hμ1 hμ ht htt
  generalize D.rejectProb q B α H = R at hRa hk ⊢
  rw [← hk]
  refine lintegral_tilt_le (D.keptLaw q H) (D.measurable_ratio_draw μ H)
    (hRa.measurable.comp (measurable_fst.comp measurable_fst)) ?_ h
  filter_upwards [hsupp] with y hy
  filter_upwards [hsupp] with y' hy'
  rcases le_total y.1.1 y'.1.1 with hle | hle
  · exact Or.inl ⟨ENNReal.ofReal_le_ofReal (hmono hy hle), hRa hle⟩
  · exact Or.inr ⟨ENNReal.ofReal_le_ofReal (hmono hy' hle), hRa hle⟩

/-- The ideal test has level exactly `α`, pool by pool. -/
lemma level_ideal (hG : D.tiltLaw ≪ volume) (h : D.tiltedLaw q μ H univ = 1) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    (D.keptLaw q H).real {y | y.1.1 < quantile ((D.keptLaw q H).map fun y => y.1.1) α} = α := by
  have := D.isProbabilityMeasure_keptLaw h
  have hm : Measurable fun y : D.Draw => y.1.1 := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure ((D.keptLaw q H).map fun y => y.1.1) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have hatom : ∀ t, ((D.keptLaw q H).map fun y => y.1.1) {t} = 0 := by
    intro t
    rw [Measure.map_apply hm (measurableSet_singleton t)]
    exact D.keptLaw_absolutelyContinuous
      (D.base_absolutelyContinuous q H (measurableSet_singleton t) (hG (by simp)))
  have := measure_lt_quantile _ hatom h0 h1
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iio] at this
  exact this

lemma measurable_idealTest_pool (α : ℝ) (H : Multiset 𝒵) : Measurable (D.idealTest q α H) :=
  Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
    measurable_const measurable_const

lemma integral_idealTest (hG : D.tiltLaw ≪ volume) (h : D.tiltedLaw q μ H univ = 1) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) : ∫ y, D.idealTest q α H y ∂D.keptLaw q H = α := by
  have hm : Measurable fun y : D.Draw => y.1.1 := measurable_fst.comp measurable_fst
  have e : D.idealTest q α H = {y : D.Draw | y.1.1 <
      quantile ((D.keptLaw q H).map fun y => y.1.1) α}.indicator 1 := by
    funext y
    simp [idealTest, indicator]
  rw [e, integral_indicator_one (measurableSet_lt hm measurable_const)]
  exact D.level_ideal hG h h0 h1

/-- Integrals with respect to the tilted law. -/
lemma integral_tilted (hμ1 : |μ| ≤ 1) (f : D.Draw → ℝ) :
    ∫ y, f y ∂D.tiltedLaw q μ H
      = (((D.keptLaw q H).withDensity fun y => ENNReal.ofReal (D.ratio μ H y.1.1)) univ)⁻¹.toReal
        * ∫ y, D.ratio μ H y.1.1 * f y ∂D.keptLaw q H := by
  unfold tiltedLaw normalize
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (D.measurable_ratio_draw μ H) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [D.keptLaw_support (q := q) (H := H)] with y hy
  rw [ENNReal.toReal_ofReal (D.ratio_mem hμ1 H hy).2.1, smul_eq_mul]

/-- `μ > 0`: the ideal test is most powerful, pool by pool. -/
lemma power_le (hG : D.tiltLaw ≪ volume) (hμ1 : |μ| ≤ 1) (hμ : 0 < μ)
    (h : D.tiltedLaw q μ H univ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ψ : D.Draw → ℝ}
    (hψ : Measurable ψ) (hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (hlevel : ∫ y, ψ y ∂D.keptLaw q H ≤ α) :
    ∫ y, ψ y ∂D.tiltedLaw q μ H ≤ ∫ y, D.idealTest q α H y ∂D.tiltedLaw q μ H := by
  have := D.isProbabilityMeasure_keptLaw h
  have hl := D.ℓ_pos
  rw [D.integral_tilted hμ1, D.integral_tilted hμ1]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set c := quantile ((D.keptLaw q H).map fun y => y.1.1) α with hc
  have hsupp := D.keptLaw_support (q := q) (H := H)
  have hlev := D.level_ideal hG h h0 h1
  -- the quantile lies in the range of the tilt
  have hc1 : -D.ℓ ≤ c := by
    by_contra hlt
    have : (D.keptLaw q H).real {y | y.1.1 < c} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hsupp)
      intro hy'
      have := hy'.1
      have : y.1.1 < c := hy
      linarith [not_le.1 hlt]
    linarith [hlev]
  have hc2 : c ≤ D.ℓ := by
    by_contra hlt
    have hms : MeasurableSet {y : D.Draw | y.1.1 < c} :=
      measurableSet_lt (show Measurable fun y : D.Draw => y.1.1 from
        measurable_fst.comp measurable_fst) measurable_const
    have : (D.keptLaw q H).real {y | y.1.1 < c} = 1 := by
      rw [measureReal_def, show D.keptLaw q H {y | y.1.1 < c} = 1 from ?_, ENNReal.toReal_one]
      rw [← prob_compl_eq_zero_iff hms]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hsupp)
      intro hy'
      exact hy (lt_of_le_of_lt hy'.2 (not_le.1 hlt))
    linarith [hlev]
  have hanti : ∀ {t t' : ℝ}, t' ∈ Icc (-D.ℓ) D.ℓ → t ≤ t' → D.ratio μ H t' ≤ D.ratio μ H t := by
    intro t t' ht htt
    refine pow_le_pow_left₀ (D.ratio_mem hμ1 H ht).1 ?_ _
    have : t * μ / D.ℓ ≤ t' * μ / D.ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htt hμ.le) hl.le
    linarith
  have hrint : Integrable (fun y : D.Draw => D.ratio μ H y.1.1) (D.keptLaw q H) := by
    refine Integrable.of_bound ((D.measurable_ratio μ).comp (measurable_const.prodMk
      (measurable_fst.comp measurable_fst))).aestronglyMeasurable (2 ^ D.m) ?_
    filter_upwards [hsupp] with y hy
    have := (D.ratio_mem hμ1 H hy).2
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  refine neyman_pearson (D.keptLaw q H) (k := D.ratio μ H c) (α := α)
    (D.ratio_mem hμ1 H ⟨hc1, hc2⟩).2.1 hrint (D.measurable_idealTest_pool α H) hψ ?_ hψ01 ?_ ?_
    (D.integral_idealTest hG h h0 h1) hlevel
  · intro y
    unfold idealTest
    split_ifs <;> simp
  · refine ae_of_all _ fun y hy => ?_
    have hlt : y.1.1 < c := by
      by_contra hn
      have : D.idealTest q α H y = 0 := if_neg hn
      rw [this] at hy
      exact zero_ne_one hy
    exact hanti ⟨hc1, hc2⟩ hlt.le
  · filter_upwards [hsupp] with y hy hy0
    have hge : c ≤ y.1.1 := by
      by_contra hn
      have : D.idealTest q α H y = 1 := if_pos (not_le.1 hn)
      rw [this] at hy0
      exact one_ne_zero hy0
    exact hanti hy hge

/-- `μ ≤ 0`: the ideal test has size at most `α`, pool by pool. -/
lemma ideal_size_le (hG : D.tiltLaw ≪ volume) (hμ1 : |μ| ≤ 1) (hμ : μ ≤ 0)
    (h : D.tiltedLaw q μ H univ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∫ y, D.idealTest q α H y ∂D.tiltedLaw q μ H ≤ α := by
  have := D.isProbabilityMeasure_keptLaw h
  have hsupp := D.keptLaw_support (q := q) (H := H)
  have hm := D.measurable_idealTest_pool (q := q) α H
  have hnn : ∀ y, 0 ≤ D.idealTest q α H y := fun y => by
    unfold idealTest; split_ifs <;> simp
  have hdec : ∀ {y y' : D.Draw}, y.1.1 ≤ y'.1.1 → D.idealTest q α H y' ≤ D.idealTest q α H y := by
    intro y y' hle
    unfold idealTest
    split_ifs with a b
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hle a) b
    · exact zero_le_one
    · exact le_rfl
  have hint := D.integral_idealTest hG h h0 h1
  have key := lintegral_tilt_le (D.keptLaw q H) (D.measurable_ratio_draw μ H) hm.ennreal_ofReal
    (by
      filter_upwards [hsupp] with y hy
      filter_upwards [hsupp] with y' hy'
      rcases le_total y.1.1 y'.1.1 with hle | hle
      · exact Or.inl ⟨ENNReal.ofReal_le_ofReal (D.ratio_mono hμ1 hμ hy hle),
          ENNReal.ofReal_le_ofReal (hdec hle)⟩
      · exact Or.inr ⟨ENNReal.ofReal_le_ofReal (D.ratio_mono hμ1 hμ hy' hle),
          ENNReal.ofReal_le_ofReal (hdec hle)⟩) h
  have e1 := integral_eq_lintegral_of_nonneg_ae (μ := D.keptLaw q H) (ae_of_all _ hnn)
    hm.aestronglyMeasurable
  have e2 := integral_eq_lintegral_of_nonneg_ae (μ := D.tiltedLaw q μ H) (ae_of_all _ hnn)
    hm.aestronglyMeasurable
  have hfin : ∫⁻ y, ENNReal.ofReal (D.idealTest q α H y) ∂D.keptLaw q H ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top, hint] at e1
    exact h0.ne' e1
  have hle := ENNReal.toReal_mono hfin key
  rw [← e1, hint] at hle
  rw [e2]
  exact hle

end PerPool

/-- For almost every pool the tilted law is a probability law. -/
lemma tiltedLaw_univ_ae [Countable 𝒬] (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬) :
    ∀ᵐ H ∂((D.stage1Law P)[|D.named q]).map D.thePool,
      D.tiltedLaw q (∫ z, D.score q z ∂P) H univ = 1 := by
  set κ := D.tiltedKernel q (∫ z, D.score q z ∂P) with hκ
  have h := D.hasCondDistrib_trueDraw P q
  have hm : MeasurableSet {H : Multiset 𝒵 | κ H univ = 0} :=
    κ.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have hXY := D.measurable_thePool.prodMk D.measurable_trueDraw
  have h1 : (((D.stage1Law P)[|D.named q]).map D.thePool) {H | κ H univ = 0} = 0 := by
    have e := congrArg (fun ν => ν ({H : Multiset 𝒵 | κ H univ = 0} ×ˢ univ)) h.map_eq
    rw [Measure.map_apply hXY (hm.prod MeasurableSet.univ),
      Measure.compProd_apply_prod hm MeasurableSet.univ] at e
    rw [Measure.map_apply D.measurable_thePool hm]
    have e1 : (fun ω => (D.thePool ω, D.trueDraw ω)) ⁻¹' ({H | κ H univ = 0} ×ˢ univ)
        = D.thePool ⁻¹' {H | κ H univ = 0} := by ext; simp
    rw [e1] at e
    rw [e, setLIntegral_congr_fun hm (g := fun _ => 0) fun H hH => hH]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun H hH => ?_) h1
  exact (normalize_univ_eq _).resolve_right hH

end Design

end PriceOfDiscovery
