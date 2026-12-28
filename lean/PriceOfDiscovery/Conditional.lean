import PriceOfDiscovery.Abstract
import PriceOfDiscovery.Core
import PriceOfDiscovery.Experiment

/-!
# The conditional law of `(λ, S, U)` given the pool, and what it implies pool by pool
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-! ## Everything happens on `[-ℓ, ℓ]`, and all masses are finite -/

lemma rawK_absolutelyContinuous (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) {N : Set ℝ}
    (hN : MeasurableSet N) (h : D.tiltLaw N = 0) : D.rawK x v (Prod.fst ⁻¹' N) = 0 := by
  unfold rawK
  split_ifs with hk
  · rw [sum_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hf : Measurable fun t : ℝ => (t, D.file hk v σ) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hf (measurable_fst hN)]
    exact withDensity_absolutelyContinuous _ _ h
  · simp

/-- The unnormalized `K_{H,d}` with a fresh seed. -/
noncomputable def base (q : 𝒬) (H : Multiset 𝒵) : Measure D.Draw :=
  (D.rawK (D.score q) (listing H)).prod D.seedLaw

lemma base_absolutelyContinuous (q : 𝒬) (H : Multiset 𝒵) {N : Set ℝ} (hN : MeasurableSet N)
    (h : D.tiltLaw N = 0) : D.base q H {y | y.1.1 ∈ N} = 0 := by
  have : {y : D.Draw | y.1.1 ∈ N} = (Prod.fst ⁻¹' N : Set (ℝ × (Fin D.n → 𝒵))) ×ˢ univ := by
    ext y; simp
  rw [base, this, Measure.prod_prod, D.rawK_absolutelyContinuous _ _ hN h, zero_mul]

lemma base_support (q : 𝒬) (H : Multiset 𝒵) : ∀ᵐ y ∂D.base q H, y.1.1 ∈ Icc (-D.ℓ) D.ℓ :=
  D.base_absolutelyContinuous q H measurableSet_Icc.compl D.tiltLaw_support

lemma isFiniteMeasure_rawK {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {k : ℕ}
    (v : Fin k → 𝒵) : IsFiniteMeasure (D.rawK x v) := by
  unfold rawK
  split_ifs with hk
  · have : ∀ σ : Equiv.Perm (Fin k), IsFiniteMeasure
        (D.tiltLaw.withDensity fun t => ENNReal.ofReal (D.weight x v t σ)) := by
      intro σ
      refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      have hb : ∀ᵐ t ∂D.tiltLaw, ENNReal.ofReal (D.weight x v t σ)
          ≤ ENNReal.ofReal (∏ _i : Fin k with D.n ≤ _i.val, (2 : ℝ)) := by
        have hs : ∀ᵐ t ∂D.tiltLaw, t ∈ Icc (-D.ℓ) D.ℓ := D.tiltLaw_support
        filter_upwards [hs] with t ht
        refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
        all_goals
          have h1 : |t * x (v (σ i))| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ ((abs_le.2 ht).trans D.ℓ_le_one) (abs_nonneg _) (abs_le.2 (hx _))
          have := abs_le.1 h1
          linarith
      calc ∫⁻ t, ENNReal.ofReal (D.weight x v t σ) ∂D.tiltLaw
          ≤ ∫⁻ _, ENNReal.ofReal (∏ _i : Fin k with D.n ≤ _i.val, (2 : ℝ)) ∂D.tiltLaw :=
            lintegral_mono_ae hb
        _ < ∞ := by simp
    infer_instance
  · infer_instance

instance (q : 𝒬) (H : Multiset 𝒵) : IsFiniteMeasure (D.base q H) := by
  have := D.isFiniteMeasure_rawK (D.score_mem q) (listing H)
  unfold base; infer_instance

/-- For `|μ| ≤ 1` the ratio is nonnegative and bounded on the range of the tilt. -/
lemma ratio_mem {μ : ℝ} (hμ : |μ| ≤ 1) (H : Multiset 𝒵) {t : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ) :
    0 ≤ 1 - t * μ / D.ℓ ∧ D.ratio μ H t ∈ Icc (0 : ℝ) (2 ^ D.m) := by
  have hl := D.ℓ_pos
  have h1 : |t * μ / D.ℓ| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hl, div_le_one hl]
    calc |t| * |μ| ≤ D.ℓ * 1 := mul_le_mul (abs_le.2 ht) hμ (abs_nonneg _) hl.le
      _ = D.ℓ := mul_one _
  have h2 := abs_le.1 h1
  have h0 : 0 ≤ 1 - t * μ / D.ℓ := by linarith
  refine ⟨h0, pow_nonneg h0 _, ?_⟩
  calc D.ratio μ H t ≤ 2 ^ (D.m - (Multiset.card H - D.n)) :=
        pow_le_pow_left₀ h0 (by linarith) _
    _ ≤ 2 ^ D.m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-- `r_μ` times the unnormalized `K_{H,d}` on the event that `q` is named. -/
noncomputable def massLaw (q : 𝒬) (μ : ℝ) (H : Multiset 𝒵) : Measure D.Draw :=
  ((D.base q H).restrict (D.namedDraw q)).withDensity fun y => ENNReal.ofReal (D.ratio μ H y.1.1)

lemma measurable_ratio_draw (μ : ℝ) (H : Multiset 𝒵) :
    Measurable fun y : D.Draw => ENNReal.ofReal (D.ratio μ H y.1.1) :=
  ((D.measurable_ratio μ).comp (measurable_const.prodMk
    (measurable_fst.comp measurable_fst))).ennreal_ofReal

lemma isFiniteMeasure_massLaw (q : 𝒬) {μ : ℝ} (hμ : |μ| ≤ 1) (H : Multiset 𝒵) :
    IsFiniteMeasure (D.massLaw q μ H) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ y in D.namedDraw q, ENNReal.ofReal (D.ratio μ H y.1.1) ∂D.base q H
      ≤ ∫⁻ _ in D.namedDraw q, ENNReal.ofReal (2 ^ D.m) ∂D.base q H := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [D.base_support q H] with y hy
        exact ENNReal.ofReal_le_ofReal (D.ratio_mem hμ H hy).2.2
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma poolInt_eq (q : 𝒬) (μ : ℝ) {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F)
    (H : Multiset 𝒵) :
    D.poolInt (D.score q) q μ F H = ∫⁻ y, F (H, y) ∂D.massLaw q μ H := by
  unfold massLaw
  exact (lintegral_withDensity_eq_lintegral_mul _ (D.measurable_ratio_draw μ H)
    (hF.comp measurable_prodMk_left)).symm

/-- `K_{H,d}` is the normalized `base`. -/
lemma proposalLaw_eq (q : 𝒬) (H : Multiset 𝒵) :
    D.proposalLaw (D.score q) H
      = (D.rawK (D.score q) (listing H) univ)⁻¹ • D.base q H := by
  unfold proposalLaw normalize base
  rw [Measure.prod_smul_left]

lemma keptLaw_eq (q : 𝒬) (H : Multiset 𝒵) (h : D.base q H (D.namedDraw q) ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ D.keptLaw q H = c • (D.base q H).restrict (D.namedDraw q) := by
  have := D.isFiniteMeasure_rawK (D.score_mem q) (listing H)
  have hr : D.rawK (D.score q) (listing H) univ ≠ 0 := by
    intro h0
    apply h
    rw [base, Measure.measure_univ_eq_zero.1 h0]
    simp
  have c0 : (D.rawK (D.score q) (listing H) univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have c1 : (D.rawK (D.score q) (listing H) univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr
  unfold keptLaw ProbabilityTheory.cond
  rw [D.proposalLaw_eq]
  rw [Measure.restrict_smul, smul_smul, Measure.smul_apply, smul_eq_mul]
  refine ⟨_, ?_, ?_, rfl⟩
  · exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top c1 (measure_ne_top _ _))) c0
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (mul_ne_zero c0 h)) c1

lemma tiltedLaw_eq (q : 𝒬) (μ : ℝ) (H : Multiset 𝒵) (h : D.massLaw q μ H ≠ 0) :
    D.tiltedLaw q μ H = normalize (D.massLaw q μ H) := by
  have hb : D.base q H (D.namedDraw q) ≠ 0 := by
    intro h0
    apply h
    unfold massLaw
    rw [Measure.restrict_eq_zero.2 h0]
    simp
  obtain ⟨c, c0, c1, hc⟩ := D.keptLaw_eq q H hb
  unfold tiltedLaw
  rw [hc, withDensity_smul_measure, normalize_smul _ c0 c1]
  rfl

/-- The integral of `F(H, ·)` with respect to the normalized law. -/
noncomputable def bar (q : 𝒬) (μ : ℝ) (F : Multiset 𝒵 × D.Draw → ℝ≥0∞)
    (p : Multiset 𝒵 × D.Draw) : ℝ≥0∞ :=
  ∫⁻ y, F (p.1, y) ∂D.tiltedLaw q μ p.1

instance (q : 𝒬) (μ : ℝ) : IsFiniteKernel (D.tiltedKernel q μ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun _ => normalize_univ_le _⟩⟩

lemma measurable_bar (q : 𝒬) (μ : ℝ) {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) :
    Measurable (D.bar q μ F) :=
  (hF.lintegral_kernel_prod_right' (κ := D.tiltedKernel q μ)).comp measurable_fst

lemma poolInt_bar (q : 𝒬) {μ : ℝ} (hμ : |μ| ≤ 1) {F : Multiset 𝒵 × D.Draw → ℝ≥0∞}
    (hF : Measurable F) (H : Multiset 𝒵) :
    D.poolInt (D.score q) q μ (D.bar q μ F) H = D.poolInt (D.score q) q μ F H := by
  have := D.isFiniteMeasure_massLaw q hμ H
  rw [D.poolInt_eq q μ (D.measurable_bar q μ hF), D.poolInt_eq q μ hF]
  by_cases h : D.massLaw q μ H = 0
  · simp [h]
  · unfold bar
    simp only [lintegral_const]
    rw [D.tiltedLaw_eq q μ H h, lintegral_normalize]

lemma thePool_eq {q : 𝒬} {ω : D.Stage1} (h : ω ∈ D.named q) :
    D.thePool ω = D.poolWith (D.score q) ω := by
  unfold thePool
  rw [show D.answer ω = some q from h]
  rfl

lemma abs_mean_le (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬) :
    |∫ z, D.score q z ∂P| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := D.score q) (C := 1)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_le.2 (D.score_mem q z))
  simpa using this

/-- On the event `A`, integrating a function of the pool and `(λ,S,U)` is the same as first
integrating it with respect to the tilted law of the pool. -/
theorem setLIntegral_named (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in D.named q, F (D.thePool ω, D.trueDraw ω) ∂D.stage1Law P
      = ∫⁻ ω in D.named q, D.bar q (∫ z, D.score q z ∂P) F (D.thePool ω, D.trueDraw ω)
          ∂D.stage1Law P := by
  have hA := D.measurableSet_named q
  have e : ∀ G : Multiset 𝒵 × D.Draw → ℝ≥0∞,
      ∫⁻ ω in D.named q, G (D.thePool ω, D.trueDraw ω) ∂D.stage1Law P
      = ∫⁻ ω in D.named q, G (D.poolWith (D.score q) ω, D.trueDraw ω) ∂D.stage1Law P := fun G =>
    setLIntegral_congr_fun hA fun ω hω => by
      change G _ = G _
      rw [D.thePool_eq hω]
  rw [e, e, D.core P q hF, D.core P q (D.measurable_bar q _ hF)]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  exact lintegral_congr fun v => (D.poolInt_bar q (D.abs_mean_le P q) hF (pool v)).symm

variable [Countable 𝒬] (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)

/-- Theorem 2(a). -/
theorem hasCondDistrib_trueDraw :
    HasCondDistrib D.trueDraw D.thePool (D.tiltedKernel q (∫ z, D.score q z ∂P))
      ((D.stage1Law P)[|D.named q]) where
  aemeasurable := (D.measurable_thePool.prodMk D.measurable_trueDraw).aemeasurable
  map_eq := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (D.measurable_thePool.prodMk D.measurable_trueDraw),
      Measure.lintegral_compProd hF,
      lintegral_map (hF.lintegral_kernel_prod_right') D.measurable_thePool,
      ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure,
      D.setLIntegral_named P q hF]
    rfl

end PriceOfDiscovery.Design
