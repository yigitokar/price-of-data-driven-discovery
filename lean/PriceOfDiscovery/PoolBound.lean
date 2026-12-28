import PriceOfDiscovery.Assemble
import PriceOfDiscovery.Bridge
import PriceOfDiscovery.Esymm
import PriceOfDiscovery.Gain
import PriceOfDiscovery.Definitions4

/-!
# Theorem 4(d), pool by pool

For a pool with a bounded score sum the tilt has a bounded density under `K_{H,d}`, and the ideal
test gains a definite amount of power.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

/-- The tilt law has a density of at most `K/ℓ`. -/
lemma scaledTilt_Icc_le {gbar : ℝ → ℝ} {K ℓ : ℝ} (hgK : ∀ u, gbar u ≤ K) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (a b : ℝ) : scaledTilt gbar ℓ (Icc a b) ≤ ENNReal.ofReal (K / ℓ * (b - a)) := by
  unfold scaledTilt
  rw [withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ t in Icc a b, ENNReal.ofReal (ℓ⁻¹ * gbar (t / ℓ))
      ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (K / ℓ) := by
        refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
        rw [show K / ℓ = ℓ⁻¹ * K from div_eq_inv_mul K ℓ]
        exact mul_le_mul_of_nonneg_left (hgK _) (inv_nonneg.2 hℓ.le)
    _ = ENNReal.ofReal (K / ℓ * (b - a)) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]

lemma scaledTilt_ac (gbar : ℝ → ℝ) (ℓ : ℝ) : scaledTilt gbar ℓ ≪ volume :=
  withDensity_absolutelyContinuous _ _

namespace Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-- The sum over the permutations is the elementary symmetric polynomial of `1 + λX`. -/
lemma sum_weight (x : 𝒵 → ℝ) {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) (t : ℝ) :
    ∑ σ : Equiv.Perm (Fin k), D.weight x v t σ
      = ((D.n.factorial * (k - D.n).factorial : ℕ) : ℝ)
        * esym Finset.univ (k - D.n) fun i => 1 + t * x (v i) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.powersetCard (k - D.n) Finset.univ)
    (g := fun σ : Equiv.Perm (Fin k) => D.dropped σ)
    fun σ _ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, D.card_dropped h σ⟩]
  unfold esym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← D.card_dropped_eq h A (Finset.mem_powersetCard.1 hA).2, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [D.weight_eq, (Finset.mem_filter.1 hσ).2]

lemma one_add_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ) :
    1 + t * x ∈ Icc (0 : ℝ) 2 := by
  have h1 := D.ℓ_le_one
  have : |t * x| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _)
      (abs_le.2 hx)
  have := abs_le.1 this
  constructor <;> linarith [this.1, this.2]

lemma weight_nonneg {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {k : ℕ} (v : Fin k → 𝒵) {t : ℝ}
    (ht : t ∈ Icc (-D.ℓ) D.ℓ) (σ : Equiv.Perm (Fin k)) : 0 ≤ D.weight x v t σ :=
  Finset.prod_nonneg fun _ _ => (D.one_add_mem (hx _) ht).1

/-- The marginal of the tilt under `rawK`. -/
lemma rawK_fst (x : 𝒵 → ℝ) {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) {I : Set ℝ}
    (hI : MeasurableSet I) : D.rawK x v (Prod.fst ⁻¹' I)
      = ∫⁻ t in I, ∑ σ : Equiv.Perm (Fin k), ENNReal.ofReal (D.weight x v t σ) ∂D.tiltLaw := by
  have hw : ∀ σ : Equiv.Perm (Fin k), Measurable fun t => D.weight x v t σ := fun σ =>
    Finset.measurable_prod _ fun i _ => (measurable_id.mul_const _).const_add _
  rw [rawK, dif_pos h, lintegral_finsetSum _ fun σ _ => (hw σ).ennreal_ofReal, sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.map_apply (show Measurable fun t : ℝ => (t, D.file h v σ) from
    measurable_id.prodMk measurable_const) (measurable_fst hI)]
  exact withDensity_apply _ hI

/-- If the pool has a bounded score sum, the law of the tilt under `K_{H,d}` has a bounded density
relative to the tilt law. -/
lemma rawK_fst_le {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {k : ℕ} (h : D.n ≤ k)
    (v : Fin k → 𝒵) {T : ℝ} (hT : |∑ i, x (v i)| ≤ T)
    (hk : 0 < (k : ℝ) - T - 2 * ((k - D.n : ℕ) : ℝ)) {I : Set ℝ} (hI : MeasurableSet I) :
    D.rawK x v (Prod.fst ⁻¹' I)
      ≤ ENNReal.ofReal (Real.exp (((k - D.n : ℕ) : ℝ) * ((2 * T + 2 * ((k - D.n : ℕ) : ℝ))
          / ((k : ℝ) - T - 2 * ((k - D.n : ℕ) : ℝ))))) * D.tiltLaw I * D.rawK x v univ := by
  set R := Real.exp (((k - D.n : ℕ) : ℝ) * ((2 * T + 2 * ((k - D.n : ℕ) : ℝ))
          / ((k : ℝ) - T - 2 * ((k - D.n : ℕ) : ℝ)))) with hR
  have hT0 : 0 ≤ T := (abs_nonneg _).trans hT
  set W : ℝ → ℝ≥0∞ := fun t => ∑ σ : Equiv.Perm (Fin k), ENNReal.ofReal (D.weight x v t σ) with hW
  have hWm : Measurable W := Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => (measurable_id.mul_const _).const_add _).ennreal_ofReal
  have hsum : ∀ t ∈ Icc (-D.ℓ) D.ℓ, |∑ i, (1 + t * x (v i)) - k| ≤ T := by
    intro t ht
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      add_sub_cancel_left]
    rw [abs_mul]
    have h1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1, D.ℓ_le_one], by linarith [ht.2, D.ℓ_le_one]⟩
    calc |t| * |∑ i, x (v i)| ≤ 1 * T := mul_le_mul h1 hT (abs_nonneg _) zero_le_one
      _ = T := one_mul T
  have hratio : ∀ t ∈ Icc (-D.ℓ) D.ℓ, ∀ t' ∈ Icc (-D.ℓ) D.ℓ, W t ≤ ENNReal.ofReal R * W t' := by
    intro t ht t' ht'
    simp only [hW]
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => D.weight_nonneg hx v ht σ,
      ← ENNReal.ofReal_sum_of_nonneg fun σ _ => D.weight_nonneg hx v ht' σ,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, D.sum_weight x h v t, D.sum_weight x h v t']
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_le.1 (hsum t ht)
    have h2 := abs_le.1 (hsum t' ht')
    have := esym_ratio Finset.univ (a := fun i => 1 + t * x (v i))
      (b := fun i => 1 + t' * x (v i)) (fun i => (D.one_add_mem (hx _) ht).1)
      (fun i => (D.one_add_mem (hx _) ht').1) (fun i => (D.one_add_mem (hx _) ht').2)
      (k - D.n) hT0 (by linarith [h1.2]) (by linarith [h2.1]) hk
    calc _ ≤ ((D.n.factorial * (k - D.n).factorial : ℕ) : ℝ) *
          (R * esym Finset.univ (k - D.n) fun i => 1 + t' * x (v i)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsupp : ∀ᵐ t ∂D.tiltLaw, t ∈ Icc (-D.ℓ) D.ℓ := by
    rw [ae_iff]; exact D.tiltLaw_support
  have e1 := D.rawK_fst x h v hI
  have e2 := D.rawK_fst x h v MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ] at e2
  rw [e1, e2]
  have step : ∀ᵐ t' ∂D.tiltLaw, ∫⁻ t in I, W t ∂D.tiltLaw
      ≤ ENNReal.ofReal R * D.tiltLaw I * W t' := by
    filter_upwards [hsupp] with t' ht'
    calc ∫⁻ t in I, W t ∂D.tiltLaw ≤ ∫⁻ _ in I, ENNReal.ofReal R * W t' ∂D.tiltLaw := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hsupp] with t ht
          exact hratio t ht t' ht'
      _ = _ := by rw [setLIntegral_const]; ring
  calc ∫⁻ t in I, W t ∂D.tiltLaw = ∫⁻ _, (∫⁻ t in I, W t ∂D.tiltLaw) ∂D.tiltLaw := by simp
    _ ≤ ∫⁻ t', ENNReal.ofReal R * D.tiltLaw I * W t' ∂D.tiltLaw := lintegral_mono_ae step
    _ = _ := lintegral_const_mul _ hWm

lemma sum_listing (x : 𝒵 → ℝ) (H : Multiset 𝒵) : ∑ i, x (listing H i) = (H.map x).sum := by
  conv_rhs => rw [← pool_listing H]
  unfold pool
  rw [Multiset.map_map]
  rfl

/-- The same for the normalized law, and for a pool. -/
lemma proposalLaw_tilt_le {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {H : Multiset 𝒵}
    (h : D.n ≤ Multiset.card H) {T b : ℝ} (hT : |(H.map x).sum| ≤ T)
    (hk : 0 < (Multiset.card H : ℝ) - T - 2 * ((Multiset.card H - D.n : ℕ) : ℝ))
    (hb : ((Multiset.card H - D.n : ℕ) : ℝ) * ((2 * T + 2 * ((Multiset.card H - D.n : ℕ) : ℝ))
          / ((Multiset.card H : ℝ) - T - 2 * ((Multiset.card H - D.n : ℕ) : ℝ))) ≤ b)
    {I : Set ℝ} (hI : MeasurableSet I) :
    D.proposalLaw x H {y | y.1.1 ∈ I} ≤ ENNReal.ofReal (Real.exp b) * D.tiltLaw I := by
  have h1 := D.rawK_fst_le hx h (listing H) (T := T) (by rwa [sum_listing]) hk hI
  have e : {y : D.Draw | y.1.1 ∈ I} = (Prod.fst ⁻¹' I) ×ˢ (univ : Set 𝒰) := by
    ext y; simp
  rw [e]
  unfold proposalLaw normalize
  rw [Measure.prod_prod, measure_univ (μ := D.seedLaw), mul_one, Measure.smul_apply, smul_eq_mul]
  calc (D.rawK x (listing H) univ)⁻¹ * D.rawK x (listing H) (Prod.fst ⁻¹' I)
      ≤ (D.rawK x (listing H) univ)⁻¹
          * (ENNReal.ofReal (Real.exp b) * D.tiltLaw I * D.rawK x (listing H) univ) := by
        refine mul_le_mul_right (h1.trans ?_) _
        exact mul_le_mul_left (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hb)) _) _
    _ = (ENNReal.ofReal (Real.exp b) * D.tiltLaw I)
          * ((D.rawK x (listing H) univ)⁻¹ * D.rawK x (listing H) univ) := by ring
    _ ≤ (ENNReal.ofReal (Real.exp b) * D.tiltLaw I) * 1 :=
        mul_le_mul_right (ENNReal.inv_mul_le_one _) _
    _ = _ := mul_one _

/-- After conditioning on the question the density grows by at most `1/p₀`. -/
lemma keptLaw_tilt_le (q : 𝒬) {H : Multiset 𝒵} {I : Set ℝ} (hI : MeasurableSet I) {c : ℝ≥0∞}
    (h : D.proposalLaw (D.score q) H {y | y.1.1 ∈ I} ≤ c) {p₀ : ℝ} (hp : 0 < p₀)
    (hA : ENNReal.ofReal p₀ ≤ D.proposalLaw (D.score q) H (D.namedDraw q)) :
    D.keptLaw q H {y | y.1.1 ∈ I} ≤ ENNReal.ofReal (1 / p₀) * c := by
  unfold keptLaw
  rw [cond_apply (D.measurableSet_namedDraw q)]
  refine mul_le_mul' ?_ ((measure_mono inter_subset_right).trans h)
  rw [one_div, ENNReal.ofReal_inv_of_pos hp]
  exact ENNReal.inv_le_inv.2 hA

/-- The quantile of the ideal test lies in the range of the tilt. -/
lemma quantile_mem {q : 𝒬} {μ : ℝ} {H : Multiset 𝒵} (hG : D.tiltLaw ≪ volume)
    (h : D.tiltedLaw q μ H univ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    quantile ((D.keptLaw q H).map fun y => y.1.1) α ∈ Icc (-D.ℓ) D.ℓ := by
  have := D.isProbabilityMeasure_keptLaw h
  set c := quantile ((D.keptLaw q H).map fun y => y.1.1) α with hc
  have hsupp := D.keptLaw_support (q := q) (H := H)
  have hlev := D.level_ideal hG h h0 h1
  have hms : MeasurableSet {y : D.Draw | y.1.1 < c} :=
    measurableSet_lt (show Measurable fun y : D.Draw => y.1.1 from
      measurable_fst.comp measurable_fst) measurable_const
  constructor
  · by_contra hlt
    have : (D.keptLaw q H).real {y | y.1.1 < c} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hsupp)
      intro hy'
      have h3 : y.1.1 < c := hy
      linarith [not_le.1 hlt, hy'.1]
    linarith [hlev]
  · by_contra hlt
    have : (D.keptLaw q H).real {y | y.1.1 < c} = 1 := by
      rw [measureReal_def, show D.keptLaw q H {y | y.1.1 < c} = 1 from ?_, ENNReal.toReal_one]
      rw [← prob_compl_eq_zero_iff hms]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hsupp)
      intro hy'
      exact hy (lt_of_le_of_lt hy'.2 (not_le.1 hlt))
    linarith [hlev]

lemma exp_neg_le {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 2) : Real.exp (-(2 * μ)) ≤ 1 - μ := by
  rw [Real.exp_neg]
  have h2 := Real.add_one_le_exp (2 * μ)
  have h3 : (1 : ℝ) ≤ (1 - μ) * Real.exp (2 * μ) := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h3

/-- **Gain for one pool.**  If under `K^A_{H,d}` the tilt has a density of at most `L`, the ideal
test beats the level `α` by a definite amount.  Here `k = m - d` is the number of rejected rows. -/
lemma ideal_gain {q : 𝒬} {μ : ℝ} {H : Multiset 𝒵} (hG : D.tiltLaw ≪ volume)
    (h : D.tiltedLaw q μ H univ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 / 2) {L : ℝ} (hL : 0 < L)
    (hd : ∀ a b : ℝ, D.keptLaw q H {y | y.1.1 ∈ Icc a b} ≤ ENNReal.ofReal (L * (b - a))) {w : ℝ}
    (hw : ((D.m - (Multiset.card H - D.n) : ℕ) : ℝ) * μ = w) :
    α + min α (1 - α) * (w * Real.exp (-(2 * w)) / D.ℓ) / (8 * L) * Real.exp (-w)
      ≤ ∫ y, D.idealTest q α H y ∂D.tiltedLaw q μ H := by
  have := D.isProbabilityMeasure_keptLaw h
  have hl := D.ℓ_pos
  have hμa : |μ| ≤ 1 := by rw [abs_of_pos hμ0]; linarith
  set k := D.m - (Multiset.card H - D.n) with hk
  have hw0 : 0 ≤ w := by rw [← hw]; positivity
  have hm : Measurable fun y : D.Draw => y.1.1 := measurable_fst.comp measurable_fst
  have hgm : Measurable (D.ratio μ H) := (D.measurable_ratio μ).comp (measurable_const.prodMk
    measurable_id)
  have hexp : ∀ t : ℝ, D.ratio μ H t = (1 - t / D.ℓ * μ) ^ k := by
    intro t; unfold ratio; rw [div_mul_eq_mul_div]
  have hscale : ∀ t ∈ Icc (-D.ℓ) D.ℓ, -1 ≤ t / D.ℓ ∧ t / D.ℓ ≤ 1 := fun t ht =>
    ⟨by rw [le_div_iff₀ hl]; linarith [ht.1], by rw [div_le_one hl]; exact ht.2⟩
  have hpow : Real.exp (-(2 * w)) ≤ (1 - μ) ^ k := by
    rw [← hw, show -(2 * ((k : ℝ) * μ)) = (k : ℝ) * (-(2 * μ)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le hμ0.le hμ1) k
  have hgR : ∀ t ∈ Icc (-D.ℓ) D.ℓ, D.ratio μ H t ∈ Icc 0 (Real.exp w) := by
    intro t ht
    refine ⟨(D.ratio_mem hμa H ht).2.1, ?_⟩
    rw [hexp, ← hw, Real.exp_nat_mul]
    have h2 := hscale t ht
    refine pow_le_pow_left₀ (by nlinarith) ?_ k
    have := Real.add_one_le_exp μ
    nlinarith
  have hslope : ∀ t ∈ Icc (-D.ℓ) D.ℓ, ∀ t' ∈ Icc (-D.ℓ) D.ℓ, t ≤ t' →
      w * Real.exp (-(2 * w)) / D.ℓ * (t' - t) ≤ D.ratio μ H t - D.ratio μ H t' := by
    intro t _ t' ht' htt
    rw [hexp, hexp]
    have h2 : t / D.ℓ ≤ t' / D.ℓ := div_le_div_of_nonneg_right htt hl.le
    refine le_trans ?_ (slope_pow hμ0.le (by linarith) k (hscale t' ht').2 h2)
    rw [hw, ← sub_div]
    calc w * Real.exp (-(2 * w)) / D.ℓ * (t' - t)
        = w * Real.exp (-(2 * w)) * ((t' - t) / D.ℓ) := by ring
      _ ≤ w * (1 - μ) ^ k * ((t' - t) / D.ℓ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hw0)
            (div_nonneg (by linarith) hl.le)
  have hgain := tilt_gain (D.keptLaw q H) hm hgm h0 h1
    (κ := w * Real.exp (-(2 * w)) / D.ℓ) (by positivity) hL D.keptLaw_support
    (D.quantile_mem hG h h0 h1) hgR hslope (D.level_ideal hG h h0 h1) hd
  rw [D.integral_tilted hμa]
  have hne := ne_of_normalize_univ h
  have hint : Integrable (fun y : D.Draw => D.ratio μ H y.1.1) (D.keptLaw q H) := by
    refine Integrable.of_bound (hgm.comp hm).aestronglyMeasurable (Real.exp w) ?_
    filter_upwards [D.keptLaw_support (q := q) (H := H)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hgR _ hy).1]
    exact (hgR _ hy).2
  have hmass : ((D.keptLaw q H).withDensity fun y => ENNReal.ofReal (D.ratio μ H y.1.1)) univ
      = ENNReal.ofReal (∫ y, D.ratio μ H y.1.1 ∂D.keptLaw q H) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [D.keptLaw_support (q := q) (H := H)] with y hy
    exact (hgR _ hy).1
  rw [hmass] at hne ⊢
  set J := ∫ y, D.ratio μ H y.1.1 ∂D.keptLaw q H with hJ
  have hJ0 : 0 < J := by
    by_contra hle
    exact hne.1 (ENNReal.ofReal_eq_zero.2 (not_lt.1 hle))
  have hJ1 : J ≤ Real.exp w := by
    calc J ≤ ∫ _y, Real.exp w ∂D.keptLaw q H := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [D.keptLaw_support (q := q) (H := H)] with y hy
          exact (hgR _ hy).2
      _ = Real.exp w := by simp
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hJ0.le]
  have hE0 : 0 ≤ min α (1 - α) * (w * Real.exp (-(2 * w)) / D.ℓ) / (8 * L) := by
    have : 0 ≤ min α (1 - α) := le_min h0.le (by linarith)
    positivity
  have e : ∫ y, D.ratio μ H y.1.1 * D.idealTest q α H y ∂D.keptLaw q H
      = ∫ y, D.ratio μ H y.1.1 * (if y.1.1 < quantile ((D.keptLaw q H).map fun y => y.1.1) α
          then 1 else 0) ∂D.keptLaw q H := rfl
  rw [e]
  set G := min α (1 - α) * (w * Real.exp (-(2 * w)) / D.ℓ) / (8 * L) with hGdef
  calc α + G * Real.exp (-w) ≤ α + G * J⁻¹ := by
        have : Real.exp (-w) ≤ J⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ hJ0 hJ1
        have := mul_le_mul_of_nonneg_left this hE0
        linarith
    _ = J⁻¹ * (α * J + G) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain (inv_nonneg.2 hJ0.le)

end Design

end PriceOfDiscovery
