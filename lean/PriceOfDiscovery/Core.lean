import PriceOfDiscovery.Accept
import PriceOfDiscovery.Kernels

/-!
# The joint law of the pool and `(λ, S, U)`

`core`: the integral of a function of the pool and of `(λ, S, U)` over the event `A` is a sum over
`d` of a constant times an integral over `n + d` i.i.d. rows of the integral with respect to the
(unnormalized) law `K_{H,d}`, weighted by `r_μ`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]

/-- The product of two product measures is the product measure on the concatenated index set. -/
lemma lintegral_append (P : Measure 𝒵) [IsProbabilityMeasure P] (n d : ℕ)
    {f : (Fin (n + d) → 𝒵) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S, ∫⁻ E, f (Fin.append S E) ∂(Measure.pi fun _ : Fin d => P)
        ∂(Measure.pi fun _ : Fin n => P)
      = ∫⁻ v, f v ∂(Measure.pi fun _ : Fin (n + d) => P) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n ⊕ Fin d => 𝒵) fun _ => P
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin (n + d) => 𝒵) (fun _ => P)
    (finSumFinEquiv (m := n) (n := d))
  have h := h2.comp h1
  have e : ∀ p : (Fin n → 𝒵) × (Fin d → 𝒵),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + d) => 𝒵) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin d => 𝒵).symm p)
      = Fin.append p.1 p.2 := by
    intro p
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + d) => 𝒵) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin d => 𝒵).symm p) (Sum.inl i)
      rw [Fin.append_left]
      exact this
    · have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + d) => 𝒵) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin d => 𝒵).symm p) (Sum.inr i)
      rw [Fin.append_right]
      exact this
  rw [← h.lintegral_comp hf]
  refine Eq.trans ?_ (lintegral_prod _ (hf.comp h.measurable).aemeasurable).symm
  refine lintegral_congr fun S => lintegral_congr fun E => ?_
  exact congrArg f (e (S, E)).symm

/-- i.i.d. rows are exchangeable. -/
lemma lintegral_perm (P : Measure 𝒵) [IsProbabilityMeasure P] {k : ℕ} (σ : Equiv.Perm (Fin k))
    {f : (Fin k → 𝒵) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f (v ∘ σ) ∂(Measure.pi fun _ : Fin k => P) = ∫⁻ v, f v ∂(Measure.pi fun _ => P) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin k => 𝒵) (fun _ => P) σ.symm
  rw [← h.lintegral_comp hf]
  refine lintegral_congr fun v => congrArg f ?_
  funext i
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => 𝒵) σ.symm v (σ i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

namespace Design

variable (D : Design 𝒵 𝒰 𝒬)

/-- The integrand attached to a listed pool with the identity assignment. -/
noncomputable def integrand (x : 𝒵 → ℝ) (q : 𝒬) (μ : ℝ) (F : Multiset 𝒵 × D.Draw → ℝ≥0∞)
    {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) (t : ℝ) (u : 𝒰) : ℝ≥0∞ :=
  ENNReal.ofReal (D.weight x v t 1) *
    (D.namedDraw q).indicator
      (fun y => ENNReal.ofReal (D.ratio μ (pool v) y.1.1) * F (pool v, y)) ((t, D.file h v 1), u)

/-- `∫_A r_μ(λ) F(H, (λ,S,U))` with respect to the unnormalized `K_{H,d}` and a fresh seed. -/
noncomputable def poolInt (x : 𝒵 → ℝ) (q : 𝒬) (μ : ℝ) (F : Multiset 𝒵 × D.Draw → ℝ≥0∞)
    (H : Multiset 𝒵) : ℝ≥0∞ :=
  ∫⁻ y in D.namedDraw q, ENNReal.ofReal (D.ratio μ H y.1.1) * F (H, y)
    ∂((D.rawK x (listing H)).prod D.seedLaw)

lemma measurable_integrand {x : 𝒵 → ℝ} (hx : Measurable x) (q : 𝒬) (μ : ℝ)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) {k : ℕ} (h : D.n ≤ k) :
    Measurable fun p : (Fin k → 𝒵) × ℝ × 𝒰 => D.integrand x q μ F h p.1 p.2.1 p.2.2 := by
  have hd : Measurable fun p : (Fin k → 𝒵) × ℝ × 𝒰 =>
      (((p.2.1, D.file h p.1 1), p.2.2) : D.Draw) :=
    ((measurable_fst.comp measurable_snd).prodMk
      ((D.measurable_file h 1).comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd)
  have hp : Measurable fun p : (Fin k → 𝒵) × ℝ × 𝒰 => pool p.1 :=
    measurable_pool.comp measurable_fst
  unfold integrand
  refine ((D.measurable_weight hx 1).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).ennreal_ofReal.mul ?_
  have e : (fun p : (Fin k → 𝒵) × ℝ × 𝒰 => (D.namedDraw q).indicator
      (fun y => ENNReal.ofReal (D.ratio μ (pool p.1) y.1.1) * F (pool p.1, y))
        ((p.2.1, D.file h p.1 1), p.2.2))
      = ({p | (((p.2.1, D.file h p.1 1), p.2.2) : D.Draw) ∈ D.namedDraw q}).indicator
        fun p => ENNReal.ofReal (D.ratio μ (pool p.1) p.2.1)
          * F (pool p.1, ((p.2.1, D.file h p.1 1), p.2.2)) := by
    funext p
    by_cases hp : (((p.2.1, D.file h p.1 1), p.2.2) : D.Draw) ∈ D.namedDraw q
    · rw [indicator_of_mem hp, indicator_of_mem (by exact hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (by exact hp)]
  rw [e]
  refine Measurable.indicator ?_ (hd (D.measurableSet_namedDraw q))
  exact ((D.measurable_ratio μ).comp
    (hp.prodMk (measurable_fst.comp measurable_snd))).ennreal_ofReal.mul (hF.comp (hp.prodMk hd))

/-- The sum over all assignments of a listed pool is the integral with respect to `K_{H,d}`. -/
lemma sum_integrand {x : 𝒵 → ℝ} (hx : Measurable x) (q : 𝒬) (μ : ℝ)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) :
    ∑ σ : Equiv.Perm (Fin k), ∫⁻ t, ∫⁻ u, D.integrand x q μ F h (v ∘ σ) t u ∂D.seedLaw ∂D.tiltLaw
      = D.poolInt x q μ F (pool v) := by
  have hg : Measurable fun y : D.Draw => (D.namedDraw q).indicator
      (fun y => ENNReal.ofReal (D.ratio μ (pool v) y.1.1) * F (pool v, y)) y := by
    refine Measurable.indicator ?_ (D.measurableSet_namedDraw q)
    exact ((D.measurable_ratio μ).comp (measurable_const.prodMk
      (measurable_fst.comp measurable_fst))).ennreal_ofReal.mul
        (hF.comp (measurable_const.prodMk measurable_id))
  unfold poolInt
  rw [← lintegral_indicator (D.measurableSet_namedDraw q), D.rawK_listing,
    lintegral_prod _ hg.aemeasurable, rawK, dif_pos h, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw : Measurable fun t => ENNReal.ofReal (D.weight x v t σ) :=
    ((D.measurable_weight hx σ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hi := hg.lintegral_prod_right' (ν := D.seedLaw)
  have hf : Measurable fun t : ℝ => (t, D.file h v σ) := measurable_id.prodMk measurable_const
  rw [lintegral_map hi hf]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ hw (hi.comp hf)).symm
  refine lintegral_congr fun t => ?_
  refine Eq.trans ?_ (lintegral_const_mul _ (hg.comp
    (measurable_const.prodMk measurable_id : Measurable fun u : 𝒰 => ((t, D.file h v σ), u))))
  refine lintegral_congr fun u => ?_
  unfold integrand
  rw [pool_comp_perm]
  rfl

/-- The constant that belongs to `d` accepted rows. -/
noncomputable def coef (d : ℕ) : ℝ≥0∞ :=
  (D.m.choose d : ℝ≥0∞) * ENNReal.ofReal ((D.ℓ / (1 + D.ℓ)) ^ (D.m - d) * (1 / (1 + D.ℓ)) ^ d)

lemma measurable_integral_integrand {x : 𝒵 → ℝ} (hx : Measurable x) (q : 𝒬) (μ : ℝ)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) {k : ℕ} (h : D.n ≤ k) :
    Measurable fun v : Fin k → 𝒵 =>
      ∫⁻ t, ∫⁻ u, D.integrand x q μ F h v t u ∂D.seedLaw ∂D.tiltLaw := by
  have h0 := D.measurable_integrand hx q μ hF h
  generalize D.integrand x q μ F h = I at h0 ⊢
  have hf : Measurable fun p : ((Fin k → 𝒵) × ℝ) × 𝒰 => (p.1.1, (p.1.2, p.2)) := by fun_prop
  have h1 : Measurable fun p : ((Fin k → 𝒵) × ℝ) × 𝒰 => I p.1.1 p.1.2 p.2 := h0.comp hf
  have h2 : Measurable fun p : (Fin k → 𝒵) × ℝ => ∫⁻ u, I p.1 p.2 u ∂D.seedLaw :=
    h1.lintegral_prod_right'
  exact h2.lintegral_prod_right'

lemma factorial_mul_integral (P : Measure 𝒵) [IsProbabilityMeasure P] {x : 𝒵 → ℝ}
    (hx : Measurable x) (q : 𝒬) (μ : ℝ) {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F)
    {k : ℕ} (h : D.n ≤ k) :
    (k.factorial : ℝ≥0∞) * ∫⁻ v, ∫⁻ t, ∫⁻ u, D.integrand x q μ F h v t u ∂D.seedLaw ∂D.tiltLaw
        ∂(Measure.pi fun _ : Fin k => P)
      = ∫⁻ v, D.poolInt x q μ F (pool v) ∂(Measure.pi fun _ : Fin k => P) := by
  have hm := D.measurable_integral_integrand hx q μ hF h
  have hperm : ∀ σ : Equiv.Perm (Fin k), Measurable fun v : Fin k → 𝒵 => v ∘ σ := fun σ =>
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  generalize hI : (fun v : Fin k → 𝒵 =>
    ∫⁻ t, ∫⁻ u, D.integrand x q μ F h v t u ∂D.seedLaw ∂D.tiltLaw) = I at hm
  have hI' : ∀ v, ∫⁻ t, ∫⁻ u, D.integrand x q μ F h v t u ∂D.seedLaw ∂D.tiltLaw = I v := fun v =>
    congrFun hI v
  have hs : ∀ v, D.poolInt x q μ F (pool v) = ∑ σ : Equiv.Perm (Fin k), I (v ∘ σ) := fun v => by
    rw [← D.sum_integrand hx q μ hF h v]
    exact Finset.sum_congr rfl fun σ _ => hI' _
  rw [lintegral_congr hs,
    lintegral_finsetSum (f := fun (σ : Equiv.Perm (Fin k)) v => I (v ∘ σ)) _
      fun σ _ => hm.comp (hperm σ),
    Finset.sum_congr rfl fun σ _ => lintegral_perm P σ hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma weight_append (x : 𝒵 → ℝ) {d : ℕ} (S : Fin D.n → 𝒵) (E : Fin d → 𝒵) (t : ℝ) :
    D.weight x (Fin.append S E) t 1 = ∏ i, (1 + t * x (E i)) := by
  unfold weight
  rw [Finset.prod_filter, Fin.prod_univ_add]
  have h1 : ∀ i : Fin D.n, ¬ D.n ≤ (Fin.castAdd d i).val := fun i => by
    simp only [Fin.val_castAdd, not_le]; exact i.isLt
  simp only [h1, if_false, Finset.prod_const_one, one_mul]
  simp

lemma file_append {d : ℕ} (S : Fin D.n → 𝒵) (E : Fin d → 𝒵) :
    D.file (Nat.le_add_right D.n d) (Fin.append S E) 1 = S := by
  funext i
  exact Fin.append_left S E i

lemma accept_mem {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ)
    (z : 𝒵) : 1 / (1 + D.ℓ) * (1 + t * x z) ∈ Icc (0 : ℝ) 1 := by
  have hl := D.ℓ_pos
  have hl1 := D.ℓ_le_one
  have habs : |t * x z| ≤ D.ℓ := by
    rw [abs_mul]
    calc |t| * |x z| ≤ D.ℓ * 1 :=
          mul_le_mul (abs_le.2 ht) (abs_le.2 (hx z)) (abs_nonneg _) hl.le
      _ = D.ℓ := mul_one _
  have h := abs_le.1 habs
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · rw [one_div, inv_mul_le_iff₀ (by linarith)]
    linarith

lemma mean_step (P : Measure 𝒵) [IsProbabilityMeasure P] {x : 𝒵 → ℝ} (hxm : Measurable x)
    (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ) :
    0 ≤ 1 - t * (∫ z, x z ∂P) / D.ℓ ∧
    ∫⁻ z, ENNReal.ofReal (1 - 1 / (1 + D.ℓ) * (1 + t * x z)) ∂P
      = ENNReal.ofReal (D.ℓ / (1 + D.ℓ) * (1 - t * (∫ z, x z ∂P) / D.ℓ)) := by
  have hl := D.ℓ_pos
  have hint : Integrable x P :=
    Integrable.of_bound hxm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_le.2 (hx z))
  have hint' : Integrable (fun z => 1 - 1 / (1 + D.ℓ) * (1 + t * x z)) P :=
    (integrable_const _).sub (((integrable_const _).add (hint.const_mul t)).const_mul _)
  have hnn : ∀ z, 0 ≤ 1 - 1 / (1 + D.ℓ) * (1 + t * x z) := fun z => by
    have := (D.accept_mem hx ht z).2; linarith
  have hval : ∫ z, (1 - 1 / (1 + D.ℓ) * (1 + t * x z)) ∂P
      = D.ℓ / (1 + D.ℓ) * (1 - t * (∫ z, x z ∂P) / D.ℓ) := by
    rw [integral_sub (g := fun z => 1 / (1 + D.ℓ) * (1 + t * x z)) (integrable_const _)
      (((integrable_const _).add (hint.const_mul t)).const_mul _), integral_const_mul,
      integral_add (g := fun z => t * x z) (integrable_const _) (hint.const_mul t),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    field_simp
    ring
  constructor
  · have h1 : 0 ≤ D.ℓ / (1 + D.ℓ) * (1 - t * (∫ z, x z ∂P) / D.ℓ) := by
      rw [← hval]; exact integral_nonneg hnn
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  · rw [← hval, ofReal_integral_eq_lintegral_ofReal hint' (Filter.Eventually.of_forall hnn)]

/-- The integral over the secret rows and the acceptance uniforms. -/
lemma inner_integral (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) (S : Fin D.n → 𝒵) (u : 𝒰) {t : ℝ}
    (ht : t ∈ Icc (-D.ℓ) D.ℓ) :
    ∫⁻ r, (D.namedDraw q).indicator
        (fun y => F (pool S + (D.accepted (D.score q) t r).val.map (fun j => (r j).1), y))
        ((t, S), u) ∂(Measure.pi fun _ : Fin D.m => P.prod unif)
      = ∑ d ∈ Finset.range (D.m + 1), D.coef d *
          ∫⁻ E, D.integrand (D.score q) q (∫ z, D.score q z ∂P) F (Nat.le_add_right D.n d)
            (Fin.append S E) t u ∂(Measure.pi fun _ : Fin d => P) := by
  set x := D.score q with hxdef
  set μ := ∫ z, x z ∂P with hμ
  have hl := D.ℓ_pos
  have hxm : Measurable x := D.score_measurable q
  have hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1 := D.score_mem q
  by_cases hy : (((t, S), u) : D.Draw) ∈ D.namedDraw q
  · simp only [indicator_of_mem hy]
    have hp : Measurable fun z => 1 / (1 + D.ℓ) * (1 + t * x z) :=
      (measurable_const.add (hxm.const_mul t)).const_mul _
    have hG : Measurable fun H : Multiset 𝒵 => F (pool S + H, ((t, S), u)) := by
      refine hF.comp (Measurable.prodMk ?_ measurable_const)
      refine measurable_multiset_iff.2 fun k => ?_
      simp only [← pool_append]
      exact measurable_pool.comp ((measurable_append D.n k).comp
        (measurable_const.prodMk measurable_id))
    have := lintegral_accept P hp (fun z => (D.accept_mem hx ht z).1)
      (fun z => (D.accept_mem hx ht z).2) D.m hG
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨hr0, hb⟩ := D.mean_step P hxm hx ht
    rw [hb]
    unfold accInt coef
    have hcong : ∀ E : Fin d → 𝒵,
        D.integrand x q μ F (Nat.le_add_right D.n d) (Fin.append S E) t u
        = ENNReal.ofReal ((1 - t * μ / D.ℓ) ^ (D.m - d)) *
          (ENNReal.ofReal (∏ i, (1 + t * x (E i))) * F (pool S + pool E, ((t, S), u))) := by
      intro E
      unfold integrand
      rw [D.file_append, indicator_of_mem hy, D.weight_append, pool_append]
      unfold ratio
      simp only [Multiset.card_add, card_pool, Nat.add_sub_cancel_left]
      ring
    have hmeas : Measurable fun E : Fin d → 𝒵 =>
        ENNReal.ofReal (∏ i, (1 + t * x (E i))) * F (pool S + pool E, ((t, S), u)) :=
      (Finset.measurable_prod _ fun i _ => measurable_const.add
        ((hxm.comp (measurable_pi_apply i)).const_mul t)).ennreal_ofReal.mul
        (hG.comp measurable_pool)
    rw [lintegral_congr hcong, lintegral_const_mul _ hmeas]
    have hprod : ∀ E : Fin d → 𝒵,
        (∏ i, ENNReal.ofReal (1 / (1 + D.ℓ) * (1 + t * x (E i))))
          * F (pool S + pool E, ((t, S), u))
        = ENNReal.ofReal ((1 / (1 + D.ℓ)) ^ d) *
          (ENNReal.ofReal (∏ i, (1 + t * x (E i))) * F (pool S + pool E, ((t, S), u))) := by
      intro E
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (D.accept_mem hx ht (E i)).1,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
    rw [lintegral_congr hprod, lintegral_const_mul _ hmeas]
    rw [← ENNReal.ofReal_pow (mul_nonneg (by positivity) hr0), mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  · simp only [indicator_of_notMem hy, lintegral_zero]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    have : ∀ E : Fin d → 𝒵,
        D.integrand x q μ F (Nat.le_add_right D.n d) (Fin.append S E) t u = 0 := by
      intro E
      unfold integrand
      rw [D.file_append, indicator_of_notMem hy, mul_zero]
    simp [this]

/-- Interchange of the order of integration. -/
lemma lintegral_swap4 {X₂ X₃ X₄ : Type*} [MeasurableSpace X₂]
    [MeasurableSpace X₃] [MeasurableSpace X₄] (μ₂ : Measure X₂) (μ₃ : Measure X₃)
    (μ₄ : Measure X₄) [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] {g : X₂ → X₃ → X₄ → ℝ≥0∞}
    (hg : Measurable fun p : (X₂ × X₃) × X₄ => g p.1.1 p.1.2 p.2) :
    ∫⁻ u, ∫⁻ t, ∫⁻ e, g u t e ∂μ₄ ∂μ₃ ∂μ₂ = ∫⁻ e, ∫⁻ t, ∫⁻ u, g u t e ∂μ₂ ∂μ₃ ∂μ₄ := by
  have h1 : ∀ u, Measurable fun p : X₃ × X₄ => g u p.1 p.2 := fun u =>
    hg.comp (show Measurable fun p : X₃ × X₄ => ((u, p.1), p.2) by fun_prop)
  have h2 : ∀ e, Measurable fun p : X₂ × X₃ => g p.1 p.2 e := fun e =>
    hg.comp (show Measurable fun p : X₂ × X₃ => ((p.1, p.2), e) by fun_prop)
  have h3 : Measurable fun p : (X₂ × X₄) × X₃ => g p.1.1 p.2 p.1.2 :=
    hg.comp (show Measurable fun p : (X₂ × X₄) × X₃ => ((p.1.1, p.2), p.1.2) by fun_prop)
  have h4 : Measurable fun p : X₂ × X₄ => ∫⁻ t, g p.1 t p.2 ∂μ₃ := h3.lintegral_prod_right'
  calc ∫⁻ u, ∫⁻ t, ∫⁻ e, g u t e ∂μ₄ ∂μ₃ ∂μ₂ = ∫⁻ u, ∫⁻ e, ∫⁻ t, g u t e ∂μ₃ ∂μ₄ ∂μ₂ :=
        lintegral_congr fun u => lintegral_lintegral_swap (h1 u).aemeasurable
    _ = ∫⁻ e, ∫⁻ u, ∫⁻ t, g u t e ∂μ₃ ∂μ₂ ∂μ₄ := lintegral_lintegral_swap h4.aemeasurable
    _ = ∫⁻ e, ∫⁻ t, ∫⁻ u, g u t e ∂μ₂ ∂μ₃ ∂μ₄ :=
        lintegral_congr fun e => lintegral_lintegral_swap (h2 e).aemeasurable

/-- Fubini for an experiment `(x, t, r)` whose integral over `r` is a finite sum. -/
lemma lintegral_assemble {X T R : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace R] (μX : Measure X) (μT : Measure T) (μR : Measure R) [SFinite μX]
    [SFinite μT] [SFinite μR] {Φ : X × (T × R) → ℝ≥0∞} (hΦ : Measurable Φ) (s : Finset ℕ)
    (c : ℕ → ℝ≥0∞) {Γ : ℕ → X → T → ℝ≥0∞}
    (hΓ : ∀ d, Measurable fun p : X × T => Γ d p.1 p.2)
    (h : ∀ x, ∀ᵐ t ∂μT, ∫⁻ r, Φ (x, (t, r)) ∂μR = ∑ d ∈ s, c d * Γ d x t) :
    ∫⁻ p, Φ p ∂(μX.prod (μT.prod μR)) = ∑ d ∈ s, c d * ∫⁻ x, ∫⁻ t, Γ d x t ∂μT ∂μX := by
  have hx : ∀ x, Measurable fun q : T × R => Φ (x, q) := fun x => hΦ.comp measurable_prodMk_left
  have hΓx : ∀ d x, Measurable fun t => Γ d x t := fun d x => (hΓ d).comp measurable_prodMk_left
  have hΓi : ∀ d, Measurable fun x => ∫⁻ t, Γ d x t ∂μT := fun d => (hΓ d).lintegral_prod_right'
  have s1 : ∀ x, ∫⁻ q, Φ (x, q) ∂(μT.prod μR) = ∑ d ∈ s, c d * ∫⁻ t, Γ d x t ∂μT := by
    intro x
    rw [lintegral_prod (fun q => Φ (x, q)) (hx x).aemeasurable, lintegral_congr_ae (h x),
      lintegral_finsetSum (f := fun d t => c d * Γ d x t) _ fun d _ => (hΓx d x).const_mul _]
    exact Finset.sum_congr rfl fun d _ => lintegral_const_mul _ (hΓx d x)
  rw [lintegral_prod _ hΦ.aemeasurable, lintegral_congr s1,
    lintegral_finsetSum (f := fun d x => c d * ∫⁻ t, Γ d x t ∂μT) _
      fun d _ => (hΓi d).const_mul _]
  exact Finset.sum_congr rfl fun d _ => lintegral_const_mul _ (hΓi d)

/-- The integral over the accepted rows, given `(S, U)` and the tilt. -/
noncomputable def accPart (P : Measure 𝒵) (q : 𝒬) (F : Multiset 𝒵 × D.Draw → ℝ≥0∞) (d : ℕ)
    (p : (Fin D.n → 𝒵) × 𝒰) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ E, D.integrand (D.score q) q (∫ z, D.score q z ∂P) F (Nat.le_add_right D.n d)
    (Fin.append p.1 E) t p.2 ∂(Measure.pi fun _ : Fin d => P)

lemma measurable_append_integrand (P : Measure 𝒵) (q : 𝒬) {F : Multiset 𝒵 × D.Draw → ℝ≥0∞}
    (hF : Measurable F) (d : ℕ) :
    Measurable fun p : (((Fin D.n → 𝒵) × 𝒰) × ℝ) × (Fin d → 𝒵) =>
      D.integrand (D.score q) q (∫ z, D.score q z ∂P) F (Nat.le_add_right D.n d)
        (Fin.append p.1.1.1 p.2) p.1.2 p.1.1.2 := by
  have h0 := D.measurable_integrand (D.score_measurable q) q (∫ z, D.score q z ∂P) hF
    (Nat.le_add_right D.n d)
  generalize D.integrand (D.score q) q (∫ z, D.score q z ∂P) F (Nat.le_add_right D.n d) = I
    at h0 ⊢
  have h1 : Measurable fun p : (((Fin D.n → 𝒵) × 𝒰) × ℝ) × (Fin d → 𝒵) =>
      Fin.append p.1.1.1 p.2 :=
    (measurable_append D.n d).comp
      (show Measurable fun p : (((Fin D.n → 𝒵) × 𝒰) × ℝ) × (Fin d → 𝒵) => (p.1.1.1, p.2) by
        fun_prop)
  have h2 : Measurable fun p : (((Fin D.n → 𝒵) × 𝒰) × ℝ) × (Fin d → 𝒵) =>
      (Fin.append p.1.1.1 p.2, (p.1.2, p.1.1.2)) := h1.prodMk (by fun_prop)
  exact h0.comp h2

lemma measurable_accPart (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) (d : ℕ) :
    Measurable fun p : ((Fin D.n → 𝒵) × 𝒰) × ℝ => D.accPart P q F d p.1 p.2 :=
  (D.measurable_append_integrand P q hF d).lintegral_prod_right'

lemma lintegral_accPart (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) (d : ℕ) :
    ∫⁻ p, ∫⁻ t, D.accPart P q F d p t ∂D.tiltLaw
        ∂((Measure.pi fun _ : Fin D.n => P).prod D.seedLaw)
      = ((D.n + d).factorial : ℝ≥0∞)⁻¹ *
            ∫⁻ v, D.poolInt (D.score q) q (∫ z, D.score q z ∂P) F (pool v)
              ∂(Measure.pi fun _ : Fin (D.n + d) => P) := by
  have hm := D.measurable_integral_integrand (D.score_measurable q) q (∫ z, D.score q z ∂P) hF
    (Nat.le_add_right D.n d)
  have hg := D.measurable_append_integrand P q hF d
  have ho : Measurable fun p : (Fin D.n → 𝒵) × 𝒰 => ∫⁻ t, D.accPart P q F d p t ∂D.tiltLaw :=
    (D.measurable_accPart P q hF d).lintegral_prod_right'
  rw [← D.factorial_mul_integral P (D.score_measurable q) q _ hF (Nat.le_add_right D.n d),
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero _))
      (by finiteness), one_mul, lintegral_prod _ ho.aemeasurable]
  unfold accPart
  generalize D.integrand (D.score q) q (∫ z, D.score q z ∂P) F (Nat.le_add_right D.n d) = I
    at hm hg ⊢
  rw [← lintegral_append P D.n d hm]
  refine lintegral_congr fun S => ?_
  exact lintegral_swap4 (g := fun u t E => I (Fin.append S E) t u) D.seedLaw D.tiltLaw
    (Measure.pi fun _ : Fin d => P)
    (hg.comp (show Measurable fun p : (𝒰 × ℝ) × (Fin d → 𝒵) =>
      ((((S, p.1.1), p.1.2), p.2) : (((Fin D.n → 𝒵) × 𝒰) × ℝ) × (Fin d → 𝒵)) by fun_prop))

/-- **The joint law of the pool and `(λ, S, U)` on the event `A`.** -/
theorem core (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)
    {F : Multiset 𝒵 × D.Draw → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in D.named q, F (D.poolWith (D.score q) ω, D.trueDraw ω) ∂D.stage1Law P
      = ∑ d ∈ Finset.range (D.m + 1), D.coef d *
          (((D.n + d).factorial : ℝ≥0∞)⁻¹ *
            ∫⁻ v, D.poolInt (D.score q) q (∫ z, D.score q z ∂P) F (pool v)
              ∂(Measure.pi fun _ : Fin (D.n + d) => P)) := by
  have hΦ : Measurable ((D.named q).indicator
      fun ω => F (D.poolWith (D.score q) ω, D.trueDraw ω)) :=
    (hF.comp ((D.measurable_poolWith (D.score_measurable q)).prodMk D.measurable_trueDraw)).indicator
      (D.measurableSet_named q)
  have hsupp : ∀ᵐ t ∂D.tiltLaw, t ∈ Icc (-D.ℓ) D.ℓ := D.tiltLaw_support
  rw [← lintegral_indicator (D.measurableSet_named q)]
  refine (lintegral_assemble ((Measure.pi fun _ : Fin D.n => P).prod D.seedLaw) D.tiltLaw
    (Measure.pi fun _ : Fin D.m => P.prod unif) hΦ (Finset.range (D.m + 1)) D.coef
    (Γ := D.accPart P q F) (D.measurable_accPart P q hF) ?_).trans ?_
  · intro p
    filter_upwards [hsupp] with t ht
    refine Eq.trans ?_ (D.inner_integral P q hF p.1 p.2 ht)
    refine lintegral_congr fun r => ?_
    by_cases h : D.agent p = some q
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h)]
      rfl
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]
  · exact Finset.sum_congr rfl fun d _ => by rw [D.lintegral_accPart P q hF d]

end Design

end PriceOfDiscovery
