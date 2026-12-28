import PriceOfDiscovery.PoolBound

/-!
# Theorem 4(d): under the null next to `P`, most pools are good
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

/-- Chebyshev's inequality for a sum of i.i.d. variables with values in `[-1,1]`. -/
lemma pi_sum_tail {W : Type*} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    {g : W → ℝ} (hg : Measurable g) (hg1 : ∀ w, |g w| ≤ 1) (d : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin d => ρ) {w | c ≤ |∑ i, g (w i) - d * ∫ z, g z ∂ρ|}
      ≤ ENNReal.ofReal (d / c ^ 2) := by
  have hL : MemLp g 2 ρ := MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun w => hg1 w)
  have hgi : Integrable g ρ := hL.integrable (by norm_num)
  set X : (Fin d → W) → ℝ := ∑ i, fun w => g (w i) with hX
  have hXa : ∀ w, X w = ∑ i, g (w i) := fun w => by simp [hX]
  have hXL : MemLp X 2 (Measure.pi fun _ : Fin d => ρ) :=
    memLp_finsetSum' _ fun i _ => hL.comp_measurePreserving (measurePreserving_eval _ i)
  have hmean : ∫ w, X w ∂(Measure.pi fun _ : Fin d => ρ) = d * ∫ z, g z ∂ρ := by
    simp only [hXa]
    rw [integral_finsetSum (f := fun (i : Fin d) (w : Fin d → W) => g (w i)) _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin d => ρ) i).integrable_comp_of_integrable hgi]
    have : ∀ i : Fin d, ∫ w, g (w i) ∂(Measure.pi fun _ : Fin d => ρ) = ∫ z, g z ∂ρ := fun i =>
      integral_comp_eval (μ := fun _ : Fin d => ρ) hg.aestronglyMeasurable
    simp [this]
  have hvar : variance X (Measure.pi fun _ : Fin d => ρ) ≤ d := by
    rw [hX, variance_sum_pi fun _ => hL]
    have h1 : variance g ρ ≤ 1 := by
      refine (variance_le_expectation_sq hg.aestronglyMeasurable).trans ?_
      calc ∫ w, (g ^ 2) w ∂ρ ≤ ∫ _w, (1 : ℝ) ∂ρ := by
            refine integral_mono hL.integrable_sq (integrable_const _) fun w => ?_
            have := hg1 w
            simpa [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg _) this
        _ = 1 := by simp
    calc ∑ _i : Fin d, variance g ρ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun _ _ => h1
      _ = d := by simp
  have h := meas_ge_le_variance_div_sq hXL hc
  rw [hmean] at h
  simp only [hXa] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (by positivity)))

namespace Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-- The same design with the agent that always names `q`. -/
abbrev always (q : 𝒬) : Design 𝒵 𝒰 𝒬 :=
  { D with
    agent := fun _ => some q
    agent_measurable := fun _ => MeasurableSet.const _ }

/-- The rows of the pool are the search file and the accepted rows. -/
lemma card_poolWith (x : 𝒵 → ℝ) (ω : D.Stage1) :
    Multiset.card (D.poolWith x ω) = D.n + (D.accepted x ω.2.1 ω.2.2).card := by
  simp [poolWith, pool]

lemma accepted_card_le (x : 𝒵 → ℝ) (t : ℝ) (r : Fin D.m → 𝒵 × ℝ) : (D.accepted x t r).card ≤ D.m := by
  simpa using Finset.card_le_univ (D.accepted x t r)

/-- The number of rejected rows as a sum. -/
lemma rejected_eq (x : 𝒵 → ℝ) (t : ℝ) (r : Fin D.m → 𝒵 × ℝ) :
    ((D.m - (D.accepted x t r).card : ℕ) : ℝ)
      = ∑ j, if (r j).2 ≤ 1 / (1 + D.ℓ) * (1 + t * x (r j).1) then (0 : ℝ) else 1 := by
  rw [Nat.cast_sub (D.accepted_card_le x t r)]
  have h1 : ((D.accepted x t r).card : ℝ)
      = ∑ j, if (r j).2 ≤ 1 / (1 + D.ℓ) * (1 + t * x (r j).1) then (1 : ℝ) else 0 := by
    unfold accepted
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h1, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  have h2 : ∀ j : Fin D.m, ((if (r j).2 ≤ 1 / (1 + D.ℓ) * (1 + t * x (r j).1) then (0 : ℝ) else 1)
      + if (r j).2 ≤ 1 / (1 + D.ℓ) * (1 + t * x (r j).1) then (1 : ℝ) else 0) = 1 := by
    intro j; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h2 j]
  simp

/-- The score sum of the pool is that of the search file up to at most `m`. -/
lemma sum_poolWith {x : 𝒵 → ℝ} (hx : ∀ z, x z ∈ Icc (-1 : ℝ) 1) (ω : D.Stage1) :
    |((D.poolWith x ω).map x).sum| ≤ |∑ i, x (ω.1.1 i)| + D.m := by
  have e : ((D.poolWith x ω).map x).sum
      = ∑ i, x (ω.1.1 i) + ∑ j ∈ D.accepted x ω.2.1 ω.2.2, x (ω.2.2 j).1 := by
    unfold poolWith pool
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    rfl
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  calc |∑ j ∈ D.accepted x ω.2.1 ω.2.2, x (ω.2.2 j).1|
      ≤ ∑ j ∈ D.accepted x ω.2.1 ω.2.2, |x (ω.2.2 j).1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ D.accepted x ω.2.1 ω.2.2, (1 : ℝ) := Finset.sum_le_sum fun j _ => abs_le.2 (hx _)
    _ = ((D.accepted x ω.2.1 ω.2.2).card : ℝ) := by simp
    _ ≤ D.m := by exact_mod_cast D.accepted_card_le x ω.2.1 ω.2.2

variable (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (q : 𝒬)

/-- The score sum of the search file is of order `√n` under a law with mean score zero. -/
lemma file_tail (h0 : ∫ z, D.score q z ∂P₀ = 0) {c : ℝ} (hc : 0 < c) :
    D.stage1Law P₀ {ω | c ≤ |∑ i, D.score q (ω.1.1 i)|} ≤ ENNReal.ofReal (D.n / c ^ 2) := by
  have hm := D.score_measurable q
  have h := pi_sum_tail P₀ hm (fun z => abs_le.2 (D.score_mem q z)) D.n hc
  rw [h0, mul_zero] at h
  simp only [sub_zero] at h
  have hB : MeasurableSet {S : Fin D.n → 𝒵 | c ≤ |∑ i, D.score q (S i)|} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
      hm.comp (measurable_pi_apply i)).abs
  have b := (measurePreserving_fst (μ := (Measure.pi fun _ : Fin D.n => P₀).prod D.seedLaw)
    (ν := D.tiltLaw.prod (Measure.pi fun _ : Fin D.m => P₀.prod unif))).measure_preimage
      (measurable_fst hB).nullMeasurableSet
  have c' := (measurePreserving_fst (μ := Measure.pi fun _ : Fin D.n => P₀)
      (ν := D.seedLaw)).measure_preimage hB.nullMeasurableSet
  exact (b.trans c').le.trans h

/-- Given the tilt, a secret row is rejected with probability `ℓ/(1+ℓ)` if its mean score is zero. -/
lemma mean_reject (h0 : ∫ z, D.score q z ∂P₀ = 0) {t : ℝ} (ht : t ∈ Icc (-D.ℓ) D.ℓ) :
    ∫ w : 𝒵 × ℝ, (if w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1) then (0 : ℝ) else 1)
      ∂(P₀.prod unif) = D.ℓ / (1 + D.ℓ) := by
  have hl := D.ℓ_pos
  have hms : MeasurableSet {w : 𝒵 × ℝ | w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1)} :=
    measurableSet_le measurable_snd ((((D.score_measurable q).comp measurable_fst).const_mul
      t).const_add 1 |>.const_mul _)
  have hgm : Measurable fun w : 𝒵 × ℝ =>
      (if w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1) then (0 : ℝ) else 1) :=
    Measurable.ite hms measurable_const measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by
    change (0 : ℝ) ≤ if _ then _ else _
    split_ifs <;> simp) hgm.aestronglyMeasurable]
  have e : ∀ w : 𝒵 × ℝ, ENNReal.ofReal
      (if w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1) then (0 : ℝ) else 1)
      = if w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1) then (0 : ℝ≥0∞) else 1 := by
    intro w; split_ifs <;> simp
  simp only [e]
  rw [lintegral_prod _ (Measurable.ite hms measurable_const measurable_const).aemeasurable]
  have h2 := (D.mean_step P₀ (D.score_measurable q) (D.score_mem q) ht).2
  rw [h0, mul_zero, zero_div, sub_zero, mul_one] at h2
  rw [← ENNReal.toReal_ofReal (show 0 ≤ D.ℓ / (1 + D.ℓ) by positivity), ← h2]
  congr 1
  refine lintegral_congr fun z => ?_
  have h3 := D.accept_mem (D.score_mem q) ht z
  have := lintegral_unif_step h3.1 h3.2 0 1
  rw [mul_zero, zero_add, mul_one] at this
  exact this

/-- With probability near one at least half of the expected number of rows is rejected. -/
lemma reject_tail (h0 : ∫ z, D.score q z ∂P₀ = 0) (hm : 0 < D.m) :
    D.stage1Law P₀ {ω | ((D.m - (D.accepted (D.score q) ω.2.1 ω.2.2).card : ℕ) : ℝ)
        ≤ D.m * (D.ℓ / (1 + D.ℓ)) / 2}
      ≤ ENNReal.ofReal (4 / (D.m * (D.ℓ / (1 + D.ℓ)) ^ 2)) := by
  have hl := D.ℓ_pos
  have hm' : (0 : ℝ) < D.m := by exact_mod_cast hm
  set p := D.ℓ / (1 + D.ℓ) with hp
  have hp0 : 0 < p := by positivity
  set g : ℝ → 𝒵 × ℝ → ℝ := fun t w =>
    if w.2 ≤ 1 / (1 + D.ℓ) * (1 + t * D.score q w.1) then (0 : ℝ) else 1 with hg
  have hgj : Measurable fun s : ℝ × (𝒵 × ℝ) => g s.1 s.2 := by
    refine Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) ?_)
      measurable_const measurable_const
    exact ((measurable_fst.mul ((D.score_measurable q).comp (measurable_fst.comp
      measurable_snd))).const_add 1).const_mul _
  set B : Set (ℝ × (Fin D.m → 𝒵 × ℝ)) := {s | ∑ j, g s.1 (s.2 j) ≤ D.m * p / 2} with hB
  have hBm : MeasurableSet B := measurableSet_le (Finset.measurable_sum _ fun j _ =>
    hgj.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
    measurable_const
  have e : {ω : D.Stage1 | ((D.m - (D.accepted (D.score q) ω.2.1 ω.2.2).card : ℕ) : ℝ)
      ≤ D.m * p / 2} = Prod.snd ⁻¹' B := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, hB]
    rw [D.rejected_eq]
  rw [e]
  have b := (measurePreserving_snd (μ := (Measure.pi fun _ : Fin D.n => P₀).prod D.seedLaw)
    (ν := D.tiltLaw.prod (Measure.pi fun _ : Fin D.m => P₀.prod unif))).measure_preimage
      hBm.nullMeasurableSet
  refine b.le.trans ?_
  rw [Measure.prod_apply hBm]
  have hsupp : ∀ᵐ t ∂D.tiltLaw, t ∈ Icc (-D.ℓ) D.ℓ := by
    rw [ae_iff]; exact D.tiltLaw_support
  calc ∫⁻ t, (Measure.pi fun _ : Fin D.m => P₀.prod unif) (Prod.mk t ⁻¹' B) ∂D.tiltLaw
      ≤ ∫⁻ _, ENNReal.ofReal (4 / (D.m * p ^ 2)) ∂D.tiltLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsupp] with t ht
        have h1 := pi_sum_tail (P₀.prod unif) (g := g t) (hgj.comp measurable_prodMk_left)
          (fun w => by simp only [hg]; split_ifs <;> simp) D.m
          (c := D.m * p / 2) (by positivity)
        have h2 : ∫ w, g t w ∂(P₀.prod unif) = p := D.mean_reject P₀ q h0 ht
        rw [h2] at h1
        refine (measure_mono fun r hr => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal
          (le_of_eq (by field_simp; norm_num))))
        have h3 : ∑ j, g t (r j) ≤ D.m * p / 2 := hr
        change D.m * p / 2 ≤ |∑ j, g t (r j) - D.m * p|
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
    _ = _ := by simp

/-- Under a law with mean score zero, `K_{H,d}` is the conditional law of `(λ, S, U)` given the pool.
So the agent rarely names `q` on pools for which `K_{H,d}` says that it rarely does. -/
lemma small_named [Countable 𝒬] (h0 : ∫ z, D.score q z ∂P₀ = 0) (p₀ : ℝ≥0∞) :
    D.stage1Law P₀ (D.named q ∩ {ω | D.proposalLaw (D.score q) (D.poolWith (D.score q) ω)
      (D.namedDraw q) < p₀}) ≤ p₀ := by
  have hE1 : MeasurableSet {H : Multiset 𝒵 | D.proposalLaw (D.score q) H (D.namedDraw q) < p₀} :=
    measurableSet_lt ((Measure.measurable_coe (D.measurableSet_namedDraw q)).comp
      (D.measurable_proposalLaw (D.score_measurable q))) measurable_const
  set E : Set (Multiset 𝒵 × D.Draw) :=
    {p | D.proposalLaw (D.score q) p.1 (D.namedDraw q) < p₀} ∩ {p | p.2 ∈ D.namedDraw q} with hE
  have hEm : MeasurableSet E := (measurable_fst hE1).inter
    (measurable_snd (D.measurableSet_namedDraw q))
  have hnamed : (D.always q).named q = univ := by
    ext ω; exact ⟨fun _ => mem_univ _, fun _ => rfl⟩
  have hc := (D.always q).hasCondDistrib_trueDraw P₀ q
  have hu := (D.always q).tiltedLaw_univ_ae P₀ q
  have hmean : ∫ z, (D.always q).score q z ∂P₀ = 0 := h0
  rw [hnamed, cond_univ] at hc hu
  rw [hmean] at hc hu
  have hmap := hc.map_eq
  have hX : Measurable (D.always q).thePool := (D.always q).measurable_thePool
  have hY : Measurable (D.always q).trueDraw := (D.always q).measurable_trueDraw
  have e1 : D.stage1Law P₀ (D.named q ∩ {ω | D.proposalLaw (D.score q)
      (D.poolWith (D.score q) ω) (D.namedDraw q) < p₀})
      = (((D.always q).stage1Law P₀).map fun ω => ((D.always q).thePool ω, (D.always q).trueDraw ω))
          E := by
    rw [Measure.map_apply (hX.prodMk hY) hEm]
    congr 1
    ext ω
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  rw [e1, hmap, Measure.compProd_apply hEm]
  have : IsProbabilityMeasure (((D.always q).stage1Law P₀).map (D.always q).thePool) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ]; simp⟩
  calc ∫⁻ H, (D.always q).tiltedKernel q 0 H (Prod.mk H ⁻¹' E)
        ∂((D.always q).stage1Law P₀).map (D.always q).thePool
      ≤ ∫⁻ _, p₀ ∂((D.always q).stage1Law P₀).map (D.always q).thePool := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu] with H hH
        have hp := (D.always q).isProbabilityMeasure_proposalLaw hH
        have hk := (D.always q).isProbabilityMeasure_keptLaw hH
        have e2 : (D.always q).tiltedLaw q 0 H = (D.always q).keptLaw q H := by
          have h1 : (fun y : (D.always q).Draw => ENNReal.ofReal ((D.always q).ratio 0 H y.1.1))
              = 1 := by
            funext y; simp [ratio]
          unfold tiltedLaw
          rw [h1, withDensity_one, normalize_eq_self]
        have e3 : (D.always q).keptLaw q H = (D.always q).proposalLaw ((D.always q).score q) H := by
          have hn : (D.always q).namedDraw q = univ := by
            ext y; exact ⟨fun _ => mem_univ _, fun _ => rfl⟩
          unfold keptLaw
          rw [hn, cond_univ]
        change (D.always q).tiltedLaw q 0 H (Prod.mk H ⁻¹' E) ≤ p₀
        rw [e2, e3]
        by_cases hs : D.proposalLaw (D.score q) H (D.namedDraw q) < p₀
        · refine le_trans (measure_mono fun y hy => ?_) hs.le
          exact hy.2
        · have : Prod.mk H ⁻¹' E = ∅ := by
            ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
            exact fun hy => hs hy.1
          rw [this, measure_empty]
          exact zero_le
    _ = p₀ := by simp

/-- A pool is good if its score sum is at most `T` in absolute value, at least `r` rows were
rejected, and under `K_{H,d}` the agent names `q` with probability at least `p₀`. -/
def Good (T r p₀ : ℝ) (H : Multiset 𝒵) : Prop :=
  (D.n ≤ Multiset.card H ∧ Multiset.card H - D.n ≤ D.m) ∧ |(H.map (D.score q)).sum| ≤ T ∧
    r ≤ ((D.m - (Multiset.card H - D.n) : ℕ) : ℝ) ∧
    ENNReal.ofReal p₀ ≤ D.proposalLaw (D.score q) H (D.namedDraw q)

lemma measurableSet_good (T r p₀ : ℝ) : MeasurableSet {H | D.Good q T r p₀ H} := by
  have hs : Measurable fun H : Multiset 𝒵 => (H.map (D.score q)).sum := by
    rw [measurable_multiset_iff]
    intro k
    have : (fun v : Fin k → 𝒵 => ((pool v).map (D.score q)).sum)
        = fun v => ∑ i, D.score q (v i) := by
      funext v; unfold pool; rw [Multiset.map_map]; rfl
    rw [this]
    exact Finset.measurable_sum _ fun i _ => (D.score_measurable q).comp (measurable_pi_apply i)
  have hc := measurable_card (𝒵 := 𝒵)
  change MeasurableSet (({H : Multiset 𝒵 | D.n ≤ Multiset.card H}
    ∩ {H | Multiset.card H - D.n ≤ D.m}) ∩ ({H | |(H.map (D.score q)).sum| ≤ T}
    ∩ ({H | r ≤ ((D.m - (Multiset.card H - D.n) : ℕ) : ℝ)}
    ∩ {H | ENNReal.ofReal p₀ ≤ D.proposalLaw (D.score q) H (D.namedDraw q)})))
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_))
  · exact hc (measurableSet_Ici (a := D.n))
  · exact hc (MeasurableSet.of_discrete (s := {j : ℕ | j - D.n ≤ D.m}))
  · exact measurableSet_le hs.abs measurable_const
  · exact hc (MeasurableSet.of_discrete (s := {j : ℕ | r ≤ ((D.m - (j - D.n) : ℕ) : ℝ)}))
  · exact measurableSet_le measurable_const
      ((Measure.measurable_coe (D.measurableSet_namedDraw q)).comp
        (D.measurable_proposalLaw (D.score_measurable q)))

/-- Under a law with mean score zero, if the agent names `q` with probability at least `ρ`, it does
so together with a good pool with probability at least `ρ` minus three small terms. -/
lemma named_good [Countable 𝒬] (h0 : ∫ z, D.score q z ∂P₀ = 0) (hm : 0 < D.m) {c p₀ ρ : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p₀) (hρ : ρ ≤ (D.stage1Law P₀).real (D.named q)) :
    ρ - (D.n / c ^ 2 + 4 / (D.m * (D.ℓ / (1 + D.ℓ)) ^ 2) + p₀)
      ≤ (D.stage1Law P₀).real (D.named q ∩ {ω | D.Good q (c + D.m)
          (D.m * (D.ℓ / (1 + D.ℓ)) / 2) p₀ (D.thePool ω)}) := by
  have hl := D.ℓ_pos
  set B₁ : Set D.Stage1 := {ω | c ≤ |∑ i, D.score q (ω.1.1 i)|}
  set B₂ : Set D.Stage1 := {ω | ((D.m - (D.accepted (D.score q) ω.2.1 ω.2.2).card : ℕ) : ℝ)
        ≤ D.m * (D.ℓ / (1 + D.ℓ)) / 2}
  set B₃ : Set D.Stage1 := D.named q ∩ {ω | D.proposalLaw (D.score q)
      (D.poolWith (D.score q) ω) (D.namedDraw q) < ENNReal.ofReal p₀}
  set G : Set D.Stage1 := D.named q ∩ {ω | D.Good q (c + D.m)
          (D.m * (D.ℓ / (1 + D.ℓ)) / 2) p₀ (D.thePool ω)}
  have hsub : D.named q ⊆ G ∪ (B₁ ∪ B₂ ∪ B₃) := by
    intro ω hω
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨hG, ⟨h1, h2⟩, h3⟩ := hn
    refine hG ⟨hω, ?_⟩
    have hH := D.thePool_eq hω
    have hcard := D.card_poolWith (D.score q) ω
    change D.Good q _ _ _ (D.thePool ω)
    rw [hH]
    have hsubt : Multiset.card (D.poolWith (D.score q) ω) - D.n
        = (D.accepted (D.score q) ω.2.1 ω.2.2).card := by rw [hcard]; omega
    refine ⟨⟨by rw [hcard]; omega, by rw [hsubt]; exact D.accepted_card_le _ _ _⟩, ?_, ?_, ?_⟩
    · have := D.sum_poolWith (D.score_mem q) ω
      have h1' : |∑ i, D.score q (ω.1.1 i)| < c := not_le.1 h1
      linarith
    · rw [hsubt]; exact (not_le.1 h2).le
    · by_contra hlt
      exact h3 ⟨hω, not_le.1 hlt⟩
  have b1 : (D.stage1Law P₀).real B₁ ≤ D.n / c ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (D.file_tail P₀ q h0 hc)
  have b2 : (D.stage1Law P₀).real B₂ ≤ 4 / (D.m * (D.ℓ / (1 + D.ℓ)) ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (D.reject_tail P₀ q h0 hm)
  have b3 : (D.stage1Law P₀).real B₃ ≤ p₀ :=
    ENNReal.toReal_le_of_le_ofReal hp (D.small_named P₀ q h0 _)
  have h1 := measureReal_mono (μ := D.stage1Law P₀) hsub
  have h2 := measureReal_union_le (μ := D.stage1Law P₀) G (B₁ ∪ B₂ ∪ B₃)
  have h3 := measureReal_union_le (μ := D.stage1Law P₀) (B₁ ∪ B₂) B₃
  have h4 := measureReal_union_le (μ := D.stage1Law P₀) B₁ B₂
  linarith

/-- Comparison of the whole experiment under two laws of the rows. -/
lemma sqDom_stage1 {P₀ P : Measure 𝒵} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] {c : ℝ≥0∞}
    (h : SqDom c P₀ P) : SqDom (c ^ (D.n + D.m)) (D.stage1Law P₀) (D.stage1Law P) := by
  have h1 := ((h.pi D.n).prod (sqDom_self D.seedLaw)).prod
    ((sqDom_self D.tiltLaw).prod ((h.prod (sqDom_self unif)).pi D.m))
  rw [mul_one, one_mul, mul_one, ← pow_add] at h1
  exact h1

end Design

end PriceOfDiscovery
