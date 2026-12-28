import PriceOfDiscovery.Pool

/-!
# Integrating out the acceptance step

`lintegral_accept`: a function of the unordered accepted rows is integrated by summing over the
number `d` of accepted rows; each rejected row contributes the same factor `b`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The unordered accepted rows. -/
noncomputable def acc {m : ℕ} (p : 𝒵 → ℝ) (r : Fin m → 𝒵 × ℝ) : Multiset 𝒵 :=
  (Finset.univ.filter fun j => (r j).2 ≤ p (r j).1).val.map fun j => (r j).1

lemma acc_cons {m : ℕ} (p : 𝒵 → ℝ) (r₀ : 𝒵 × ℝ) (r : Fin m → 𝒵 × ℝ) :
    acc p (Fin.cons r₀ r : Fin (m + 1) → 𝒵 × ℝ)
      = if r₀.2 ≤ p r₀.1 then r₀.1 ::ₘ acc p r else acc p r := by
  classical
  unfold acc
  rw [Fin.univ_succ, Finset.filter_cons]
  split_ifs with h h' h'
  all_goals simp_all [Finset.filter_map, Function.comp_def]

/-- Lebesgue integral over the uniform of an acceptance step. -/
lemma lintegral_unif_step {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u v : ℝ≥0∞) :
    ∫⁻ a, (if a ≤ p then u else v) ∂unif = ENNReal.ofReal p * u + ENNReal.ofReal (1 - p) * v := by
  have hm : MeasurableSet {a : ℝ | a ≤ p} := measurableSet_Iic
  have e : (fun a : ℝ => if a ≤ p then u else v)
      = fun a => (Iic p).indicator (fun _ => u) a + (Ioi p).indicator (fun _ => v) a := by
    funext a
    by_cases h : a ≤ p
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  rw [e, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
    lintegral_indicator_const measurableSet_Iic, lintegral_indicator_const measurableSet_Ioi]
  have e1 : unif (Iic p) = ENNReal.ofReal p := by
    rw [unif, Measure.restrict_apply measurableSet_Iic]
    have : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p := by
      ext a; constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', h, le_trans h' h1⟩
    rw [this, Real.volume_Icc, sub_zero]
  have e2 : unif (Ioi p) = ENNReal.ofReal (1 - p) := by
    rw [unif, Measure.restrict_apply measurableSet_Ioi]
    have : Ioi p ∩ Icc (0 : ℝ) 1 = Ioc p 1 := by
      ext a; constructor
      · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, le_trans h0 (le_of_lt h), h'⟩
    rw [this, Real.volume_Ioc]
  rw [e1, e2, mul_comm u, mul_comm v]

lemma pool_cons {d : ℕ} (z : 𝒵) (v : Fin d → 𝒵) :
    pool (Fin.cons z v : Fin (d + 1) → 𝒵) = z ::ₘ pool v := by
  unfold pool
  rw [Fin.univ_succ]
  simp [Function.comp_def]

/-- Sum over sets of `d` accepted rows: `I d = ∫ ∏ p(zᵢ) G(pool z) dP^d`. -/
noncomputable def accInt (P : Measure 𝒵) (p : 𝒵 → ℝ) (G : Multiset 𝒵 → ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : Fin d → 𝒵, (∏ i, ENNReal.ofReal (p (z i))) * G (pool z) ∂(Measure.pi fun _ => P)

lemma measurable_accIntegrand {p : 𝒵 → ℝ} (hp : Measurable p) {G : Multiset 𝒵 → ℝ≥0∞}
    (hG : Measurable G) (d : ℕ) :
    Measurable fun z : Fin d → 𝒵 => (∏ i, ENNReal.ofReal (p (z i))) * G (pool z) :=
  (Finset.measurable_prod _ fun i _ =>
    (hp.comp (measurable_pi_apply i)).ennreal_ofReal).mul (hG.comp measurable_pool)

lemma measurable_cons {d : ℕ} :
    Measurable fun q : 𝒵 × (Fin d → 𝒵) => (Fin.cons q.1 q.2 : Fin (d + 1) → 𝒵) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

lemma piFinSuccAbove_symm_zero {X : Type*} [MeasurableSpace X] {d : ℕ} (a : X) (z : Fin d → X) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => X) 0).symm (a, z) = Fin.cons a z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

/-- Integration over `d + 1` independent coordinates, the first one last. -/
lemma lintegral_pi_succ {X : Type*} [MeasurableSpace X] (ρ : Measure X) [SigmaFinite ρ] (d : ℕ)
    {f : (Fin (d + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi fun _ => ρ)
      = ∫⁻ a, ∫⁻ z, f (Fin.cons a z) ∂(Measure.pi fun _ : Fin d => ρ) ∂ρ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ρ) 0).symm
  rw [← h.lintegral_comp hf]
  refine (lintegral_prod _ (hf.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a => lintegral_congr fun z => congrArg f ?_
  exact piFinSuccAbove_symm_zero a z

lemma accInt_succ (P : Measure 𝒵) [IsProbabilityMeasure P] {p : 𝒵 → ℝ} (hp : Measurable p)
    {G : Multiset 𝒵 → ℝ≥0∞} (hG : Measurable G) (d : ℕ) :
    ∫⁻ a, ENNReal.ofReal (p a) * accInt P p (fun H => G (a ::ₘ H)) d ∂P = accInt P p G (d + 1) := by
  unfold accInt
  rw [lintegral_pi_succ P d (measurable_accIntegrand hp hG (d + 1))]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ, pool_cons]
    simp [mul_assoc]
  · refine (Finset.measurable_prod _ fun i _ =>
      (hp.comp (measurable_pi_apply i)).ennreal_ofReal).mul ?_
    have : (fun z : Fin d → 𝒵 => G (a ::ₘ pool z))
        = fun z => G (pool (Fin.cons a z : Fin (d + 1) → 𝒵)) := by
      funext z; rw [pool_cons]
    rw [this]
    exact hG.comp (measurable_pool.comp (measurable_cons.comp (measurable_const.prodMk measurable_id)))

lemma measurable_cons_multiset (a : 𝒵) : Measurable fun H : Multiset 𝒵 => a ::ₘ H := by
  refine measurable_multiset_iff.2 fun k => ?_
  have : (fun v : Fin k → 𝒵 => a ::ₘ pool v) = fun v => pool (Fin.cons a v : Fin (k + 1) → 𝒵) := by
    funext v; rw [pool_cons]
  rw [this]
  exact measurable_pool.comp (measurable_cons.comp (measurable_const.prodMk measurable_id))

lemma measurable_acc {p : 𝒵 → ℝ} (hp : Measurable p) (m : ℕ) :
    Measurable fun r : Fin m → 𝒵 × ℝ => acc p r := by
  have h := measurable_pool_add (Ω := Fin m → 𝒵 × ℝ) (n := 0) (S := fun _ => Fin.elim0)
    measurable_const (z := fun r j => (r j).1)
    (Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j))
    (a := fun j => {r | (r j).2 ≤ p (r j).1})
    (fun j => measurableSet_le (measurable_snd.comp (measurable_pi_apply j))
      (hp.comp (measurable_fst.comp (measurable_pi_apply j))))
    (fun r => Finset.univ.filter fun j => (r j).2 ≤ p (r j).1) (by simp)
  simpa [pool, acc] using h

/-- **Integrating out acceptance.** -/
lemma lintegral_accept (P : Measure 𝒵) [IsProbabilityMeasure P] {p : 𝒵 → ℝ} (hp : Measurable p)
    (h0 : ∀ z, 0 ≤ p z) (h1 : ∀ z, p z ≤ 1) (m : ℕ) {G : Multiset 𝒵 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r, G (acc p r) ∂(Measure.pi fun _ : Fin m => P.prod unif)
      = ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞)
          * (∫⁻ z, ENNReal.ofReal (1 - p z) ∂P) ^ (m - d) * accInt P p G d := by
  set b := ∫⁻ z, ENNReal.ofReal (1 - p z) ∂P with hb
  induction m generalizing G with
  | zero => simp [accInt, acc, pool]
  | succ m ih =>
    rw [lintegral_pi_succ (P.prod unif) m (f := fun r => G (acc p r))
      (hG.comp (measurable_acc hp (m + 1)))]
    have s1 : ∀ a : 𝒵 × ℝ, ∫⁻ r, G (acc p (Fin.cons a r : Fin (m + 1) → 𝒵 × ℝ))
        ∂(Measure.pi fun _ : Fin m => P.prod unif)
        = if a.2 ≤ p a.1 then
            ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞) * b ^ (m - d)
              * accInt P p (fun H => G (a.1 ::ₘ H)) d
          else ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞) * b ^ (m - d) * accInt P p G d := by
      intro a
      split_ifs with h
      · rw [← ih (G := fun H => G (a.1 ::ₘ H)) (hG.comp (measurable_cons_multiset a.1))]
        refine lintegral_congr fun r => ?_
        rw [acc_cons, if_pos h]
      · rw [← ih hG]
        refine lintegral_congr fun r => ?_
        rw [acc_cons, if_neg h]
    rw [lintegral_congr s1]
    have hI : ∀ d, Measurable fun a : 𝒵 => accInt P p (fun H => G (a ::ₘ H)) d := by
      intro d
      unfold accInt
      have : Measurable fun q : 𝒵 × (Fin d → 𝒵) =>
          (∏ i, ENNReal.ofReal (p (q.2 i))) * G (q.1 ::ₘ pool q.2) := by
        refine (Finset.measurable_prod _ fun i _ =>
          (hp.comp ((measurable_pi_apply i).comp measurable_snd)).ennreal_ofReal).mul ?_
        simp only [← pool_cons]
        exact hG.comp (measurable_pool.comp measurable_cons)
      exact this.lintegral_prod_right'
    set U : 𝒵 → ℝ≥0∞ := fun a => ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞) * b ^ (m - d)
              * accInt P p (fun H => G (a ::ₘ H)) d with hU
    set W : ℝ≥0∞ := ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞) * b ^ (m - d) * accInt P p G d
      with hW
    have hUm : Measurable U := Finset.measurable_sum _ fun d _ => (hI d).const_mul _
    have hacc : MeasurableSet {a : 𝒵 × ℝ | a.2 ≤ p a.1} :=
      measurableSet_le measurable_snd (hp.comp measurable_fst)
    have hite : Measurable fun a : 𝒵 × ℝ => if a.2 ≤ p a.1 then U a.1 else W :=
      Measurable.ite hacc (hUm.comp measurable_fst) measurable_const
    rw [lintegral_prod _ hite.aemeasurable]
    have s2 : ∀ z, ∫⁻ a, (if a ≤ p z then U z else W) ∂unif
        = ENNReal.ofReal (p z) * U z + ENNReal.ofReal (1 - p z) * W := fun z =>
      lintegral_unif_step (h0 z) (h1 z) _ _
    rw [lintegral_congr s2, lintegral_add_left (f := fun z => ENNReal.ofReal (p z) * U z)
      (hp.ennreal_ofReal.mul hUm),
      lintegral_mul_const (f := fun z => ENNReal.ofReal (1 - p z)) _
        (measurable_const.sub hp).ennreal_ofReal, ← hb]
    have s3 : ∫⁻ z, ENNReal.ofReal (p z) * U z ∂P
        = ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ≥0∞) * b ^ (m - d) * accInt P p G (d + 1) := by
      simp only [hU, Finset.mul_sum]
      rw [lintegral_finsetSum (f := fun d z => ENNReal.ofReal (p z) * ((m.choose d : ℝ≥0∞)
        * b ^ (m - d) * accInt P p (fun H => G (z ::ₘ H)) d)) _
        fun d _ => hp.ennreal_ofReal.mul ((hI d).const_mul _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← accInt_succ P hp hG d, ← lintegral_const_mul (f := fun a => ENNReal.ofReal (p a)
        * accInt P p (fun H => G (a ::ₘ H)) d) _ (hp.ennreal_ofReal.mul (hI d))]
      refine lintegral_congr fun z => ?_
      ring
    rw [s3, hW, Finset.mul_sum, Finset.sum_range_succ' _ (m + 1)]
    -- Pascal's rule
    have s4 : ∀ d ∈ Finset.range (m + 1),
        ((m + 1).choose (d + 1) : ℝ≥0∞) * b ^ (m + 1 - (d + 1)) * accInt P p G (d + 1)
        = (m.choose d : ℝ≥0∞) * b ^ (m - d) * accInt P p G (d + 1)
          + (m.choose (d + 1) : ℝ≥0∞) * b ^ (m - d) * accInt P p G (d + 1) := by
      intro d _
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl s4, Finset.sum_add_distrib, add_assoc]
    congr 1
    rw [Finset.sum_range_succ (fun d => (m.choose (d + 1) : ℝ≥0∞) * b ^ (m - d)
      * accInt P p G (d + 1)) m, Finset.sum_range_succ' _ m]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      have : m - d = (m - (d + 1)) + 1 := by have := Finset.mem_range.1 hd; omega
      rw [this, pow_succ]
      ring
    · rw [pow_succ]; ring

end PriceOfDiscovery
