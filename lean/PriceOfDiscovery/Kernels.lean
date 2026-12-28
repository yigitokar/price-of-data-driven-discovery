import PriceOfDiscovery.Pool

/-!
# The laws of Protocol 1 depend measurably on the pool
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]

lemma normalize_univ_le {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    normalize μ univ ≤ 1 := by
  simp only [normalize, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

instance {α : Type*} [MeasurableSpace α] (μ : Measure α) : IsFiniteMeasure (normalize μ) :=
  ⟨(normalize_univ_le μ).trans_lt ENNReal.one_lt_top⟩

lemma measurable_normalize {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {κ : β → Measure α} (h : Measurable κ) : Measurable fun b => normalize (κ b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [normalize, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h).inv.mul
    ((Measure.measurable_coe hs).comp h)

namespace Design

variable (D : Design 𝒵 𝒰 𝒬)

lemma measurable_scoreOf (a : Option 𝒬) : Measurable (D.scoreOf a) := by
  cases a with
  | none => exact measurable_const
  | some q => exact D.score_measurable q

lemma scoreOf_mem (a : Option 𝒬) (z : 𝒵) : D.scoreOf a z ∈ Icc (-1 : ℝ) 1 := by
  cases a with
  | none => simp [scoreOf]
  | some q => exact D.score_mem q z

lemma measurable_weight {x : 𝒵 → ℝ} (hx : Measurable x) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable fun p : (Fin k → 𝒵) × ℝ => D.weight x p.1 p.2 σ := by
  unfold weight
  refine Finset.measurable_prod _ fun i _ => ?_
  exact measurable_const.add
    (measurable_snd.mul (hx.comp ((measurable_pi_apply _).comp measurable_fst)))

lemma measurable_file {k : ℕ} (h : D.n ≤ k) (σ : Equiv.Perm (Fin k)) :
    Measurable fun v : Fin k → 𝒵 => D.file h v σ :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma rawK_comp_perm (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) (τ : Equiv.Perm (Fin k)) :
    D.rawK x (v ∘ τ) = D.rawK x v := by
  unfold rawK
  split_ifs with h
  · refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rfl
  · rfl

lemma rawK_listing (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) :
    D.rawK x (listing (pool v)) = D.rawK x v := by
  have key : ∀ (k' : ℕ) (w : Fin k' → 𝒵), k' = k → pool w = pool v → D.rawK x w = D.rawK x v := by
    rintro k' w rfl h
    obtain ⟨σ, rfl⟩ := exists_perm_of_pool_eq h.symm
    exact D.rawK_comp_perm x v σ
  exact key _ _ (card_pool v) (pool_listing _)

lemma measurable_poolWith {x : 𝒵 → ℝ} (hx : Measurable x) :
    Measurable (D.poolWith x) := by
  have hr : ∀ j, Measurable fun ω : D.Stage1 => ω.2.2 j := fun j =>
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  refine measurable_pool_add (Ω := D.Stage1) (S := fun ω => ω.1.1)
    (measurable_fst.comp measurable_fst) (z := fun ω j => (ω.2.2 j).1)
    (Measurable.of_eval fun j => measurable_fst.comp (hr j))
    (a := fun j => {ω | (ω.2.2 j).2 ≤ 1 / (1 + D.ℓ) * (1 + ω.2.1 * x (ω.2.2 j).1)}) ?_
    (fun ω => D.accepted x ω.2.1 ω.2.2) ?_
  · intro j
    exact measurableSet_le (measurable_snd.comp (hr j)) (measurable_const.mul
      (measurable_const.add ((measurable_fst.comp measurable_snd).mul
        (hx.comp (measurable_fst.comp (hr j))))))
  · intro ω j
    simp [accepted]

lemma measurable_trueDraw : Measurable D.trueDraw :=
  ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)

lemma measurableSet_named (q : 𝒬) : MeasurableSet (D.named q) :=
  measurable_fst (D.agent_measurable q)

lemma measurableSet_namedDraw (q : 𝒬) : MeasurableSet (D.namedDraw q) :=
  (show Measurable fun y : D.Draw => (y.1.2, y.2) from
    (measurable_snd.comp measurable_fst).prodMk measurable_snd) (D.agent_measurable q)

lemma measurable_ratio (μ : ℝ) :
    Measurable fun p : Multiset 𝒵 × ℝ => D.ratio μ p.1 p.2 := by
  unfold ratio
  refine Measurable.pow ?_ ?_
  · exact measurable_const.sub ((measurable_snd.mul_const μ).div_const D.ℓ)
  · exact measurable_const.sub ((measurable_card.comp measurable_fst).sub measurable_const)

lemma measurable_rawK {x : 𝒵 → ℝ} (hx : Measurable x) :
    Measurable fun H : Multiset 𝒵 => D.rawK x (listing H) := by
  refine measurable_multiset_iff.2 fun k => ?_
  simp only [rawK_listing]
  unfold rawK
  split_ifs with h
  · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [sum_apply]
    refine Finset.measurable_sum _ fun σ _ => ?_
    have hw : Measurable fun p : (Fin k → 𝒵) × ℝ => ENNReal.ofReal (D.weight x p.1 p.2 σ) :=
      (D.measurable_weight hx σ).ennreal_ofReal
    have hf : Measurable fun p : (Fin k → 𝒵) × ℝ => (p.2, D.file h p.1 σ) :=
      measurable_snd.prodMk ((D.measurable_file h σ).comp measurable_fst)
    have e : ∀ v : Fin k → 𝒵,
        ((D.tiltLaw.withDensity fun t => ENNReal.ofReal (D.weight x v t σ)).map
          fun t => (t, D.file h v σ)) s
        = ∫⁻ t, ((fun p : (Fin k → 𝒵) × ℝ => (p.2, D.file h p.1 σ)) ⁻¹' s).indicator
            (fun p => ENNReal.ofReal (D.weight x p.1 p.2 σ)) (v, t) ∂D.tiltLaw := by
      intro v
      have hfv : Measurable fun t : ℝ => (t, D.file h v σ) := measurable_id.prodMk measurable_const
      rw [Measure.map_apply hfv hs, withDensity_apply _ (hfv hs), ← lintegral_indicator (hfv hs)]
      rfl
    simp only [e]
    exact (hw.indicator (hf hs)).lintegral_prod_right'
  · exact measurable_const

lemma measurable_proposalLaw {x : 𝒵 → ℝ} (hx : Measurable x) :
    Measurable (D.proposalLaw x) := by
  let κ : Kernel (Multiset 𝒵) (ℝ × (Fin D.n → 𝒵)) :=
    ⟨fun H => normalize (D.rawK x (listing H)), measurable_normalize (D.measurable_rawK hx)⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun H => normalize_univ_le _⟩⟩
  have h := (κ ×ₖ Kernel.const (Multiset 𝒵) D.seedLaw).measurable
  have e : D.proposalLaw x = fun H => (κ ×ₖ Kernel.const (Multiset 𝒵) D.seedLaw) H := by
    funext H
    rw [Kernel.prod_apply, Kernel.const_apply]
    rfl
  rw [e]; exact h

lemma measurable_keptLaw (q : 𝒬) : Measurable (D.keptLaw q) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h := D.measurable_proposalLaw (D.score_measurable q)
  have hA := D.measurableSet_namedDraw q
  unfold keptLaw
  simp only [cond_apply hA]
  exact ((Measure.measurable_coe hA).comp h).inv.mul
    ((Measure.measurable_coe (hA.inter hs)).comp h)

instance (x : 𝒵 → ℝ) (H : Multiset 𝒵) : IsFiniteMeasure (D.proposalLaw x H) := by
  unfold proposalLaw; infer_instance

lemma proposalLaw_univ_le (x : 𝒵 → ℝ) (H : Multiset 𝒵) : D.proposalLaw x H univ ≤ 1 := by
  unfold proposalLaw
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := D.seedLaw), mul_one]
  exact normalize_univ_le _

/-- `K_{H,d}` with a fresh seed, as a kernel. -/
noncomputable def proposalKernel {x : 𝒵 → ℝ} (hx : Measurable x) : Kernel (Multiset 𝒵) D.Draw :=
  ⟨D.proposalLaw x, D.measurable_proposalLaw hx⟩

instance {x : 𝒵 → ℝ} (hx : Measurable x) : IsFiniteKernel (D.proposalKernel hx) :=
  ⟨⟨1, ENNReal.one_lt_top, fun H => D.proposalLaw_univ_le x H⟩⟩

/-- `K^A_{H,d}` as a kernel. -/
noncomputable def keptKernel (q : 𝒬) : Kernel (Multiset 𝒵) D.Draw :=
  ⟨D.keptLaw q, D.measurable_keptLaw q⟩

instance (q : 𝒬) : IsFiniteKernel (D.keptKernel q) :=
  ⟨⟨1, ENNReal.one_lt_top, fun H => by
    change (D.proposalLaw (D.score q) H)[|D.namedDraw q] univ ≤ 1
    exact prob_le_one⟩⟩

lemma measurable_tiltedLaw (q : 𝒬) (μ : ℝ) : Measurable (D.tiltedLaw q μ) := by
  refine measurable_normalize ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hr : Measurable fun p : Multiset 𝒵 × D.Draw =>
      (Prod.snd ⁻¹' s).indicator (fun p => ENNReal.ofReal (D.ratio μ p.1 p.2.1.1)) p :=
    ((D.measurable_ratio μ).comp (measurable_fst.prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))).ennreal_ofReal.indicator
        (measurable_snd hs)
  have h := hr.lintegral_kernel_prod_right' (κ := D.keptKernel q)
  have e : ∀ H : Multiset 𝒵,
      ((D.keptLaw q H).withDensity fun y => ENNReal.ofReal (D.ratio μ H y.1.1)) s
      = ∫⁻ y, (Prod.snd ⁻¹' s).indicator
          (fun p : Multiset 𝒵 × D.Draw => ENNReal.ofReal (D.ratio μ p.1 p.2.1.1)) (H, y)
          ∂D.keptKernel q H := by
    intro H
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    rfl
  simp only [e]
  exact h

/-- The product of `B` copies of a finite kernel, measurably in the parameter. -/
lemma measurable_pi_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y)
    [IsFiniteKernel κ] (B : ℕ) : Measurable fun x => Measure.pi fun _ : Fin B => κ x := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => κ.measurable_coe (hs i (mem_univ i))
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ => κ.measurable_coe MeasurableSet.univ

end Design

end PriceOfDiscovery
