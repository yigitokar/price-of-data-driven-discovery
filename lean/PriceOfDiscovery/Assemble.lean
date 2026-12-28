import PriceOfDiscovery.PerPool

/-!
# From pools to conditional probabilities given the pool
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] [Countable 𝒬]
  (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬)

instance : IsProbabilityMeasure (D.stage1Law P) := by unfold stage1Law; infer_instance

/-- For almost every outcome in `A` the tilted law of its pool is a probability law. -/
lemma tiltedLaw_univ_ae' : ∀ᵐ ω ∂(D.stage1Law P)[|D.named q],
    D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω) univ = 1 :=
  ae_of_ae_map D.measurable_thePool.aemeasurable (D.tiltedLaw_univ_ae P q)

instance (a : Option 𝒬) (B : ℕ) : IsFiniteKernel (D.proposalsKernel a B) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun H => ?_⟩⟩
  rw [D.proposalsKernel_apply, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := unif),
    mul_one, Measure.pi_univ]
  exact Finset.prod_le_one fun i _ => D.proposalLaw_univ_le _ H

lemma proposalsKernel_univ (B : ℕ) {μ : ℝ} {H : Multiset 𝒵} (h : D.tiltedLaw q μ H univ = 1) :
    D.proposalsKernel (some q) B H univ = 1 := by
  have : IsProbabilityMeasure (D.proposalLaw (D.scoreOf (some q)) H) :=
    D.isProbabilityMeasure_proposalLaw h
  rw [D.proposalsKernel_apply]
  exact measure_univ

lemma stage2Kernel_apply (B : ℕ) (ω : D.Stage1) :
    D.stage2Kernel B ω = D.proposalsKernel (D.answer ω) B (D.thePool ω) := by
  rw [D.proposalsKernel_apply]; rfl

instance (B : ℕ) : IsFiniteKernel (D.stage2Kernel B) :=
  ⟨⟨1, ENNReal.one_lt_top, fun ω => by
    rw [D.stage2Kernel_apply, D.proposalsKernel_apply, ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := unif), mul_one, Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => D.proposalLaw_univ_le _ _⟩⟩

/-- The whole experiment given `A`: first steps 1 to 3 given `A`, then the reruns, whose law
depends on the pool only. -/
lemma fullLaw_cond (B : ℕ) :
    (D.fullLaw P B)[|D.namedFull q B]
      = (D.stage1Law P)[|D.named q]
          ⊗ₘ (D.proposalsKernel (some q) B).comap D.thePool D.measurable_thePool := by
  have hA := D.measurableSet_named q
  have hA' : MeasurableSet (D.namedFull q B) := measurable_fst hA
  have key : ∀ s, MeasurableSet s → D.fullLaw P B (D.namedFull q B ∩ s)
      = ∫⁻ ω in D.named q, D.proposalsKernel (some q) B (D.thePool ω) (Prod.mk ω ⁻¹' s)
          ∂D.stage1Law P := by
    intro s hs
    unfold fullLaw
    rw [Measure.compProd_apply (hA'.inter hs), ← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ D.named q
    · have e : Prod.mk ω ⁻¹' (D.namedFull q B ∩ s) = Prod.mk ω ⁻¹' s := by
        ext z; simp only [mem_preimage, mem_inter_iff, namedFull]; exact and_iff_right h
      rw [indicator_of_mem h, e, D.stage2Kernel_apply, show D.answer ω = some q from h]
    · have e : Prod.mk ω ⁻¹' (D.namedFull q B ∩ s) = ∅ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, namedFull, mem_empty_iff_false, iff_false]
        exact fun h' => h h'.1
      rw [indicator_of_notMem h, e, measure_empty]
  have hmass : D.fullLaw P B (D.namedFull q B) = D.stage1Law P (D.named q) := by
    have h1 := key univ MeasurableSet.univ
    rw [inter_univ] at h1
    rw [h1]
    by_cases h0 : D.stage1Law P (D.named q) = 0
    · rw [Measure.restrict_eq_zero.2 h0, h0, lintegral_zero_measure]
    have h2 : ∀ᵐ ω ∂(D.stage1Law P).restrict (D.named q),
        D.proposalsKernel (some q) B (D.thePool ω) (Prod.mk ω ⁻¹' univ) = 1 := by
      have hac : (D.stage1Law P).restrict (D.named q) ≪ (D.stage1Law P)[|D.named q] :=
        Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      have h3 := hac.ae_le (D.tiltedLaw_univ_ae' P q)
      filter_upwards [h3] with ω hω
      rw [preimage_univ]
      exact D.proposalsKernel_univ q B hω
    rw [lintegral_congr_ae h2]
    simp
  ext s hs
  rw [cond_apply hA', hmass, key s hs, Measure.compProd_apply hs]
  unfold ProbabilityTheory.cond
  rw [lintegral_smul_measure, smul_eq_mul]
  rfl

omit [Countable 𝒬] in
lemma kept_eq_hits (B : ℕ) (y : Fin B → D.Draw) : D.kept (some q) y = hits (D.namedDraw q) y := by
  ext j
  simp only [kept, hits, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- The event that the p-value is at most `α`, in terms of the pool, `(λ,S,U)`, the reruns
and `V`. -/
def rejectSet (B : ℕ) (α : ℝ) : Set (Multiset 𝒵 × D.Draw × D.Stage2 B) :=
  {p | pValue p.2.1.1.1 (D.kept (some q) p.2.2.1) (fun j => (p.2.2.1 j).1.1) p.2.2.2 ≤ α}

omit [Countable 𝒬] in
lemma measurableSet_rejectSet (B : ℕ) (α : ℝ) : MeasurableSet (D.rejectSet q B α) := by
  have h := measurable_pValue (D.measurableSet_namedDraw q) (f := fun y : D.Draw => y.1.1)
    (measurable_fst.comp measurable_fst) B
  have hf : Measurable fun p : Multiset 𝒵 × D.Draw × D.Stage2 B =>
      (p.2.1.1.1, (p.2.2.1, p.2.2.2)) := by fun_prop
  have e : D.rejectSet q B α = {p | pValue p.2.1.1.1 (hits (D.namedDraw q) p.2.2.1)
      (fun j => (p.2.2.1 j).1.1) p.2.2.2 ≤ α} := by
    ext p; simp only [rejectSet, kept_eq_hits]
  rw [e]
  exact (h.comp hf) (measurableSet_Iic (a := α))

/-- The conditional probability given the pool that the p-value is at most `α`. -/
lemma condProb_reject (B : ℕ) (α : ℝ) :
    ((D.fullLaw P B)[|D.namedFull q B])⟦{ω | D.thePValue ω ≤ α} | D.poolInfo B⟧
      =ᵐ[(D.fullLaw P B)[|D.namedFull q B]] fun ω =>
        (∫⁻ y, D.rejectProb q B α (D.thePool ω.1) y.1.1
          ∂D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω.1)).toReal := by
  have hS := D.measurableSet_rejectSet q B α
  have hη : ∀ᵐ ω ∂(D.stage1Law P)[|D.named q],
      D.proposalsKernel (some q) B (D.thePool ω) univ = 1 := by
    filter_upwards [D.tiltedLaw_univ_ae' P q] with ω hω
    exact D.proposalsKernel_univ q B hω
  have hext := hasCondDistrib_extend D.measurable_thePool D.measurable_trueDraw
    (D.hasCondDistrib_trueDraw P q) (D.proposalsKernel (some q) B) hη
  rw [← D.fullLaw_cond P q B] at hext
  have hc := condExp_of_hasCondDistrib (D.measurable_thePool.comp measurable_fst)
    ((D.measurable_trueDraw.comp measurable_fst).prodMk measurable_snd) hext
    (f := (D.rejectSet q B α).indicator 1) (measurable_one.indicator hS) (C := 1) (fun p => by
      by_cases h : p ∈ D.rejectSet q B α <;> simp [h])
  have hA' : ∀ᵐ ω ∂(D.fullLaw P B)[|D.namedFull q B], ω ∈ D.namedFull q B :=
    ae_cond_mem (measurable_fst (D.measurableSet_named q))
  have e1 : {ω : D.Stage1 × D.Stage2 B | D.thePValue ω ≤ α}.indicator (fun _ => (1 : ℝ))
      =ᵐ[(D.fullLaw P B)[|D.namedFull q B]] fun ω =>
        (D.rejectSet q B α).indicator 1 (D.thePool ω.1, (D.trueDraw ω.1, ω.2)) := by
    filter_upwards [hA'] with ω hω
    have : D.answer ω.1 = some q := hω
    unfold indicator rejectSet
    simp only [mem_ofPred_eq, thePValue, this, trueDraw, Pi.one_apply]
    exact if_congr Iff.rfl rfl rfl
  refine (condExp_congr_ae e1).trans (hc.trans (ae_of_all _ fun ω => ?_))
  have hsec : MeasurableSet (Prod.mk (D.thePool ω.1) ⁻¹' D.rejectSet q B α) :=
    measurable_prodMk_left hS
  have e2 : (fun y => (D.rejectSet q B α).indicator (1 : Multiset 𝒵 × D.Draw × D.Stage2 B → ℝ) (D.thePool ω.1, y))
      = (Prod.mk (D.thePool ω.1) ⁻¹' D.rejectSet q B α).indicator 1 := rfl
  change ∫ y, (D.rejectSet q B α).indicator (1 : Multiset 𝒵 × D.Draw × D.Stage2 B → ℝ) (D.thePool ω.1, y) ∂_ = _
  rw [e2, integral_indicator_one hsec, measureReal_def, Kernel.prod_apply,
    Measure.prod_apply hsec]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [D.proposalsKernel_apply]
  unfold rejectProb rankProb
  congr 1
  ext z
  simp only [rejectSet, mem_preimage, mem_ofPred_eq, kept_eq_hits]

/-- Conditional expectations given the pool of functions of the pool, `(λ,S,U)` and an independent
uniform variable. -/
lemma condExp_test {f : Multiset 𝒵 × D.Draw × ℝ → ℝ} (hf : Measurable f)
    (h01 : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
    (D.testLaw P q)[fun ω => f (D.thePool ω.1, D.trueDraw ω.1, ω.2) | D.poolInfoW]
      =ᵐ[D.testLaw P q] fun ω => ∫ y, ∫ w, f (D.thePool ω.1, y, w) ∂unif
          ∂D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω.1) := by
  have hext := hasCondDistrib_extend D.measurable_thePool D.measurable_trueDraw
    (D.hasCondDistrib_trueDraw P q) (Kernel.const (Multiset 𝒵) unif)
    (ae_of_all _ fun ω => by rw [Kernel.const_apply]; exact measure_univ)
  have e : ((D.stage1Law P)[|D.named q]) ⊗ₘ
      (Kernel.const (Multiset 𝒵) unif).comap D.thePool D.measurable_thePool = D.testLaw P q := by
    unfold testLaw
    rw [show (Kernel.const (Multiset 𝒵) unif).comap D.thePool D.measurable_thePool
      = Kernel.const D.Stage1 unif from rfl, Measure.compProd_const]
  rw [e] at hext
  have : IsFiniteMeasure (D.testLaw P q) := by unfold testLaw; infer_instance
  have hbd : ∀ p, ‖f p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 p).1]; exact (h01 p).2
  have hc := condExp_of_hasCondDistrib (D.measurable_thePool.comp measurable_fst)
    ((D.measurable_trueDraw.comp measurable_fst).prodMk measurable_snd) hext hf hbd
  refine hc.trans (ae_of_all _ fun ω => ?_)
  change ∫ y, f (D.thePool ω.1, y) ∂(D.tiltedKernel q (∫ z, D.score q z ∂P)
    ×ₖ Kernel.const (Multiset 𝒵) unif) (D.thePool ω.1) = _
  rw [Kernel.prod_apply, Kernel.const_apply]
  exact integral_prod (fun y : D.Draw × ℝ => f (D.thePool ω.1, y))
    (Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun _ => hbd _))

omit [Countable 𝒬] in
/-- The ideal test is a measurable function of the pool and the tilt. -/
lemma measurable_idealTest {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Measurable fun p : Multiset 𝒵 × D.Draw => D.idealTest q α p.1 p.2 := by
  have hm : Measurable fun y : D.Draw => y.1.1 := measurable_fst.comp measurable_fst
  have hκ : Measurable fun H => (D.keptLaw q H).map fun y => y.1.1 :=
    (Measure.measurable_map _ hm).comp (D.measurable_keptLaw q)
  have hcase : ∀ H, (D.keptLaw q H).map (fun y => y.1.1) = 0 ∨
      IsProbabilityMeasure ((D.keptLaw q H).map fun y => y.1.1) := by
    intro H
    by_cases h : D.proposalLaw (D.score q) H (D.namedDraw q) = 0
    · left
      have : D.keptLaw q H = 0 := by
        unfold keptLaw ProbabilityTheory.cond
        rw [Measure.restrict_eq_zero.2 h, smul_zero]
      rw [this, Measure.map_zero]
    · right
      have : IsProbabilityMeasure (D.keptLaw q H) := cond_isProbabilityMeasure h
      exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have hq := measurable_quantile hκ hcase h0 h1
  have hs : MeasurableSet {p : Multiset 𝒵 × D.Draw |
      p.2.1.1 < quantile ((D.keptLaw q p.1).map fun y => y.1.1) α} :=
    measurableSet_lt (hm.comp measurable_snd) (hq.comp measurable_fst)
  exact Measurable.ite hs measurable_const measurable_const

/-- The p-value of Protocol 1 is a random variable. -/
lemma measurable_thePValue (B : ℕ) : Measurable (D.thePValue (B := B)) := by
  have hans : ∀ a : Option 𝒬, MeasurableSet {f : (Fin D.n → 𝒵) × 𝒰 | D.agent f = a} := by
    intro a
    cases a with
    | some q => exact D.agent_measurable q
    | none =>
      have : {f : (Fin D.n → 𝒵) × 𝒰 | D.agent f = none}
          = (⋃ q, {f | D.agent f = some q})ᶜ := by
        ext f
        cases h : D.agent f <;> simp [h]
      rw [this]
      exact (MeasurableSet.iUnion D.agent_measurable).compl
  have hdraw : ∀ a : Option 𝒬, MeasurableSet {y : D.Draw | D.agent (y.1.2, y.2) = a} := fun a =>
    (show Measurable fun y : D.Draw => (y.1.2, y.2) by fun_prop) (hans a)
  have hkept : ∀ (a : Option 𝒬) (y : Fin B → D.Draw),
      D.kept a y = hits {y : D.Draw | D.agent (y.1.2, y.2) = a} y := by
    intro a y
    ext j
    simp only [kept, hits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hp : ∀ a : Option 𝒬, Measurable fun ω : D.Stage1 × D.Stage2 B =>
      pValue ω.1.2.1 (D.kept a ω.2.1) (fun j => (ω.2.1 j).1.1) ω.2.2 := by
    intro a
    have ht : Measurable fun ω : D.Stage1 × D.Stage2 B => ω.1.2.1 := by fun_prop
    have hz : Measurable fun ω : D.Stage1 × D.Stage2 B => ω.2.1 := by fun_prop
    have hV : Measurable fun ω : D.Stage1 × D.Stage2 B => ω.2.2 := by fun_prop
    have h := measurable_pValue_comp (hdraw a) (f := fun y : D.Draw => y.1.1)
      (measurable_fst.comp measurable_fst) ht hz hV
    have e : (fun ω : D.Stage1 × D.Stage2 B =>
        pValue ω.1.2.1 (D.kept a ω.2.1) (fun j => (ω.2.1 j).1.1) ω.2.2)
        = fun ω => pValue ω.1.2.1 (hits {y : D.Draw | D.agent (y.1.2, y.2) = a} ω.2.1)
          (fun j => (ω.2.1 j).1.1) ω.2.2 := by
      funext ω; rw [hkept]
    rw [e]
    exact h
  intro s hs
  have : D.thePValue (B := B) ⁻¹' s = ⋃ a : Option 𝒬, {ω | D.agent ω.1.1 = a} ∩
      (fun ω : D.Stage1 × D.Stage2 B =>
        pValue ω.1.2.1 (D.kept a ω.2.1) (fun j => (ω.2.1 j).1.1) ω.2.2) ⁻¹' s := by
    ext ω; simp [thePValue, answer]
  rw [this]
  exact MeasurableSet.iUnion fun a =>
    ((show Measurable fun ω : D.Stage1 × D.Stage2 B => ω.1.1 by fun_prop) (hans a)).inter
      (hp a hs)

lemma measurableSet_tilted_one (μ : ℝ) :
    MeasurableSet {ω : D.Stage1 | D.tiltedLaw q μ (D.thePool ω) univ = 1} :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    ((D.measurable_tiltedLaw q μ).comp D.measurable_thePool)) (measurableSet_singleton 1)

lemma tilted_ae_full (B : ℕ) : ∀ᵐ ω ∂(D.fullLaw P B)[|D.namedFull q B],
    D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω.1) univ = 1 := by
  rw [D.fullLaw_cond P q B]
  refine Measure.ae_compProd_of_ae_ae (measurable_fst (D.measurableSet_tilted_one q _)) ?_
  filter_upwards [D.tiltedLaw_univ_ae' P q] with ω hω
  exact ae_of_all _ fun _ => hω

lemma tilted_ae_test : ∀ᵐ ω ∂D.testLaw P q,
    D.tiltedLaw q (∫ z, D.score q z ∂P) (D.thePool ω.1) univ = 1 := by
  unfold testLaw
  exact Measure.quasiMeasurePreserving_fst.ae (D.tiltedLaw_univ_ae' P q)

end PriceOfDiscovery.Design
