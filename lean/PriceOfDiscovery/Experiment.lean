import PriceOfDiscovery.Kernels

/-!
# The whole experiment as one probability law

These definitions complete `Protocol.lean`: they glue steps 1 to 3 to steps 4 and 5.  They need the
measurability facts proved in `Kernels.lean`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-- `H ↦` the law with density proportional to `r_μ` with respect to `K^A_{H,d}`, as a kernel. -/
noncomputable def tiltedKernel (q : 𝒬) (μ : ℝ) : Kernel (Multiset 𝒵) D.Draw where
  toFun := D.tiltedLaw q μ
  measurable' := D.measurable_tiltedLaw q μ

/-- Every event is a countable union over the possible answers of the agent. -/
lemma measurable_of_answer [Countable 𝒬] {β : Type*} [MeasurableSpace β]
    {f : Option 𝒬 → D.Stage1 → β} (hf : ∀ a, Measurable (f a)) :
    Measurable fun ω => f (D.answer ω) ω := by
  have ha : ∀ a : Option 𝒬, MeasurableSet {ω : D.Stage1 | D.answer ω = a} := by
    have hs : ∀ q, MeasurableSet {ω : D.Stage1 | D.answer ω = some q} := fun q =>
      measurable_fst (D.agent_measurable q)
    intro a
    cases a with
    | some q => exact hs q
    | none =>
      have : {ω : D.Stage1 | D.answer ω = none} = (⋃ q, {ω | D.answer ω = some q})ᶜ := by
        ext ω
        cases h : D.answer ω <;> simp [h]
      rw [this]
      exact (MeasurableSet.iUnion hs).compl
  intro s hs
  have : (fun ω => f (D.answer ω) ω) ⁻¹' s
      = ⋃ a, {ω : D.Stage1 | D.answer ω = a} ∩ f a ⁻¹' s := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun a => (ha a).inter (hf a hs)

/-- The pool is a measurable function of the experiment. -/
lemma measurable_thePool [Countable 𝒬] : Measurable D.thePool :=
  D.measurable_of_answer fun a => D.measurable_poolWith (D.measurable_scoreOf a)

/-- Given a pool, `B` proposals with fresh seeds and the uniform variable `V`. -/
noncomputable def proposalsKernel (a : Option 𝒬) (B : ℕ) : Kernel (Multiset 𝒵) (D.Stage2 B) :=
  (⟨fun H => Measure.pi fun _ : Fin B => D.proposalLaw (D.scoreOf a) H,
    measurable_pi_kernel (D.proposalKernel (D.measurable_scoreOf a)) B⟩ : Kernel _ _)
    ×ₖ Kernel.const _ unif

lemma proposalsKernel_apply (a : Option 𝒬) (B : ℕ) (H : Multiset 𝒵) :
    D.proposalsKernel a B H
      = (Measure.pi fun _ : Fin B => D.proposalLaw (D.scoreOf a) H).prod unif := by
  have : IsFiniteKernel (⟨fun H => Measure.pi fun _ : Fin B => D.proposalLaw (D.scoreOf a) H,
      measurable_pi_kernel (D.proposalKernel (D.measurable_scoreOf a)) B⟩ :
      Kernel (Multiset 𝒵) (Fin B → D.Draw)) := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun H => ?_⟩⟩
    change (Measure.pi fun _ : Fin B => D.proposalLaw (D.scoreOf a) H) univ ≤ 1
    rw [Measure.pi_univ]
    exact Finset.prod_le_one' fun i _ => D.proposalLaw_univ_le _ H
  unfold proposalsKernel
  rw [Kernel.prod_apply, Kernel.const_apply]
  rfl

/-- Steps 4 and 5 given steps 1 to 3, as a kernel: at `ω` it is `D.stage2Law B ω`. -/
noncomputable def stage2Kernel [Countable 𝒬] (B : ℕ) : Kernel D.Stage1 (D.Stage2 B) where
  toFun := D.stage2Law B
  measurable' := by
    have h := D.measurable_of_answer (f := fun a ω =>
      D.proposalsKernel a B (D.poolWith (D.scoreOf a) ω)) fun a =>
        (D.proposalsKernel a B).measurable.comp (D.measurable_poolWith (D.measurable_scoreOf a))
    simp only [proposalsKernel_apply] at h
    exact h

/-- The law of the whole of Protocol 1 with `B` proposals. -/
noncomputable def fullLaw [Countable 𝒬] (P : Measure 𝒵) (B : ℕ) :
    Measure (D.Stage1 × D.Stage2 B) :=
  D.stage1Law P ⊗ₘ D.stage2Kernel B

/-- The event `A` in the whole experiment. -/
def namedFull (q : 𝒬) (B : ℕ) : Set (D.Stage1 × D.Stage2 B) := Prod.fst ⁻¹' D.named q

/-- The information in the unordered pool (which includes `d`). -/
noncomputable def poolInfo (B : ℕ) : MeasurableSpace (D.Stage1 × D.Stage2 B) :=
  MeasurableSpace.comap (fun ω => D.thePool ω.1) inferInstance

/-- The experiment of steps 1 to 3 given `A`, with an independent uniform variable. -/
noncomputable def testLaw (P : Measure 𝒵) (q : 𝒬) : Measure (D.Stage1 × ℝ) :=
  ((D.stage1Law P)[|D.named q]).prod unif

/-- The information in the unordered pool. -/
noncomputable def poolInfoW : MeasurableSpace (D.Stage1 × ℝ) :=
  MeasurableSpace.comap (fun ω => D.thePool ω.1) inferInstance

end PriceOfDiscovery.Design
