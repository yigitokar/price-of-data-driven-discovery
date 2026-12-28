import Mathlib

/-!
# Protocol 1 of "The Price of Data-Driven Discovery", as a probability space

This file contains only definitions (and the measurability facts that the definitions need).
Compare it, `Experiment.lean` (definitions) and `Theorem2.lean` (statements) with the paper.
Nothing here is assumed: there are no axioms.

Notation of the paper                      name here
-----------------------------------------  ------------------------------------------
row space, law `P` of one row              `𝒵`, `P`
seed `U` and its law                       `𝒰`, `Design.seedLaw`
question `q`, score `X_q`                  `q : 𝒬`, `Design.score q`
the agent                                  `Design.agent`
search file `S` (`n` rows, ordered)        `S : Fin n → 𝒵`
secret rows `R` (`m` rows)                 first components of `r : Fin m → 𝒵 × ℝ`
uniforms behind the acceptance steps       second components of `r`
tilt `λ`, its law `g(λ)dλ`                 `t : ℝ`, `Design.tiltLaw`
pool `H` without provenance and order      `H : Multiset 𝒵`
`d`                                        `Multiset.card H - n`
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

/-! ## Unordered pools -/

/-- The unordered pool of the rows `v 0, …, v (k-1)`.  Repeated rows are counted separately. -/
def pool {𝒵 : Type*} {k : ℕ} (v : Fin k → 𝒵) : Multiset 𝒵 :=
  (Finset.univ : Finset (Fin k)).val.map v

/-- A set of pools is measurable if, for every `k`, the set of ordered `k`-tuples whose pool lies in
it is measurable.  So the information in the pool is exactly the information in the ordered rows
that does not depend on their order. -/
instance instMeasurableSpaceMultiset {𝒵 : Type*} [MeasurableSpace 𝒵] :
    MeasurableSpace (Multiset 𝒵) :=
  ⨅ k : ℕ, MeasurableSpace.map (fun v : Fin k → 𝒵 => pool v) inferInstance

/-- Some listing of the rows of a pool.  Which one is irrelevant: see `rawK_comp_perm`. -/
noncomputable def listing {𝒵 : Type*} (H : Multiset 𝒵) : Fin (Multiset.card H) → 𝒵 :=
  fun i => H.toList.get (i.cast (Multiset.length_toList H).symm)

/-! ## Two general constructions -/

/-- The uniform distribution on `[0,1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The probability measure proportional to `μ`. -/
noncomputable def normalize {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure α :=
  (μ univ)⁻¹ • μ

/-- The `α`-quantile of a law on the line. -/
noncomputable def quantile (μ : Measure ℝ) (α : ℝ) : ℝ := sInf {x | α ≤ μ.real (Iic x)}

/-! ## What the analyst fixes in advance -/

/-- The sample split, the range and the law of the tilt, the scores and the agent. -/
structure Design (𝒵 𝒰 𝒬 : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] where
  /-- number of rows in the search file -/
  n : ℕ
  /-- number of secret rows -/
  m : ℕ
  /-- range of the tilt -/
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  ℓ_le_one : ℓ ≤ 1
  /-- law of the tilt.  The paper takes `g(λ)dλ` with a bounded density `g` on `[-ℓ,ℓ]`. -/
  tiltLaw : Measure ℝ
  tiltLaw_prob : IsProbabilityMeasure tiltLaw
  tiltLaw_support : tiltLaw (Icc (-ℓ) ℓ)ᶜ = 0
  /-- law of the seed of one run of the agent -/
  seedLaw : Measure 𝒰
  seedLaw_prob : IsProbabilityMeasure seedLaw
  /-- the score `X_q` of the question `q` -/
  score : 𝒬 → 𝒵 → ℝ
  score_measurable : ∀ q, Measurable (score q)
  score_mem : ∀ q z, score q z ∈ Icc (-1 : ℝ) 1
  /-- the agent: from a file of `n` rows and a seed to a question, or to `none` ("nothing") -/
  agent : (Fin n → 𝒵) × 𝒰 → Option 𝒬
  agent_measurable : ∀ q, MeasurableSet {y | agent y = some q}

namespace Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

instance : IsProbabilityMeasure D.tiltLaw := D.tiltLaw_prob
instance : IsProbabilityMeasure D.seedLaw := D.seedLaw_prob

/-- The score used by the protocol when the agent's answer is `a`.  If the agent names nothing the
protocol stops; to have a definition we then use the score zero.  No theorem looks at that case. -/
def scoreOf : Option 𝒬 → 𝒵 → ℝ
  | none => fun _ => 0
  | some q => D.score q

/-! ## Steps 1 to 3: the real experiment -/

/-- Outcomes of steps 1 to 3: `((S, U), λ, (Rⱼ, aⱼ)ⱼ)` with `aⱼ` the uniform variable that decides
whether the secret row `Rⱼ` is accepted. -/
abbrev Stage1 : Type _ := ((Fin D.n → 𝒵) × 𝒰) × ℝ × (Fin D.m → 𝒵 × ℝ)

/-- All rows are i.i.d. from `P`; seed, tilt and acceptance uniforms are independent of the rows and
of each other. -/
noncomputable def stage1Law (P : Measure 𝒵) : Measure D.Stage1 :=
  ((Measure.pi fun _ : Fin D.n => P).prod D.seedLaw).prod
    (D.tiltLaw.prod (Measure.pi fun _ : Fin D.m => P.prod unif))

/-- The agent's answer in the real experiment. -/
def answer (ω : D.Stage1) : Option 𝒬 := D.agent ω.1

/-- The event `A`: the agent names `q`. -/
def named (q : 𝒬) : Set D.Stage1 := {ω | D.answer ω = some q}

/-- Step 2: the secret row `z` with uniform `a` is accepted if `a ≤ c(1+λX(z))`, `c = 1/(1+ℓ)`. -/
noncomputable def accepted (x : 𝒵 → ℝ) (t : ℝ) (r : Fin D.m → 𝒵 × ℝ) : Finset (Fin D.m) :=
  {j | (r j).2 ≤ 1 / (1 + D.ℓ) * (1 + t * x (r j).1)}

/-- Step 3 when the score is `x`: the search file and the accepted rows, without provenance and
order. -/
noncomputable def poolWith (x : 𝒵 → ℝ) (ω : D.Stage1) : Multiset 𝒵 :=
  pool ω.1.1 + (D.accepted x ω.2.1 ω.2.2).val.map fun j => (ω.2.2 j).1

/-- Step 3: the pool `H`, built with the score of the question that the agent named. -/
noncomputable def thePool (ω : D.Stage1) : Multiset 𝒵 :=
  D.poolWith (D.scoreOf (D.answer ω)) ω

/-- A value of `(λ, S, U)`. -/
abbrev Draw : Type _ := (ℝ × (Fin D.n → 𝒵)) × 𝒰

/-- The true `(λ, S, U)`. -/
def trueDraw (ω : D.Stage1) : D.Draw := ((ω.2.1, ω.1.1), ω.1.2)

/-- "The agent names `q`" as a set of values of `(λ, S, U)`. -/
def namedDraw (q : 𝒬) : Set D.Draw := {y | D.agent (y.1.2, y.2) = some q}

/-! ## The law `K_{H,d}` -/

/-- A permutation `σ` of the `k` places of a listed pool says: the first `n` places of `v ∘ σ` are
the rebuilt search file (in this order), the remaining `d = k - n` places are the set `D*`.
This is `∏_{z ∈ D*} (1 + λ X(z))`. -/
def weight (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) (t : ℝ) (σ : Equiv.Perm (Fin k)) : ℝ :=
  ∏ i : Fin k with D.n ≤ i.val, (1 + t * x (v (σ i)))

/-- The rebuilt search file `H ∖ D*`, in the order given by `σ`. -/
def file {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) (σ : Equiv.Perm (Fin k)) : Fin D.n → 𝒵 :=
  fun i => v (σ (Fin.castLE h i))

/-- The law of `(λ*, S*)` when `(λ*, D*)` has the law (1) of the paper and `S*` is `H ∖ D*` in
uniformly random order, before normalization: tilt law times uniform assignment, with density
`∏_{D*} (1 + λ X)`.  `Bridge.lean` shows that the law of `(λ*, D*)` is indeed display (1). -/
noncomputable def rawK (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) : Measure (ℝ × (Fin D.n → 𝒵)) :=
  if h : D.n ≤ k then
    ∑ σ : Equiv.Perm (Fin k),
      (D.tiltLaw.withDensity fun t => ENNReal.ofReal (D.weight x v t σ)).map
        fun t => (t, D.file h v σ)
  else 0

/-- `K_{H,d}` for the score `x`, as the law of one proposal together with a fresh seed. -/
noncomputable def proposalLaw (x : 𝒵 → ℝ) (H : Multiset 𝒵) : Measure D.Draw :=
  (normalize (D.rawK x (listing H))).prod D.seedLaw

/-- `K^A_{H,d}`: the law of a proposal conditioned on the agent naming `q`. -/
noncomputable def keptLaw (q : 𝒬) (H : Multiset 𝒵) : Measure D.Draw :=
  (D.proposalLaw (D.score q) H)[|D.namedDraw q]

/-- `r_μ(λ) = (1 - λμ/ℓ)^(m-d)` for a pool with `d` accepted rows. -/
noncomputable def ratio (μ : ℝ) (H : Multiset 𝒵) (t : ℝ) : ℝ :=
  (1 - t * μ / D.ℓ) ^ (D.m - (Multiset.card H - D.n))

/-- The law with density proportional to `r_μ(λ)` with respect to `K^A_{H,d}`. -/
noncomputable def tiltedLaw (q : 𝒬) (μ : ℝ) (H : Multiset 𝒵) : Measure D.Draw :=
  normalize ((D.keptLaw q H).withDensity fun y => ENNReal.ofReal (D.ratio μ H y.1.1))

/-! ## Steps 4 and 5: the reruns and the p-value -/

/-- Outcomes of steps 4 and 5: `B` proposals `(λ*, S*, U*)` with their seeds, and `V`. -/
abbrev Stage2 (B : ℕ) : Type _ := (Fin B → D.Draw) × ℝ

/-- Given steps 1 to 3 the proposals are independent draws from `K_{H,d}` with fresh seeds, and `V`
is an independent uniform variable.  The law depends on step 1 to 3 only through the pool and the
question that was named. -/
noncomputable def stage2Law (B : ℕ) (ω : D.Stage1) : Measure (D.Stage2 B) :=
  (Measure.pi fun _ : Fin B => D.proposalLaw (D.scoreOf (D.answer ω)) (D.thePool ω)).prod unif

/-- The proposals that are kept: the rerun gives the same answer as the original run. -/
noncomputable def kept {B : ℕ} (a : Option 𝒬) (y : Fin B → D.Draw) : Finset (Fin B) :=
  open Classical in {j | D.agent ((y j).1.2, (y j).2) = a}

end Design

/-- Step 5: the randomized rank of `t` among the kept tilts `s j`, `j ∈ J`. -/
noncomputable def pValue {ι : Type*} (t : ℝ) (J : Finset ι) (s : ι → ℝ) (V : ℝ) : ℝ :=
  (((J.filter fun j => s j < t).card : ℝ) + V * (1 + ((J.filter fun j => s j = t).card : ℝ))) /
    ((J.card : ℝ) + 1)

namespace Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-- The p-value of Protocol 1. -/
noncomputable def thePValue {B : ℕ} (ω : D.Stage1 × D.Stage2 B) : ℝ :=
  pValue ω.1.2.1 (D.kept (D.answer ω.1) ω.2.1) (fun j => (ω.2.1 j).1.1) ω.2.2

/-- The ideal test (`B = ∞`) rejects when `λ` is below the `α`-quantile of `K^A_{H,d}`.
It is defined without reference to `P`. -/
noncomputable def idealTest (q : 𝒬) (α : ℝ) (H : Multiset 𝒵) (y : D.Draw) : ℝ :=
  if y.1.1 < quantile ((D.keptLaw q H).map fun y => y.1.1) α then 1 else 0

end Design

end PriceOfDiscovery
