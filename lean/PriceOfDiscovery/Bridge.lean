import PriceOfDiscovery.Kernels
import PriceOfDiscovery.Abstract

/-!
# `rawK` is display (1) of the paper plus a uniformly random order

In `Protocol.lean` the law `K_{H,d}` is written as a sum over permutations `σ` of the `k` places of
a listed pool.  Here we check that this is the law described in the paper.

* `rawK_eq_orders` is the full statement.  Up to a constant, `rawK` is the sum over all ordered
  choices of `n` different places (the file), each with the weight `∏_{z ∈ D*} (1 + λ X(z))`, where
  `D*` is the set of the other places.  The weight does not depend on the order, so all orders of a
  file are equally likely.
* `proposalLaw_eq_orders` says the same for `proposalLaw`, the law that the theorems use.
* `law_tilt_dropped` is display (1) itself, the law of `(λ*, D*)`.
* `card_dropped_eq`, `card_order_eq` and `orders_per_set` are the counts behind them: every `D*`
  comes from `n! d!` permutations, every ordered file from `d!`, and every `D*` leaves `n!` orders.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery.Design

variable {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] (D : Design 𝒵 𝒰 𝒬)

/-- The places of the pool that form `D*`. -/
def dropped {k : ℕ} (σ : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  (Finset.univ.filter fun i : Fin k => D.n ≤ i.val).map σ.toEmbedding

lemma card_tail {k : ℕ} (h : D.n ≤ k) :
    (Finset.univ.filter fun i : Fin k => D.n ≤ i.val).card = k - D.n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.card_filter, Fin.sum_univ_add]
  have h1 : ∀ i : Fin D.n, ¬ D.n ≤ (Fin.castAdd d i).val := fun i => by
    simp only [Fin.val_castAdd, not_le]; exact i.isLt
  simp [h1]

lemma card_dropped {k : ℕ} (h : D.n ≤ k) (σ : Equiv.Perm (Fin k)) :
    (D.dropped σ).card = k - D.n := by
  rw [dropped, Finset.card_map, D.card_tail h]

/-- The weight of an assignment is `∏_{z ∈ D*} (1 + λ X(z))`. -/
lemma weight_eq (x : 𝒵 → ℝ) {k : ℕ} (v : Fin k → 𝒵) (t : ℝ) (σ : Equiv.Perm (Fin k)) :
    D.weight x v t σ = ∏ i ∈ D.dropped σ, (1 + t * x (v i)) := by
  rw [dropped, Finset.prod_map]
  rfl

lemma dropped_mul {k : ℕ} (τ σ : Equiv.Perm (Fin k)) :
    D.dropped (τ * σ) = (D.dropped σ).map τ.toEmbedding := by
  rw [dropped, dropped, Finset.map_map]
  rfl

/-- Every set of `d = k - n` places is `D*` for the same number `n! d!` of permutations. -/
theorem card_dropped_eq {k : ℕ} (h : D.n ≤ k) (A : Finset (Fin k)) (hA : A.card = k - D.n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => D.dropped σ = A).card
      = D.n.factorial * (k - D.n).factorial := by
  classical
  -- the number is the same for all sets of this size
  have hsame : ∀ A' : Finset (Fin k), A'.card = k - D.n →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => D.dropped σ = A').card
        = (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => D.dropped σ = A).card := by
    intro A' hA'
    let e : {i // i ∈ A'} ≃ {i // i ∈ A} := Finset.equivOfCardEq (hA'.trans hA.symm)
    let τ : Equiv.Perm (Fin k) := e.extendSubtype
    have hτ : A'.map τ.toEmbedding = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        exact e.extendSubtype_mem i hi
      · rw [Finset.card_map, hA, hA']
    refine Finset.card_equiv (Equiv.mulLeft τ) fun σ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, D.dropped_mul]
    constructor
    · rintro rfl; exact hτ
    · intro h'
      rw [← hτ] at h'
      exact Finset.map_injective _ h'
  have htot : ∑ A' ∈ Finset.powersetCard (k - D.n) Finset.univ,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => D.dropped σ = A').card = k.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin k) => D.dropped σ)]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ _
      exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, D.card_dropped h σ⟩)
  rw [Finset.sum_congr rfl fun A' hA' => hsame A' (Finset.mem_powersetCard.1 hA').2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    at htot
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k D.n)
  rw [Nat.sub_sub_self h] at hc
  have hpos : 0 < k.choose (k - D.n) := Nat.choose_pos (Nat.sub_le _ _)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [htot, ← hc]
  ring

/-- **Display (1).** The law of `(λ*, D*)`, with `D*` recorded as a set of places of the pool, is,
up to the constant `n! d!`, the tilt law times counting measure on the sets of `d` places with
density `∏_{z ∈ D*} (1 + λ X(z))`. -/
theorem law_tilt_dropped (x : 𝒵 → ℝ) {k : ℕ} (h : D.n ≤ k)
    (v : Fin k → 𝒵) [MeasurableSpace (Finset (Fin k))] :
    ∑ σ : Equiv.Perm (Fin k), (D.tiltLaw.withDensity fun t => ENNReal.ofReal (D.weight x v t σ)).map
        (fun t => (t, D.dropped σ))
      = (D.n.factorial * (k - D.n).factorial) • ∑ A ∈ Finset.powersetCard (k - D.n) Finset.univ,
        (D.tiltLaw.withDensity fun t => ENNReal.ofReal (∏ i ∈ A, (1 + t * x (v i)))).map
          (fun t => (t, A)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.powersetCard (k - D.n) Finset.univ)
    (g := fun σ : Equiv.Perm (Fin k) => D.dropped σ)
    fun σ _ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, D.card_dropped h σ⟩,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← D.card_dropped_eq h A (Finset.mem_powersetCard.1 hA).2, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← (Finset.mem_filter.1 hσ).2]
  simp only [D.weight_eq]

/-- `D*` is the set of places that the file does not use. -/
lemma dropped_eq {k : ℕ} (h : D.n ≤ k) (σ : Equiv.Perm (Fin k)) :
    D.dropped σ = Finset.univ.filter fun j => ∀ i : Fin D.n, σ (Fin.castLE h i) ≠ j := by
  ext j
  simp only [dropped, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩ i' he
    have : (Fin.castLE h i').val = i.val := congrArg Fin.val (σ.injective he)
    have h2 := i'.isLt
    rw [Fin.val_castLE] at this
    omega
  · intro hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    by_contra hlt
    exact hj ⟨(σ.symm j).val, not_le.1 hlt⟩ (by
      rw [show Fin.castLE h ⟨(σ.symm j).val, not_le.1 hlt⟩ = σ.symm j from Fin.ext rfl]
      exact σ.apply_symm_apply j)

/-- Every ordered choice `e` of `n` different places is the file for the same number `(k - n)!` of
permutations. -/
theorem card_order_eq {k : ℕ} (h : D.n ≤ k) (e : Fin D.n ↪ Fin k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
      (Fin.castLEEmb h).trans σ.toEmbedding = e).card = (k - D.n).factorial := by
  classical
  have hsame : ∀ e' : Fin D.n ↪ Fin k,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
        (Fin.castLEEmb h).trans σ.toEmbedding = e').card
      = (Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
        (Fin.castLEEmb h).trans σ.toEmbedding = e).card := by
    intro e'
    let r : {j // j ∈ Set.range e'} ≃ {j // j ∈ Set.range e} :=
      (Equiv.ofInjective e' e'.injective).symm.trans (Equiv.ofInjective e e.injective)
    let τ : Equiv.Perm (Fin k) := r.extendSubtype
    have hτ : ∀ i, τ (e' i) = e i := by
      intro i
      have hm : e' i ∈ Set.range e' := ⟨i, rfl⟩
      rw [show τ (e' i) = _ from r.extendSubtype_apply_of_mem _ hm]
      have : (Equiv.ofInjective e' e'.injective).symm ⟨e' i, hm⟩ = i :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      simp only [r, Equiv.trans_apply, this]
      rfl
    refine Finset.card_equiv (Equiv.mulLeft τ) fun σ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
      Function.Embedding.ext_iff]
    refine forall_congr' fun i => ?_
    change σ (Fin.castLE h i) = e' i ↔ τ (σ (Fin.castLE h i)) = e i
    rw [← hτ i]
    exact τ.injective.eq_iff.symm
  have htot : ∑ e' : Fin D.n ↪ Fin k, (Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
      (Fin.castLEEmb h).trans σ.toEmbedding = e').card = k.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin k) => (Fin.castLEEmb h).trans σ.toEmbedding)
      fun σ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun e' _ => hsame e', Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at htot
  have hf := Nat.factorial_mul_descFactorial h
  have hpos : 0 < k.descFactorial D.n := Nat.descFactorial_pos.2 h
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [htot, ← hf, mul_comm]

/-- **Display (1) with a uniformly random order.**  Up to the constant `d!`, `rawK` is the sum over
all ordered choices `e` of `n` different places of the pool.  The file is `v ∘ e`, `D*` is the set of
places that `e` does not use, and the weight `∏_{z ∈ D*} (1 + λ X(z))` depends on `e` only through
`D*`: so `(λ*, D*)` has the law (1), and given `(λ*, D*)` all orders of the file have the same
probability. -/
theorem rawK_eq_orders (x : 𝒵 → ℝ) {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) :
    D.rawK x v = (k - D.n).factorial • ∑ e : Fin D.n ↪ Fin k,
      (D.tiltLaw.withDensity fun t =>
        ENNReal.ofReal (∏ i with ∀ j, e j ≠ i, (1 + t * x (v i)))).map fun t => (t, v ∘ e) := by
  classical
  rw [rawK, dif_pos h, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := (Finset.univ : Finset (Fin D.n ↪ Fin k)))
    (g := fun σ : Equiv.Perm (Fin k) => (Fin.castLEEmb h).trans σ.toEmbedding)
    fun σ _ => Finset.mem_univ _, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← D.card_order_eq h e, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have he := (Finset.mem_filter.1 hσ).2
  have hfile : D.file h v σ = v ∘ e := by rw [← he]; rfl
  have hset : D.dropped σ = Finset.univ.filter fun i => ∀ j, e j ≠ i := by
    rw [D.dropped_eq h, ← he]; rfl
  rw [hfile, ← hset]
  simp only [D.weight_eq]

/-- Every set `D*` of `d` places leaves exactly `n!` orders of the file. -/
theorem orders_per_set {k : ℕ} (h : D.n ≤ k) (A : Finset (Fin k)) (hA : A.card = k - D.n) :
    (Finset.univ.filter fun e : Fin D.n ↪ Fin k =>
      (Finset.univ.filter fun i => ∀ j, e j ≠ i) = A).card = D.n.factorial := by
  classical
  have key := D.card_dropped_eq h A hA
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => D.dropped σ = A).card
      = ∑ e ∈ (Finset.univ.filter fun e : Fin D.n ↪ Fin k =>
          (Finset.univ.filter fun i => ∀ j, e j ≠ i) = A), (k - D.n).factorial := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin k) => (Fin.castLEEmb h).trans σ.toEmbedding)
      (t := Finset.univ.filter fun e : Fin D.n ↪ Fin k =>
          (Finset.univ.filter fun i => ∀ j, e j ≠ i) = A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [← D.card_order_eq h e, Finset.filter_filter]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hh => hh.2
      · intro hh
        refine ⟨?_, hh⟩
        rw [D.dropped_eq h, ← (Finset.mem_filter.1 he).2, ← hh]; rfl
    · intro σ hσ
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
      rw [D.dropped_eq h] at this
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)
  rw [h1, Finset.sum_const, smul_eq_mul] at key
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) key

/-- The proposal law that the theorems use, for the pool of `v`: the constant of `rawK_eq_orders`
cancels, and an independent seed is added. -/
theorem proposalLaw_eq_orders (x : 𝒵 → ℝ) {k : ℕ} (h : D.n ≤ k) (v : Fin k → 𝒵) :
    D.proposalLaw x (pool v) = (normalize (∑ e : Fin D.n ↪ Fin k,
      (D.tiltLaw.withDensity fun t =>
        ENNReal.ofReal (∏ i with ∀ j, e j ≠ i, (1 + t * x (v i)))).map fun t => (t, v ∘ e))).prod
      D.seedLaw := by
  unfold proposalLaw
  rw [D.rawK_listing, D.rawK_eq_orders x h v, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    normalize_smul _ (by exact_mod_cast (Nat.factorial_pos _).ne') (ENNReal.natCast_ne_top _)]
end PriceOfDiscovery.Design
