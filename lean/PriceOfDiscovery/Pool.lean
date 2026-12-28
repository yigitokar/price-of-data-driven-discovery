import PriceOfDiscovery.Protocol

/-!
# Measurability of functions of an unordered pool
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

variable {𝒵 : Type*}

lemma card_pool {k : ℕ} (v : Fin k → 𝒵) : Multiset.card (pool v) = k := by
  simp [pool]

lemma pool_comp_perm {k : ℕ} (v : Fin k → 𝒵) (σ : Equiv.Perm (Fin k)) :
    pool (v ∘ σ) = pool v := by
  unfold pool
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv σ)

lemma pool_listing (H : Multiset 𝒵) : pool (listing H) = H := by
  have key : ∀ (l : List 𝒵) (k : ℕ) (h : k = l.length),
      List.ofFn (fun i : Fin k => l.get (i.cast h)) = l := by
    rintro l k rfl
    simp
  unfold pool listing
  rw [Fin.univ_val_map, key, Multiset.coe_toList]

lemma exists_perm_of_pool_eq {k : ℕ} {v w : Fin k → 𝒵} (h : pool v = pool w) :
    ∃ σ : Equiv.Perm (Fin k), v ∘ σ = w := by
  classical
  have hcard : ∀ z, Fintype.card {i // w i = z} = Fintype.card {i // v i = z} := by
    intro z
    have hz := congrArg (Multiset.count z) h
    unfold pool at hz
    rw [Multiset.count_map, Multiset.count_map] at hz
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := z)] at hz
    exact hz.symm
  refine ⟨Equiv.ofFiberEquiv fun z => Fintype.equivOfCardEq (hcard z), ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map _ i

variable [MeasurableSpace 𝒵]

lemma measurable_pool {k : ℕ} : Measurable (fun v : Fin k → 𝒵 => pool v) := by
  intro s hs
  have := (MeasurableSpace.measurableSet_iInf.1 hs) k
  exact this

lemma measurable_multiset_iff {β : Type*} [MeasurableSpace β] {f : Multiset 𝒵 → β} :
    Measurable f ↔ ∀ k : ℕ, Measurable fun v : Fin k → 𝒵 => f (pool v) := by
  constructor
  · intro h k
    exact h.comp measurable_pool
  · intro h s hs
    exact MeasurableSpace.measurableSet_iInf.2 fun k => h k hs

lemma measurable_card : Measurable fun H : Multiset 𝒵 => Multiset.card H := by
  refine measurable_multiset_iff.2 fun k => ?_
  simp only [card_pool]
  exact measurable_const

omit [MeasurableSpace 𝒵] in
lemma pool_append {n d : ℕ} (S : Fin n → 𝒵) (E : Fin d → 𝒵) :
    pool (Fin.append S E) = pool S + pool E := by
  unfold pool
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append]
  rfl

lemma measurable_append (n d : ℕ) :
    Measurable fun p : (Fin n → 𝒵) × (Fin d → 𝒵) => Fin.append p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply i).comp measurable_snd

/-- Rows `S ω`, together with those rows `z ω j` for which `ω ∈ a j`, form a measurable pool. -/
lemma measurable_pool_add {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {S : Ω → Fin n → 𝒵}
    (hS : Measurable S) {z : Ω → Fin m → 𝒵} (hz : Measurable z) {a : Fin m → Set Ω}
    (ha : ∀ j, MeasurableSet (a j)) (acc : Ω → Finset (Fin m))
    (hacc : ∀ ω j, j ∈ acc ω ↔ ω ∈ a j) :
    Measurable fun ω => pool (S ω) + (acc ω).val.map (z ω) := by
  have hset : ∀ J : Finset (Fin m), MeasurableSet {ω | acc ω = J} := by
    intro J
    have : {ω | acc ω = J} = ⋂ j, {ω | ω ∈ a j ↔ j ∈ J} := by
      ext ω; simp [Finset.ext_iff, hacc]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    by_cases h : j ∈ J
    · simp only [h, iff_true]; exact ha j
    · simp only [h, iff_false]; exact (ha j).compl
  have key : ∀ (w : Fin m → 𝒵) (J : Finset (Fin m)),
      J.val.map w = pool fun i : Fin J.card => w (J.orderEmbOfFin rfl i) := by
    intro w J
    unfold pool
    have h1 : J = Finset.univ.map (J.orderEmbOfFin rfl).toEmbedding := by
      ext j
      have := congrArg (fun A : Set (Fin m) => j ∈ A) (Finset.range_orderEmbOfFin J rfl)
      simp only [mem_range, Finset.mem_coe, eq_iff_iff] at this
      constructor
      · intro hj
        obtain ⟨y, hy⟩ := this.2 hj
        exact Finset.mem_map.2 ⟨y, Finset.mem_univ _, hy⟩
      · intro hj
        obtain ⟨y, _, hy⟩ := Finset.mem_map.1 hj
        exact this.1 ⟨y, hy⟩
    conv_lhs => rw [h1]
    rw [Finset.map_val, Multiset.map_map]
    rfl
  intro s hs
  have : (fun ω => pool (S ω) + (acc ω).val.map (z ω)) ⁻¹' s
      = ⋃ J : Finset (Fin m), {ω | acc ω = J}
          ∩ (fun ω => pool (Fin.append (S ω) fun i : Fin J.card =>
              z ω (J.orderEmbOfFin rfl i))) ⁻¹' s := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left',
      pool_append, ← key]
  rw [this]
  refine MeasurableSet.iUnion fun J => (hset J).inter ?_
  have hm : Measurable fun ω => fun i : Fin J.card => z ω (J.orderEmbOfFin rfl i) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp hz
  exact (measurable_pool.comp ((measurable_append n J.card).comp (hS.prodMk hm))) hs

end PriceOfDiscovery
