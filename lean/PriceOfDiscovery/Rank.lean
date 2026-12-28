import PriceOfDiscovery.Protocol

/-!
# The randomized rank

`sum_rank`: for any finite list of numbers, with ties, the randomized ranks of the entries among the
others are on average below `α` with probability exactly `α`.
`rank_exact`: hence the randomized rank of a draw from `M` conditioned on `A`, among those of `B`
further independent draws from `M` that fall in `A`, is exactly uniform.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

lemma telescope (f : ℝ → ℝ) (c : ℝ → ℝ) (V : Finset ℝ) :
    ∑ x ∈ V, (f (∑ y ∈ V with y ≤ x, c y) - f (∑ y ∈ V with y < x, c y))
      = f (∑ y ∈ V, c y) - f 0 := by
  classical
  induction V using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert has]
    have h1 : (insert a s).filter (fun y => y ≤ a) = insert a s := by
      apply Finset.filter_true_of_mem
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (ha y hy).le
    have h2 : (insert a s).filter (fun y => y < a) = s := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hy
      · exact fun hy => ⟨Or.inr hy, ha y hy⟩
    have h3 : ∀ x ∈ s, (insert a s).filter (fun y => y ≤ x) = s.filter (fun y => y ≤ x) := by
      intro x hx
      rw [Finset.filter_insert, if_neg (not_le.2 (ha x hx))]
    have h4 : ∀ x ∈ s, (insert a s).filter (fun y => y < x) = s.filter (fun y => y < x) := by
      intro x hx
      rw [Finset.filter_insert, if_neg (not_lt.2 (ha x hx).le)]
    have h5 : ∑ x ∈ s, (f (∑ y ∈ insert a s with y ≤ x, c y)
          - f (∑ y ∈ insert a s with y < x, c y))
        = ∑ x ∈ s, (f (∑ y ∈ s with y ≤ x, c y) - f (∑ y ∈ s with y < x, c y)) :=
      Finset.sum_congr rfl fun x hx => by rw [h3 x hx, h4 x hx]
    rw [h1, h2, h5, ih]
    ring

/-- Length of `{V ∈ [0,1] : a + V b ≤ t}`. -/
lemma unif_real_le {a b t : ℝ} (hb : 0 < b) :
    unif.real {V | a + V * b ≤ t} = (min t (a + b) - min t a) / b := by
  have hset : {V : ℝ | a + V * b ≤ t} = Iic ((t - a) / b) := by
    ext V
    simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  rw [hset, unif, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  rcases le_total t a with h | h
  · have hle : (t - a) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    have : volume (Iic ((t - a) / b) ∩ Icc (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (t := {0}) ?_ (by simp)
      rintro V ⟨h1, h2, _⟩
      exact le_antisymm (le_trans h1 hle) h2
    rw [this, min_eq_left h, min_eq_left (by linarith)]
    simp
  · rcases le_total t (a + b) with h' | h'
    · have h1 : (t - a) / b ≤ 1 := by rw [div_le_one hb]; linarith
      have h0 : 0 ≤ (t - a) / b := div_nonneg (by linarith) hb.le
      have : Iic ((t - a) / b) ∩ Icc (0 : ℝ) 1 = Icc 0 ((t - a) / b) := by
        ext V; constructor
        · rintro ⟨h2, h3, _⟩; exact ⟨h3, h2⟩
        · rintro ⟨h2, h3⟩; exact ⟨h3, h2, le_trans h3 h1⟩
      rw [this, min_eq_left h', min_eq_right h, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal h0]
    · have h1 : 1 ≤ (t - a) / b := by rw [one_le_div hb]; linarith
      have : Iic ((t - a) / b) ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
        ext V; constructor
        · rintro ⟨_, h3⟩; exact h3
        · rintro ⟨h2, h3⟩; exact ⟨le_trans h3 h1, h2, h3⟩
      rw [this, min_eq_right h', min_eq_right h, Real.volume_Icc]
      rw [sub_zero, ENNReal.toReal_ofReal zero_le_one, add_sub_cancel_left, div_self hb.ne']

/-- Averaged over which of the entries is singled out, the randomized rank is exactly uniform. -/
lemma sum_rank {ι : Type*} [DecidableEq ι] (J : Finset ι) (s : ι → ℝ) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∑ i ∈ J, unif.real {V | pValue (s i) (J.erase i) s V ≤ α} = α * J.card := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  have hN : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  set t : ℝ := α * J.card with ht
  have ht0 : 0 ≤ t := by positivity
  have htN : t ≤ J.card := by rw [ht]; nlinarith
  let c : ℝ → ℝ := fun y => ((J.filter fun j => s j = y).card : ℝ)
  let lt : ℝ → ℝ := fun y => ((J.filter fun j => s j < y).card : ℝ)
  let g : ℝ → ℝ := fun y => (min t (lt y + c y) - min t (lt y)) / c y
  have hc : ∀ i ∈ J, 0 < c (s i) := by
    intro i hi
    have : 0 < (J.filter fun j => s j = s i).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
    exact Nat.cast_pos.2 this
  have step1 : ∀ i ∈ J, unif.real {V | pValue (s i) (J.erase i) s V ≤ α} = g (s i) := by
    intro i hi
    have e1 : ((J.erase i).filter fun j => s j < s i) = J.filter fun j => s j < s i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨fun e => by rw [e] at h'; exact lt_irrefl _ h', h⟩, h'⟩
    have e2 : (1 : ℝ) + (((J.erase i).filter fun j => s j = s i).card : ℝ) = c (s i) := by
      have : (J.erase i).filter (fun j => s j = s i) = (J.filter fun j => s j = s i).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [this]
      have hmem : i ∈ J.filter fun j => s j = s i := Finset.mem_filter.2 ⟨hi, rfl⟩
      have := Finset.card_erase_add_one hmem
      have h' : ((((J.filter fun j => s j = s i).erase i).card : ℝ)) + 1 = c (s i) := by
        have := congrArg (Nat.cast : ℕ → ℝ) this
        push_cast at this
        exact this
      linarith
    have e3 : (((J.erase i).card : ℝ) + 1) = J.card := by
      exact_mod_cast Finset.card_erase_add_one hi
    have : {V | pValue (s i) (J.erase i) s V ≤ α} = {V | lt (s i) + V * c (s i) ≤ t} := by
      ext V
      simp only [mem_ofPred_eq, pValue, e1, e2, e3, div_le_iff₀ hN, ht, lt]
    rw [this, unif_real_le (hc i hi)]
  rw [Finset.sum_congr rfl step1, Finset.sum_comp g s]
  have step2 : ∀ x ∈ J.image s, (J.filter fun j => s j = x).card • g x
      = min t (∑ y ∈ J.image s with y ≤ x, c y) - min t (∑ y ∈ J.image s with y < x, c y) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hlt : ∑ y ∈ J.image s with y < s i, c y = lt (s i) := by
      have := Finset.card_eq_sum_card_fiberwise (f := s)
        (s := J.filter fun j => s j < s i) (t := (J.image s).filter fun y => y < s i)
        (by
          intro j hj
          have hj := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
          exact Finset.mem_coe.2
            (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem s hj.1, hj.2⟩))
      simp only [lt, c]
      rw [this]
      push_cast
      refine Finset.sum_congr rfl fun y hy => ?_
      congr 2
      ext j
      simp only [Finset.mem_filter] at hy ⊢
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨⟨h, hy.2⟩, rfl⟩
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    have hle : ∑ y ∈ J.image s with y ≤ s i, c y = lt (s i) + c (s i) := by
      rw [← hlt]
      have : (J.image s).filter (fun y => y ≤ s i)
          = insert (s i) ((J.image s).filter fun y => y < s i) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h, h'⟩
          rcases h'.lt_or_eq with h'' | h''
          · exact Or.inr ⟨h, h''⟩
          · exact Or.inl h''
        · rintro (rfl | ⟨h, h'⟩)
          · exact ⟨hx, le_rfl⟩
          · exact ⟨h, h'.le⟩
      rw [this, Finset.sum_insert (by simp), add_comm]
    rw [hlt, hle, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hc i hi).ne'
  rw [Finset.sum_congr rfl step2, telescope (fun u => min t u) c]
  have hall : ∑ y ∈ J.image s, c y = J.card := by
    have := Finset.card_eq_sum_card_image s J
    simp only [c]
    exact_mod_cast this.symm
  rw [hall, min_eq_left htN, min_eq_right ht0, sub_zero]

lemma pValue_map {ι κ : Type*} (e : ι ↪ κ) (t : ℝ) (J : Finset ι) (s : κ → ℝ) (V : ℝ) :
    pValue t (J.map e) s V = pValue t J (fun j => s (e j)) V := by
  unfold pValue
  rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map, Finset.card_map]
  rfl

section
open Classical

variable {Y : Type*} [MeasurableSpace Y]

/-- The places of `z` that fall in `A`. -/
noncomputable def hits {B : ℕ} (A : Set Y) (z : Fin B → Y) : Finset (Fin B) := {j | z j ∈ A}

lemma measurable_pValue {A : Set Y} (hA : MeasurableSet A) {f : Y → ℝ} (hf : Measurable f)
    (B : ℕ) :
    Measurable fun p : ℝ × (Fin B → Y) × ℝ =>
      pValue p.1 (hits A p.2.1) (fun j => f (p.2.1 j)) p.2.2 := by
  have hz : ∀ j : Fin B, Measurable fun p : ℝ × (Fin B → Y) × ℝ => p.2.1 j := fun j =>
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hAj : ∀ j : Fin B, MeasurableSet {p : ℝ × (Fin B → Y) × ℝ | p.2.1 j ∈ A} :=
    fun j => hz j hA
  have hlt : ∀ j : Fin B, MeasurableSet {p : ℝ × (Fin B → Y) × ℝ | f (p.2.1 j) < p.1} :=
    fun j => measurableSet_lt (hf.comp (hz j)) measurable_fst
  have heq : ∀ j : Fin B, MeasurableSet {p : ℝ × (Fin B → Y) × ℝ | f (p.2.1 j) = p.1} :=
    fun j => measurableSet_eq_fun (hf.comp (hz j)) measurable_fst
  have c : ∀ (Q : Fin B → ℝ × (Fin B → Y) × ℝ → Prop) [∀ p, DecidablePred fun j => Q j p],
      (∀ j, MeasurableSet {p | Q j p}) →
      Measurable fun p => (((Finset.univ.filter fun j => Q j p).card : ℕ) : ℝ) := by
    intro Q _ hQ
    have : (fun p => (((Finset.univ.filter fun j => Q j p).card : ℕ) : ℝ))
        = fun p => ∑ j, if Q j p then (1 : ℝ) else 0 := by
      funext p; exact (Finset.sum_boole _ _).symm
    rw [this]
    refine Finset.measurable_sum _ fun j _ => ?_
    have e : (fun p => if Q j p then (1 : ℝ) else 0) = {p | Q j p}.indicator 1 := by
      funext p; by_cases h : Q j p <;> simp [h]
    rw [e]
    exact measurable_one.indicator (hQ j)
  have c1 := c (fun j p => p.2.1 j ∈ A ∧ f (p.2.1 j) < p.1) fun j => (hAj j).inter (hlt j)
  have c2 := c (fun j p => p.2.1 j ∈ A ∧ f (p.2.1 j) = p.1) fun j => (hAj j).inter (heq j)
  have c3 := c (fun j p => p.2.1 j ∈ A) hAj
  have hV : Measurable fun p : ℝ × (Fin B → Y) × ℝ => p.2.2 := measurable_snd.comp measurable_snd
  have h := (c1.add (hV.mul (c2.const_add 1))).div (c3.add_const 1)
  convert h using 2 with p
  unfold pValue hits
  simp only [Finset.filter_filter]
  rfl

lemma measurable_pValue_comp {Ω : Type*} [MeasurableSpace Ω] {A : Set Y} (hA : MeasurableSet A)
    {f : Y → ℝ} (hf : Measurable f) {B : ℕ} {t V : Ω → ℝ} {z : Ω → Fin B → Y} (ht : Measurable t)
    (hz : Measurable z) (hV : Measurable V) :
    Measurable fun ω => pValue (t ω) (hits A (z ω)) (fun j => f (z ω j)) (V ω) := by
  have h := measurable_pValue hA hf B
  have hg : Measurable fun ω => (t ω, (z ω, V ω)) := ht.prodMk (hz.prodMk hV)
  generalize hΦ : (fun p : ℝ × (Fin B → Y) × ℝ =>
    pValue p.1 (hits A p.2.1) (fun j => f (p.2.1 j)) p.2.2) = Φ at h
  have e : (fun ω => pValue (t ω) (hits A (z ω)) (fun j => f (z ω j)) (V ω))
      = fun ω => Φ (t ω, (z ω, V ω)) := by
    funext ω; rw [← hΦ]
  rw [e]
  exact h.comp hg

/-- The probability that the randomized rank of the tilt `t` is at most `α`, when `B` independent
draws from `M` are made and those in `A` are kept. -/
noncomputable def rankProb (M : Measure Y) (A : Set Y) (f : Y → ℝ) (B : ℕ) (α t : ℝ) : ℝ≥0∞ :=
  ((Measure.pi fun _ : Fin B => M).prod unif)
    {z | pValue t (hits A z.1) (fun j => f (z.1 j)) z.2 ≤ α}

/-- For `V ∈ [0,1]` the randomized rank increases with the tilt that is ranked. -/
lemma pValue_mono {ι : Type*} (J : Finset ι) (s : ι → ℝ) {V : ℝ} (hV : V ∈ Icc (0 : ℝ) 1)
    {t t' : ℝ} (h : t ≤ t') : pValue t J s V ≤ pValue t' J s V := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  unfold pValue
  have hN : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
  refine div_le_div_of_nonneg_right ?_ hN.le
  have h1 : (J.filter fun j => s j < t).card + (J.filter fun j => s j = t).card
      ≤ (J.filter fun j => s j < t').card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_union, Finset.mem_filter] at hj ⊢
      rcases hj with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a, b.trans h⟩
      · exact ⟨a, b ▸ h⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact absurd h1 (by rw [h2]; exact lt_irrefl _)
  have h1' : ((J.filter fun j => s j < t).card : ℝ) + ((J.filter fun j => s j = t).card : ℝ)
      ≤ ((J.filter fun j => s j < t').card : ℝ) := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ ((J.filter fun j => s j = t).card : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((J.filter fun j => s j = t').card : ℝ) := Nat.cast_nonneg _
  nlinarith [hV.1, hV.2, mul_nonneg hV.1 h3, mul_nonneg (sub_nonneg.2 hV.2) h2]

lemma rankProb_antitone (M : Measure Y) [IsFiniteMeasure M] (A : Set Y) (f : Y → ℝ) (B : ℕ)
    (α : ℝ) : Antitone (rankProb M A f B α) := by
  intro t t' h
  have hV : ∀ᵐ z ∂((Measure.pi fun _ : Fin B => M).prod unif), z.2 ∈ Icc (0 : ℝ) 1 := by
    have : ∀ᵐ v ∂unif, v ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    exact Measure.quasiMeasurePreserving_snd.ae this
  refine measure_mono_ae ?_
  filter_upwards [hV] with z hz hz'
  exact le_trans (pValue_mono _ _ hz h) hz'

/-- The rank of a draw from `M` conditioned on `A` among the kept draws is exactly uniform. -/
lemma rank_exact (M : Measure Y) [IsProbabilityMeasure M] {A : Set Y} (hA : MeasurableSet A)
    {f : Y → ℝ} (hf : Measurable f) (B : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫⁻ y in A, rankProb M A f B α (f y) ∂M = ENNReal.ofReal α * M A := by
  let G : Y → (Fin B → Y) → ℝ≥0∞ := fun y z =>
    A.indicator 1 y * unif {V | pValue (f y) (hits A z) (fun j => f (z j)) V ≤ α}
  have hS : MeasurableSet {p : ℝ × (Fin B → Y) × ℝ |
      pValue p.1 (hits A p.2.1) (fun j => f (p.2.1 j)) p.2.2 ≤ α} :=
    measurable_pValue hA hf B measurableSet_Iic
  have hG : Measurable (Function.uncurry G) := by
    refine ((measurable_one.indicator hA).comp measurable_fst).mul ?_
    have : MeasurableSet {q : (Y × (Fin B → Y)) × ℝ |
        pValue (f q.1.1) (hits A q.1.2) (fun j => f (q.1.2 j)) q.2 ≤ α} :=
      (show Measurable fun q : (Y × (Fin B → Y)) × ℝ => (f q.1.1, q.1.2, q.2) from
        (hf.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hS
    exact measurable_measure_prodMk_left this
  have e1 : ∫⁻ y in A, rankProb M A f B α (f y) ∂M
      = ∫⁻ p, Function.uncurry G p ∂(M.prod (Measure.pi fun _ : Fin B => M)) := by
    rw [lintegral_prod _ hG.aemeasurable, ← lintegral_indicator hA]
    refine lintegral_congr fun y => ?_
    have : rankProb M A f B α (f y)
        = ∫⁻ z, unif {V | pValue (f y) (hits A z) (fun j => f (z j)) V ≤ α}
            ∂(Measure.pi fun _ : Fin B => M) := by
      unfold rankProb
      rw [Measure.prod_apply]
      · rfl
      · exact (show Measurable fun z : (Fin B → Y) × ℝ => (f y, z.1, z.2) from
          measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hS
    by_cases hy : y ∈ A
    · simp [G, hy, this, Function.uncurry]
    · simp [G, hy, Function.uncurry]
  have e2 : ∀ i : Fin (B + 1),
      ∫⁻ w, G (w i) (fun j => w (i.succAbove j)) ∂(Measure.pi fun _ : Fin (B + 1) => M)
        = ∫⁻ p, Function.uncurry G p ∂(M.prod (Measure.pi fun _ : Fin B => M)) := by
    intro i
    have := (measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => M) i).lintegral_comp hG
    rw [← this]
    rfl
  have e3 : ∀ w : Fin (B + 1) → Y,
      ∑ i, G (w i) (fun j => w (i.succAbove j)) = ENNReal.ofReal α * ∑ i, A.indicator 1 (w i) := by
    intro w
    set J := hits A w with hJ
    have hmem : ∀ i, i ∈ J ↔ w i ∈ A := fun i => by simp [hJ, hits]
    have a1 : ∀ i, G (w i) (fun j => w (i.succAbove j))
        = if i ∈ J then ENNReal.ofReal
            (unif.real {V | pValue (f (w i)) (J.erase i) (fun j => f (w j)) V ≤ α}) else 0 := by
      intro i
      by_cases hi : i ∈ J
      · have hmap : (hits A fun j => w (i.succAbove j)).map (Fin.succAboveEmb i) = J.erase i := by
          ext k
          simp only [Finset.mem_map, Finset.mem_erase, hits, Finset.mem_filter, Finset.mem_univ,
            true_and, hmem, Fin.coe_succAboveEmb]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Fin.succAbove_ne i j, hj⟩
          · rintro ⟨hk, hk'⟩
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
            exact ⟨j, hk', rfl⟩
        rw [if_pos hi]
        have hset : {V | pValue (f (w i)) (hits A fun j => w (i.succAbove j))
              (fun j => f (w (i.succAbove j))) V ≤ α}
            = {V | pValue (f (w i)) (J.erase i) (fun j => f (w j)) V ≤ α} := by
          ext V
          rw [mem_ofPred_eq, mem_ofPred_eq, ← hmap, pValue_map]
          rfl
        simp only [G, indicator_of_mem ((hmem i).1 hi), Pi.one_apply, one_mul]
        rw [hset, ofReal_measureReal]
      · rw [if_neg hi]
        simp [G, indicator_of_notMem (mt (hmem i).2 hi)]
    rw [Finset.sum_congr rfl fun i _ => a1 i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun i _ => measureReal_nonneg,
      sum_rank J (fun j => f (w j)) h0 h1, ENNReal.ofReal_mul h0]
    congr 1
    have : ∀ i, A.indicator (1 : Y → ℝ≥0∞) (w i) = if i ∈ J then 1 else 0 := by
      intro i
      by_cases hi : w i ∈ A <;> simp [hmem, hi]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    simp
  have e4 : ((B : ℝ≥0∞) + 1) * ∫⁻ y in A, rankProb M A f B α (f y) ∂M
      = ((B : ℝ≥0∞) + 1) * (ENNReal.ofReal α * M A) := by
    have hGi : ∀ i : Fin (B + 1), Measurable fun w : Fin (B + 1) → Y =>
        G (w i) (fun j => w (i.succAbove j)) := fun i =>
      show Measurable fun w : Fin (B + 1) → Y =>
          Function.uncurry G (w i, fun j => w (i.succAbove j)) from
        hG.comp ((measurable_pi_apply i).prodMk
          (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)))
    have hIi : ∀ i : Fin (B + 1), Measurable fun w : Fin (B + 1) → Y =>
        A.indicator (1 : Y → ℝ≥0∞) (w i) := fun i =>
      (measurable_one.indicator hA).comp (measurable_pi_apply i)
    have l : ∫⁻ w, ∑ i, G (w i) (fun j => w (i.succAbove j))
        ∂(Measure.pi fun _ : Fin (B + 1) => M)
        = ((B : ℝ≥0∞) + 1) * ∫⁻ y in A, rankProb M A f B α (f y) ∂M := by
      rw [lintegral_finsetSum _ fun i _ => hGi i, Finset.sum_congr rfl fun i _ => e2 i, ← e1]
      simp
    have r : ∫⁻ w, ∑ i, G (w i) (fun j => w (i.succAbove j))
        ∂(Measure.pi fun _ : Fin (B + 1) => M)
        = ((B : ℝ≥0∞) + 1) * (ENNReal.ofReal α * M A) := by
      rw [lintegral_congr e3, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hIi i),
        lintegral_finsetSum _ fun i _ => hIi i]
      have : ∀ i : Fin (B + 1), ∫⁻ w, A.indicator (1 : Y → ℝ≥0∞) (w i)
          ∂(Measure.pi fun _ : Fin (B + 1) => M) = M A := by
        intro i
        rw [(measurePreserving_eval (fun _ : Fin (B + 1) => M) i).lintegral_comp
          (measurable_one.indicator hA), lintegral_indicator_one hA]
      rw [Finset.sum_congr rfl fun i _ => this i]
      simp
      ring
    rw [← l, r]
  exact (ENNReal.mul_right_inj (by simp) (by finiteness)).1 e4

end

end PriceOfDiscovery
