import Mathlib

/-!
# Two-sided bound for elementary symmetric polynomials

For `0 ≤ aᵢ ≤ 2` with sum `A`: `(A - 2d)₊ ^ d ≤ d! e_d(a) ≤ A ^ d`.  When `d` is of the order of the
square root of the number of terms, the two bounds differ by a bounded factor.  In the proof of
Theorem 4(d) this replaces the local limit theorem (Lemma A1) that the paper uses.
-/

open Finset

namespace PriceOfDiscovery

variable {ι : Type*}

/-- `e_d(a) = ∑_{|A| = d} ∏_{i ∈ A} aᵢ` over the subsets of `s`. -/
def esym (s : Finset ι) (d : ℕ) (a : ι → ℝ) : ℝ := ∑ A ∈ s.powersetCard d, ∏ i ∈ A, a i

lemma esym_zero (s : Finset ι) (a : ι → ℝ) : esym s 0 a = 1 := by simp [esym]

lemma esym_empty_succ (d : ℕ) (a : ι → ℝ) : esym (∅ : Finset ι) (d + 1) a = 0 := by
  unfold esym
  rw [powersetCard_eq_empty.2 (by simp), sum_empty]

lemma esym_insert [DecidableEq ι] {x : ι} {s : Finset ι} (hx : x ∉ s) (d : ℕ) (a : ι → ℝ) :
    esym (insert x s) (d + 1) a = esym s (d + 1) a + a x * esym s d a := by
  unfold esym
  rw [powersetCard_succ_insert hx, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert fun h => hx ((mem_powersetCard.1 hA).1 h)]
  · intro A hA B hB h
    have hA' : x ∉ A := fun h' => hx ((mem_powersetCard.1 (mem_coe.1 hA)).1 h')
    have hB' : x ∉ B := fun h' => hx ((mem_powersetCard.1 (mem_coe.1 hB)).1 h')
    have := congrArg (fun C => C.erase x) h
    simpa [erase_insert hA', erase_insert hB'] using this
  · rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, _, rfl⟩ := mem_image.1 hA'
    exact hx ((mem_powersetCard.1 hA).1 (mem_insert_self x B))

lemma pow_add_ge {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (d : ℕ) :
    A ^ (d + 1) + (d + 1) * a * A ^ d ≤ (A + a) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 0 ≤ (d + 1) * a ^ 2 * A ^ d := by positivity
    calc A ^ (d + 1 + 1) + ((d + 1 : ℕ) + 1) * a * A ^ (d + 1)
        ≤ (A + a) * (A ^ (d + 1) + (d + 1) * a * A ^ d) := by
          push_cast
          ring_nf at h1 ⊢
          nlinarith [h1]
      _ ≤ (A + a) * (A + a) ^ (d + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (A + a) ^ (d + 1 + 1) := by ring

lemma pow_le_add {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (d : ℕ) :
    z ^ (d + 1) ≤ y ^ (d + 1) + (d + 1) * (z - y) * z ^ d := by
  have hz : 0 ≤ z := hy.trans hyz
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : y ^ (d + 1) ≤ z ^ (d + 1) := pow_le_pow_left₀ hy hyz _
    calc z ^ (d + 1 + 1) = z * z ^ (d + 1) := by ring
      _ ≤ z * (y ^ (d + 1) + (d + 1) * (z - y) * z ^ d) := mul_le_mul_of_nonneg_left ih hz
      _ = y ^ (d + 1 + 1) + (z - y) * y ^ (d + 1) + (d + 1) * (z - y) * z ^ (d + 1) := by ring
      _ ≤ y ^ (d + 1 + 1) + (z - y) * z ^ (d + 1) + (d + 1) * (z - y) * z ^ (d + 1) := by
          have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hyz)
          linarith
      _ = y ^ (d + 1 + 1) + ((d + 1 : ℕ) + 1) * (z - y) * z ^ (d + 1) := by push_cast; ring

/-- `d! e_d(a) ≤ (∑ aᵢ)^d`. -/
lemma esym_le (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (d : ℕ) :
    (d.factorial : ℝ) * esym s d a ≤ (∑ i ∈ s, a i) ^ d := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => cases d <;> simp [esym_zero, esym_empty_succ]
  | insert x s hx ih =>
    cases d with
    | zero => simp [esym_zero]
    | succ d =>
      have hA : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i _ => ha i
      rw [esym_insert hx, sum_insert hx, add_comm (a x)]
      refine le_trans ?_ (pow_add_ge hA (ha x) d)
      have h1 := ih (d + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih d) (mul_nonneg (by positivity : (0:ℝ) ≤ d + 1) (ha x))
      calc ((d + 1).factorial : ℝ) * (esym s (d + 1) a + a x * esym s d a)
          = ((d + 1).factorial : ℝ) * esym s (d + 1) a
            + (d + 1) * a x * ((d.factorial : ℝ) * esym s d a) := by
              rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ _ := add_le_add h1 h2

/-- `(∑ aᵢ - 2d)₊^d ≤ d! e_d(a)` if all `aᵢ ≤ 2`. -/
lemma le_esym (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha2 : ∀ i, a i ≤ 2) (d : ℕ) :
    (max (∑ i ∈ s, a i - 2 * d) 0) ^ d ≤ (d.factorial : ℝ) * esym s d a := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => simp [esym_zero]
    | succ d =>
      rw [esym_empty_succ, sum_empty, max_eq_right (by push_cast; nlinarith [d.cast_nonneg (α := ℝ)])]
      simp
  | insert x s hx ih =>
    cases d with
    | zero => simp [esym_zero]
    | succ d =>
      rw [esym_insert hx, sum_insert hx]
      set A := ∑ i ∈ s, a i
      have hax := ha x
      have hax2 := ha2 x
      set y := max (A - 2 * ((d + 1 : ℕ) : ℝ)) 0 with hy
      set z := max (a x + A - 2 * ((d + 1 : ℕ) : ℝ)) 0 with hz
      have hy0 : 0 ≤ y := le_max_right _ _
      have hyz : y ≤ z := max_le_max (by linarith) le_rfl
      have hzw : z ≤ max (A - 2 * (d : ℝ)) 0 := max_le_max (by push_cast; linarith) le_rfl
      have hzy : z - y ≤ a x := by
        rw [hz, hy]
        rcases le_total (a x + A - 2 * ((d + 1 : ℕ) : ℝ)) 0 with h | h
        · rw [max_eq_right h]; linarith [le_max_right (A - 2 * ((d + 1 : ℕ) : ℝ)) 0]
        · rw [max_eq_left h]; linarith [le_max_left (A - 2 * ((d + 1 : ℕ) : ℝ)) 0]
      have hz0 : 0 ≤ z := hy0.trans hyz
      have h1 := ih (d + 1)
      have h2 := ih d
      calc z ^ (d + 1) ≤ y ^ (d + 1) + (d + 1) * (z - y) * z ^ d := pow_le_add hy0 hyz d
        _ ≤ y ^ (d + 1) + (d + 1) * a x * (max (A - 2 * (d : ℝ)) 0) ^ d := by
            have h3 : z ^ d ≤ (max (A - 2 * (d : ℝ)) 0) ^ d := pow_le_pow_left₀ hz0 hzw d
            have h4 : ((d : ℝ) + 1) * (z - y) ≤ (d + 1) * a x :=
              mul_le_mul_of_nonneg_left hzy (by positivity)
            have := mul_le_mul h4 h3 (pow_nonneg hz0 d) (by positivity)
            linarith
        _ ≤ ((d + 1).factorial : ℝ) * esym s (d + 1) a
            + (d + 1) * a x * ((d.factorial : ℝ) * esym s d a) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = ((d + 1).factorial : ℝ) * (esym s (d + 1) a + a x * esym s d a) := by
            rw [Nat.factorial_succ]; push_cast; ring

/-- Two vectors with entries in `[0,2]` and sums within `T` of `k` have elementary symmetric
polynomials that differ by a bounded factor. -/
lemma esym_ratio (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hb2 : ∀ i, b i ≤ 2) (d : ℕ) {k T : ℝ} (hT : 0 ≤ T) (hA : ∑ i ∈ s, a i ≤ k + T)
    (hB : k - T ≤ ∑ i ∈ s, b i) (hk : 0 < k - T - 2 * d) :
    esym s d a ≤ Real.exp (d * ((2 * T + 2 * d) / (k - T - 2 * d))) * esym s d b := by
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have h1 := esym_le s a ha d
  have h2 := le_esym s b hb hb2 d
  have hA0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i _ => ha i
  have h3 : (k - T - 2 * d) ^ d ≤ (d.factorial : ℝ) * esym s d b :=
    le_trans (pow_le_pow_left₀ hk.le (le_trans (by linarith) (le_max_left _ _)) d) h2
  have h4 : (k + T) ^ d ≤ Real.exp (d * ((2 * T + 2 * d) / (k - T - 2 * d)))
      * (k - T - 2 * d) ^ d := by
    rw [Real.exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ (hA0.trans hA) ?_ d
    have := Real.add_one_le_exp ((2 * T + 2 * d) / (k - T - 2 * d))
    calc k + T = ((2 * T + 2 * d) / (k - T - 2 * d) + 1) * (k - T - 2 * d) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hk.le
  have h5 : (d.factorial : ℝ) * esym s d a
      ≤ (d.factorial : ℝ) * (Real.exp (d * ((2 * T + 2 * d) / (k - T - 2 * d))) * esym s d b) := by
    calc (d.factorial : ℝ) * esym s d a ≤ (k + T) ^ d :=
          h1.trans (pow_le_pow_left₀ hA0 hA d)
      _ ≤ _ := h4
      _ ≤ Real.exp (d * ((2 * T + 2 * d) / (k - T - 2 * d))) * ((d.factorial : ℝ) * esym s d b) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 hf

end PriceOfDiscovery
