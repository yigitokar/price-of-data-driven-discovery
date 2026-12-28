import PriceOfDiscovery.PowerGain

/-!
# Theorem 4(d) of the paper

The definitions of the tilt law, of `P₀` and of the power are in `Definitions4.lean`.  The bounds
`X ∈ [-1,1]` and `0 < ℓ ≤ 1` are part of `Design`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

universe u v w

namespace PriceOfDiscovery

/-- **Theorem 4(d), uniform version.**  The gain `ε` depends only on the constants: upper and lower
bounds for `m/√N` and `μ√N`, lower bounds for `ℓ` and `E_P X²`, the bound `K` of the density, `α` and
`ρ`.  It holds for all large `N` at once for all densities, designs, laws and agents within these
bounds. -/
theorem theorem4d_uniform {K : ℝ} (hK : 0 < K)
    {α ρ m₁ m₂ ℓ₁ v h₁ h₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hℓ₁ : 0 < ℓ₁) (hv : 0 < v) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ gbar : ℝ → ℝ, (∀ u, gbar u ≤ K) →
      ∀ (𝒵 : Type u) [MeasurableSpace 𝒵] (𝒰 : Type v) [MeasurableSpace 𝒰] (𝒬 : Type w) [Countable 𝒬]
        (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) [IsProbabilityMeasure P] (q : 𝒬),
        D.n + D.m = N → m₁ * √N ≤ D.m → D.m ≤ m₂ * √N → ℓ₁ ≤ D.ℓ →
        D.tiltLaw = scaledTilt gbar D.ℓ → v ≤ ∫ z, D.score q z ^ 2 ∂P →
        h₁ ≤ (∫ z, D.score q z ∂P) * √N → (∫ z, D.score q z ∂P) * √N ≤ h₂ →
        ρ ≤ (D.stage1Law (nullNextTo P (D.score q))).real (D.named q) →
        α + ε ≤ D.power P q α := by
  -- the constants
  set c₀ := √(8 / ρ) with hc₀
  have hc₀0 : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
  set b := 2 * m₂ * (2 * c₀ + 4 * m₂) with hb
  set w₁ := m₁ * (ℓ₁ / 2) / 2 * h₁ with hw₁
  set w₂ := m₂ * h₂ with hw₂
  set w₃ := 2 * (h₂ ^ 2 / v) with hw₃
  have hmin : 0 < min α (1 - α) := lt_min hα0 (by linarith)
  refine ⟨min α (1 - α) * (w₁ * Real.exp (-(3 * w₂))) * (ρ / 4) / (8 * (Real.exp b * K))
        * ((ρ / 2) ^ 2 * Real.exp (-w₃)), by positivity, ?_⟩
  -- `√N` is eventually larger than finitely many constants
  have hsq : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsq.eventually_ge_atTop 1, hsq.eventually_ge_atTop (2 * (c₀ + 4 * m₂)),
    hsq.eventually_ge_atTop (2 * h₂), hsq.eventually_gt_atTop (h₂ / v),
    hsq.eventually_ge_atTop (2 * (h₂ ^ 2 / v)),
    hsq.eventually_ge_atTop (4 * 8 / (m₁ * (ℓ₁ / 2) ^ 2 * ρ))] with N hN1 hN2 hN3 hN4 hN5 hN6
  intro gbar hgK 𝒵 _ 𝒰 _ 𝒬 _ D P _ q hnm hmL hmU hℓL hG hvL hhL hhU hρ
  set u := √(N : ℝ) with hu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hN1
  have huu : u * u = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  set μ := ∫ z, D.score q z ∂P with hμ
  set β := ∫ z, D.score q z ^ 2 ∂P with hβ
  have hnm' : (D.n : ℝ) + D.m = u * u := by rw [huu, ← hnm]; push_cast; ring
  have hl := D.ℓ_pos
  have hl1 := D.ℓ_le_one
  have hmR : (0 : ℝ) < D.m := lt_of_lt_of_le (by positivity) hmL
  have hm0 : 0 < D.m := by exact_mod_cast hmR
  have hμ0 : 0 < μ := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hu0.le
    linarith
  have hμle : μ ≤ h₂ / u := by rw [le_div_iff₀ hu0]; exact hhU
  have hβ0 : 0 < β := lt_of_lt_of_le hv hvL
  have hp : ℓ₁ / 2 ≤ D.ℓ / (1 + D.ℓ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hμsq : μ ^ 2 / β ≤ h₂ ^ 2 / v / (u * u) := by
    calc μ ^ 2 / β ≤ (h₂ / u) ^ 2 / v :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hμ0.le hμle 2) hv hvL
      _ = _ := by field_simp
  have hhv : 0 < h₂ ^ 2 / v := by positivity
  have hden : u * u / 2 ≤ (D.n : ℝ) - c₀ * u - 3 * D.m := by nlinarith
  refine D.power_gain P q hK hgK hG hα0 hα1 hρ0 hm0 (c := c₀ * u) (b := b) (w₁ := w₁) (w₂ := w₂)
    (w₃ := w₃) (by positivity) hμ0 ?_ ?_ ?_ ?_ ?_ (by positivity) ?_ ?_ ?_ ?_ hρ
  · refine hμle.trans ?_
    rw [div_le_div_iff₀ hu0 (by norm_num)]; linarith
  · refine lt_of_le_of_lt hμle (lt_of_lt_of_le ?_ hvL)
    rw [div_lt_iff₀ hu0]
    rw [div_lt_iff₀ hv] at hN4
    linarith
  · refine hμsq.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · exact lt_of_lt_of_le (by positivity) hden
  · calc (D.m : ℝ) * ((2 * (c₀ * u) + 4 * D.m) / (D.n - c₀ * u - 3 * D.m))
        ≤ (m₂ * u) * ((2 * (c₀ * u) + 4 * (m₂ * u)) / (u * u / 2)) := by
          refine mul_le_mul hmU ?_ (div_nonneg (by positivity) (le_trans (by positivity) hden))
            (by positivity)
          exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden
      _ = b := by rw [hb]; field_simp
  · calc w₁ = m₁ * u * (ℓ₁ / 2) / 2 * (h₁ / u) := by rw [hw₁]; field_simp
      _ ≤ D.m * (D.ℓ / (1 + D.ℓ)) / 2 * μ := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact div_le_div_of_nonneg_right (mul_le_mul hmL hp (by positivity) hmR.le) (by norm_num)
          · rw [div_le_iff₀ hu0]; exact hhL
  · calc (D.m : ℝ) * μ ≤ (m₂ * u) * (h₂ / u) := mul_le_mul hmU hμle hμ0.le (by positivity)
      _ = w₂ := by rw [hw₂]; field_simp
  · rw [hnm, ← huu]
    calc u * u * (2 * (μ ^ 2 / β)) ≤ u * u * (2 * (h₂ ^ 2 / v / (u * u))) := by gcongr
      _ = w₃ := by rw [hw₃]; field_simp
  · have h1 : (D.n : ℝ) / (c₀ * u) ^ 2 ≤ ρ / 8 := by
      have : c₀ ^ 2 = 8 / ρ := Real.sq_sqrt (by positivity)
      rw [mul_pow, this, div_le_iff₀ (by positivity)]
      have : (D.n : ℝ) ≤ u * u := by linarith
      calc (D.n : ℝ) ≤ u * u := this
        _ = ρ / 8 * (8 / ρ * u ^ 2) := by field_simp
    have h2 : 4 / (D.m * (D.ℓ / (1 + D.ℓ)) ^ 2) ≤ ρ / 8 := by
      have h3 : m₁ * u * (ℓ₁ / 2) ^ 2 ≤ D.m * (D.ℓ / (1 + D.ℓ)) ^ 2 :=
        mul_le_mul hmL (pow_le_pow_left₀ (by positivity) hp 2) (by positivity) hmR.le
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) h3).trans ?_
      rw [div_le_iff₀ (by positivity)] at hN6
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- **Theorem 4(d).**  Along any sequence with `m/√N → C`, `ℓ → ℓ₀`, `E_P X² → s²` and
`μ = h_N s/√N`, `h_N → h > 0`, there are `ε > 0` and `N₀` such that for every `N ≥ N₀` and every
agent that names the question with probability at least `ρ` under `P₀`, the ideal test rejects with
probability at least `α + ε`, given that the question was named. -/
theorem theorem4d {𝒵 : ℕ → Type u} [∀ N, MeasurableSpace (𝒵 N)]
    -- the shape of the density of the tilt: a bounded density on `[-1,1]`
    {gbar : ℝ → ℝ} (hg : Measurable gbar) (hg0 : ∀ u, 0 ≤ gbar u) {K : ℝ} (hgK : ∀ u, gbar u ≤ K)
    (hgs : ∀ u, u ∉ Icc (-1 : ℝ) 1 → gbar u = 0) (hg1 : ∫ u, gbar u = 1)
    -- the constants
    {α ρ C ℓ₀ s h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 < C)
    (hℓ₀ : 0 < ℓ₀) (hs0 : 0 < s) (hh0 : 0 < h)
    -- the sequences: number of secret rows, range of the tilt, law of the rows, score
    (m : ℕ → ℕ) (ℓ : ℕ → ℝ) (P : ∀ N, Measure (𝒵 N)) [∀ N, IsProbabilityMeasure (P N)]
    (X : ∀ N, 𝒵 N → ℝ)
    (hm : Tendsto (fun N : ℕ => (m N : ℝ) / √N) atTop (𝓝 C)) (hℓ : Tendsto ℓ atTop (𝓝 ℓ₀))
    (hs : Tendsto (fun N => ∫ z, X N z ^ 2 ∂P N) atTop (𝓝 (s ^ 2)))
    (hh : Tendsto (fun N : ℕ => (∫ z, X N z ∂P N) * √N / s) atTop (𝓝 h)) :
    ∃ ε > 0, ∀ᶠ N in atTop,
      -- every design with these parameters: any seed space, any countable list of questions, any
      -- agent
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (𝒬 : Type w) [Countable 𝒬] (D : Design (𝒵 N) 𝒰 𝒬) (q : 𝒬),
        D.n + D.m = N → D.m = m N → D.ℓ = ℓ N → D.tiltLaw = scaledTilt gbar (ℓ N) →
        D.score q = X N →
        ρ ≤ (D.stage1Law (nullNextTo (P N) (X N))).real (D.named q) →
        α + ε ≤ D.power (P N) q α := by
  have hK : 0 < K := by
    by_contra hle
    have h0 : ∀ u, gbar u = 0 := fun u => le_antisymm ((hgK u).trans (not_lt.1 hle)) (hg0 u)
    simp [h0] at hg1
  obtain ⟨ε, hε, hev⟩ := theorem4d_uniform.{u, v, w} hK hα0 hα1 hρ0 (m₁ := C / 2) (m₂ := 2 * C)
    (ℓ₁ := ℓ₀ / 2) (v := s ^ 2 / 2) (h₁ := h / 2 * s) (h₂ := 2 * h * s) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨ε, hε, ?_⟩
  have hs2 : 0 < s ^ 2 := by positivity
  filter_upwards [hev, eventually_gt_atTop 0, hm.eventually (lt_mem_nhds (half_lt_self hC)),
    hm.eventually (gt_mem_nhds (by linarith : C < 2 * C)),
    hℓ.eventually (lt_mem_nhds (half_lt_self hℓ₀)), hs.eventually (lt_mem_nhds (half_lt_self hs2)),
    hh.eventually (lt_mem_nhds (half_lt_self hh0)),
    hh.eventually (gt_mem_nhds (by linarith : h < 2 * h))] with N hN hN0 h1 h2 h3 h4 h5 h6
  intro 𝒰 _ 𝒬 _ D q hnm hDm hDℓ hDt hDs hρ
  have hu : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN0)
  rw [lt_div_iff₀ hu] at h1
  rw [div_lt_iff₀ hu] at h2
  rw [lt_div_iff₀ hs0] at h5
  rw [div_lt_iff₀ hs0] at h6
  have hr := hN gbar hgK (𝒵 N) 𝒰 𝒬 D (P N) q hnm
  rw [hDs] at hr
  exact hr (by rw [hDm]; exact h1.le) (by rw [hDm]; exact h2.le) (by rw [hDℓ]; exact h3.le)
    (by rw [hDℓ]; exact hDt) h4.le h5.le h6.le hρ

end PriceOfDiscovery
