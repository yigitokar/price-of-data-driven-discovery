import PriceOfDiscovery.Protocol

/-!
# Definitions for Theorem 4(d): the tilt, the null next to `P`, and the power
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfDiscovery

/-- The law `g(λ)dλ` of the tilt, `g(λ) = ℓ⁻¹ ḡ(λ/ℓ)`. -/
noncomputable def scaledTilt (gbar : ℝ → ℝ) (ℓ : ℝ) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (ℓ⁻¹ * gbar (t / ℓ))

/-- The null `P₀` next to `P`: the law with `dP₀/dP ∝ 1 - μ X / E_P X²`, `μ = E_P X`. -/
noncomputable def nullNextTo {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) (x : 𝒵 → ℝ) :
    Measure 𝒵 :=
  normalize (P.withDensity fun z =>
    ENNReal.ofReal (1 - (∫ z, x z ∂P) * x z / ∫ z, x z ^ 2 ∂P))

/-- `E_P[φ | A]`: the power of the ideal test given that the agent names `q`. -/
noncomputable def Design.power {𝒵 𝒰 𝒬 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    (D : Design 𝒵 𝒰 𝒬) (P : Measure 𝒵) (q : 𝒬) (α : ℝ) : ℝ :=
  ∫ ω, D.idealTest q α (D.thePool ω) (D.trueDraw ω) ∂(D.stage1Law P)[|D.named q]

end PriceOfDiscovery
