-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem controlled.mul (hf : controlled f) (hg : controlled g) :
    controlled (fun n => f n * g n) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B + C, ?_⟩
  intro n
  obtain ⟨hf₀, hf₁⟩ := hB n
  obtain ⟨hg₀, hg₁⟩ := hC n
  refine ⟨mul_nonneg hf₀ hg₀, ?_⟩
  calc
    f n * g n ≤ cost B n * cost C n :=
      mul_le_mul hf₁ hg₁ hg₀ (hf₀.trans hf₁)
    _ = cost (B + C) n := by
      unfold cost
      rw [Nat.add_mul, pow_add]

end Joint.Dyadic

end TwistBand
