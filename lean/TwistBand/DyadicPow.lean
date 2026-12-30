-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem controlled.pow (hf : controlled f) (p : ℕ) : controlled (fun n => f n ^ p) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨B * p, ?_⟩
  intro n
  obtain ⟨hn, hle⟩ := hB n
  refine ⟨pow_nonneg hn p, ?_⟩
  calc
    f n ^ p ≤ cost B n ^ p := pow_le_pow_left₀ hn hle p
    _ = cost (B * p) n := by
      unfold cost
      rw [← pow_mul, mul_right_comm B (n + 1) p]

end Joint.Dyadic

end TwistBand
