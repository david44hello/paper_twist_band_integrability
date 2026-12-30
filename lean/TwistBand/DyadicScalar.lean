-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem scalar {c : ℝ} (hc : 0 ≤ c) : controlled (fun _ => c) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k, ?_⟩
  intro m
  refine ⟨hc, hk.le.trans ?_⟩
  unfold cost
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Joint.Dyadic

end TwistBand
