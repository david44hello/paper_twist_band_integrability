-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem dominate (hf : controlled f) (N : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n, B ≤ n → N ≤ n ∧ f n ≤ cost B n := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b + N + 1, by omega, ?_⟩
  intro n hn
  refine ⟨by omega, (hb n).2.trans ?_⟩
  unfold cost
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_right (n + 1) (by omega)

end Joint.Dyadic

end TwistBand
