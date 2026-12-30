-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem parameters : controlled (fun n => (count n:ℝ)) ∧
    controlled (fun n => (mesh n)⁻¹) := by
  constructor
  · refine ⟨2, ?_⟩
    intro n
    change 0 ≤ (count n : ℝ) ∧ (count n : ℝ) ≤ cost 2 n
    constructor
    · exact Nat.cast_nonneg _
    · unfold count cost
      rw [Nat.cast_pow, pow_mul (2 : ℝ) 2 (n + 1)]
      norm_num
  · refine ⟨14, ?_⟩
    intro n
    change 0 ≤ (mesh n)⁻¹ ∧ (mesh n)⁻¹ ≤ cost 14 n
    have hmesh : (mesh n)⁻¹ = (2 : ℝ) ^ (n + 14) := by
      rw [mesh, div_pow, one_pow, pow_add]
      field_simp <;> ring
    rw [hmesh]
    constructor
    · positivity
    · unfold cost
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : n + 14 ≤ 14 * (n + 1))

end Joint.Dyadic

end TwistBand
