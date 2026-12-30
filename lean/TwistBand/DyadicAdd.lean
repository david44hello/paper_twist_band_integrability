-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}
theorem controlled.add (hf : controlled f) (hg : controlled g) :
    controlled (fun n => f n + g n) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B + C + 1, ?_⟩
  intro n
  refine ⟨add_nonneg (hB n).1 (hC n).1, ?_⟩
  have hmono : ∀ k : ℕ, k ≤ B + C → cost k n ≤ cost (B + C) n := by
    intro k hk
    unfold cost
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.mul_le_mul_right (n + 1) hk)
  calc
    f n + g n ≤ cost (B + C) n + cost (B + C) n :=
      add_le_add ((hB n).2.trans (hmono B (by omega)))
        ((hC n).2.trans (hmono C (by omega)))
    _ = (2 : ℝ) ^ ((B + C) * (n + 1) + 1) := by
      unfold cost
      rw [pow_succ, mul_two]
    _ ≤ cost (B + C + 1) n := by
      unfold cost
      apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [Nat.add_mul (B + C) 1 (n + 1), Nat.one_mul]
      omega

end Joint.Dyadic

end TwistBand
