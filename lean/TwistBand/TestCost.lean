-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem compare_cost (hK : 1 ≤ K) (hQ : 0 < Q) (hη : 0 < η) (he : η ≤ 1) (hb : 0 ≤ b) :
    ((16*K+1:ℝ)*(2*K+1))*(4*Q/η*b)^2 +
    (16*K+1:ℝ)*(64*Q/((K:ℝ)⁻¹))^2*(2*b)^2 ≤ (penalty K Q η*b)^2 := by
  have hηsq : η ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_right hη.le he).trans he
  have hscale : (2*b)^2 ≤ (2*b/η)^2 := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hη 2)).2
      (mul_le_of_le_one_right (sq_nonneg _) hηsq)
  calc
    _ ≤ ((16*K+1:ℝ)*(2*K+1))*(4*Q/η*b)^2 +
        (16*K+1:ℝ)*(64*Q/((K:ℝ)⁻¹))^2*(2*b/η)^2 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hscale (by positivity))
    _ ≤ (penalty K Q η*b)^2 := by
      unfold penalty
      simp only [div_eq_mul_inv, inv_inv]
      rw [← sub_nonneg]
      ring_nf
      positivity

end Testing

end TwistBand
