-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem poly_flip {N : ℕ} (a : ℤ → ℂ) (y : ℂ) :
    polynomial N a (-y) = polynomial N (fun n => a (-n)) y := by
  have hneg : ∀ k : ℤ, k ∈ support N → -k ∈ support N := by
    intro k hk
    simp only [support, Finset.mem_erase, Finset.mem_Icc] at hk ⊢
    omega
  unfold polynomial
  refine Finset.sum_bij (fun k _ => -k) hneg ?_ ?_ ?_
  · intro i _ j _ hij
    change -i = -j at hij
    omega
  · intro k hk
    exact ⟨-k, hneg k hk, neg_neg k⟩
  · intro k _
    simp only [neg_neg, wave, Int.cast_neg, Complex.ofReal_neg, mul_neg, neg_mul]

end Testing

end TwistBand
