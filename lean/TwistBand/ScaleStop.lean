-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders
public import TwistBand.JointClose
public import TwistBand.JointRestrict

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem scale_end {s : ℝ} (hs : 0 < s) (m k : ℕ) :
    ∃ l : ℕ, k ≤ l ∧ tol l ≤ s^(m+2) ∧
      ∀ j : ℕ, k ≤ j → j < l → s^(m+2) < tol j := by
  classical
  have hex : ∃ n : ℕ, k ≤ n ∧ tol n ≤ s^(m+2) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hs (m+2))
      (show (1/2 : ℝ) < 1 by norm_num)
    refine ⟨k+n+1, by omega, ?_⟩
    unfold tol
    refine le_trans ?_ hn.le
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    rw [sq, mul_add, mul_one]
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hkj hjl
  exact lt_of_not_ge (fun h => Nat.find_min hex hjl ⟨hkj, h⟩)

end Joint

end TwistBand
