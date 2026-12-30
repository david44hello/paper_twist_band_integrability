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

private lemma interior_budget_pow {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {a b c : ℕ} (h : c + a ≤ b) :
    (s⁻¹)^a * s^b ≤ s^c := by
  rw [inv_pow, mul_comm ((s^a)⁻¹) (s^b), ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos hs a), ← pow_add]
  exact pow_le_pow_of_le_one hs.le hs1 h

theorem interior_budget {B : ℕ} (hb : 0 < B) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (j : ℕ) :
    loss s B j * goal s B j ≤ s*(1/2:ℝ)^j ∧
    loss s B j * (goal s B j)^2 ≤ goal s B (j+1) ∧ goal s B j ≤ s*(1/2:ℝ)^j := by
  have hs1 : s ≤ 1 := hs'.trans (by norm_num)
  have hgeom : s^(j+1) ≤ s*(1/2:ℝ)^j := by
    rw [pow_succ, mul_comm (s^j) s]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs' j) hs.le
  have hB : j+1 ≤ B*(j+1) := by
    simpa only [one_mul] using
      Nat.mul_le_mul_right (j+1) (show 1 ≤ B from hb)
  have hlin : j+1 + B*(j+1) ≤ B*(j+4)^2 := by
    calc
      j+1 + B*(j+1) ≤ B*(j+1) + B*(j+1) :=
        Nat.add_le_add hB (le_refl _)
      _ ≤ B*(j+1) + B*(j+1) + B*(j^2 + 6*j + 14) :=
        Nat.le_add_right _ _
      _ = B*(j+4)^2 := by ring
  have hquad : B*(j+1+4)^2 + B*(j+1) ≤ B*(j+4)^2 * 2 := by
    calc
      B*(j+1+4)^2 + B*(j+1) ≤
          B*(j+1+4)^2 + B*(j+1) + B*(j^2 + 5*j + 6) :=
        Nat.le_add_right _ _
      _ = B*(j+4)^2 * 2 := by ring
  have hgoal : j+1 ≤ B*(j+4)^2 :=
    (Nat.le_add_right (j+1) (B*(j+1))).trans hlin
  unfold loss goal
  refine ⟨(interior_budget_pow hs hs1 hlin).trans hgeom, ?_, ?_⟩
  · rw [← pow_mul s (B*(j+4)^2) 2]
    exact interior_budget_pow hs hs1 hquad
  · exact (pow_le_pow_of_le_one hs.le hs1 hgoal).trans hgeom

end Joint

end TwistBand
