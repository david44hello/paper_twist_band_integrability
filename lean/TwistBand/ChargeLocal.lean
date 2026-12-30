-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem local_facts (hM : 1 ≤ M) (hl : 1 ≤ l) (K : ℕ) :
    1 ≤ node M l ∧ 1 ≤ localK M l K ∧
    2*(node M l*l^3+2*(K:ℝ)*node M l*l^3*2) ≤ localK M l K ∧
    2*(K:ℝ)*node M l*l^3 ≤ localK M l K := by
  have hl3 : 1 ≤ l^3 := by
    apply one_le_pow₀
    exact hl
  have hS : 1 ≤ 10000*l^3 := by
    linarith only [hl3]
  have hP : 1 ≤ node M l :=
    (Node.choose_nodes hM (show (1 : ℝ) ≤ 2 by norm_num) hS).1
  have hprod : 1 ≤ node M l*l^3 := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ node M l*l^3 :=
        mul_le_mul hP hl3 zero_le_one (zero_le_one.trans hP)
  have hKprod : 0 ≤ (K : ℝ) * (node M l*l^3) :=
    mul_nonneg (by positivity) (zero_le_one.trans hprod)
  refine ⟨hP, ?_, ?_, ?_⟩ <;>
    unfold localK <;>
    linarith only [hprod, hKprod]

end Joint.Charges

end TwistBand
