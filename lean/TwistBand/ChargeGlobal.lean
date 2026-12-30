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
theorem global_facts (hh : 0 ≤ h) (hB : 0 ≤ B) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : k = globalK h B i j) :
    1 ≤ k ∧ h*B ≤ k ∧ i ≤ k ∧ j ≤ k ∧ 2*(B+j) ≤ k := by
  unfold globalK at hk
  have hhB : 0 ≤ h * B := mul_nonneg hh hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Joint.Charges

end TwistBand
