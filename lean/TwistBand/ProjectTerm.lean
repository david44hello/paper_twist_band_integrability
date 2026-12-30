-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem retained_mode {n : ℤ} (hn : n ∈ support (K*Q)) :
    retained K Q n ∧ -n ∈ support (K*Q) := by
  simp only [support, Finset.mem_erase, Finset.mem_Icc] at hn ⊢
  obtain ⟨hne, hlo, hhi⟩ := hn
  refine ⟨⟨hne, ?_⟩, ?_⟩
  · rw [Nat.mul_assoc]
    omega
  · omega

end Projected

end TwistBand
