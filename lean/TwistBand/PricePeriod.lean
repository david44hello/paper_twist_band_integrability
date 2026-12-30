-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem count_size (hN : 1 ≤ N) (hδ : 0 < δ) (h : P = size N δ) :
    2 ≤ P ∧ (N:ℝ) ≤ P ∧ δ⁻¹ ≤ P := by
  rw [h]
  unfold Tilt.size
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
  exact ⟨by linarith, by linarith, by linarith⟩

end Tilt.Price

end TwistBand
