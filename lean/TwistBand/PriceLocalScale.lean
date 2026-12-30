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
theorem local_scale (hP : 2 ≤ P) (M e : ℝ) :
    let ε := e*P^6
    let b := radius P
    let C := Slab.cost M (step M P) b b
    Charges.square C*b^2*ε^2 = second M P*e^2 ∧
    Charges.cubic C*b^3*ε^2 = third M P*e^2 ∧
    Charges.flux M (step M P)*b^2*ε = flux M P*e := by
  have hP0 : P ≠ 0 := by linarith
  have hb : radius P ≠ 0 := by
    unfold radius
    exact pow_ne_zero _ (inv_ne_zero hP0)
  have hC : Slab.cost M (step M P) (radius P) (radius P) = phase M P := by
    unfold Slab.cost phase
    rw [div_self hb, mul_one]
  dsimp only
  rw [hC]
  unfold second third flux radius
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hP0] <;> ring

end Tilt.Price

end TwistBand
