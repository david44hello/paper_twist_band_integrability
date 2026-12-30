-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeSample
public import TwistBand.NodeFlux

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem map_estimate (hq : 0 < p.q) (hm : 1 ≤ M) (hd : 0 < d)
    {E P N ε : ℝ} (hE : 1 ≤ E) (hP : 1 ≤ P) (he : 0 < ε) (hN : p.q*d ≤ N)
    (u0 : u = d^2*(4*P*ε)) (b0 : b = E*(d^2*ε)) (c0 : c = E*(d^3*ε))
    (hsmall : multiplier M * (E*ε + M*N*(4*P*ε)^2 +
        N * (E*ε + 4*E*ε*(4*P*ε) + 2*(M+M^3)*(4*P*ε)^2)) ≤ P*ε/2) :
    multiplier M * ((b+(M/d*(p.q*u))*u)+p.q*
      (c+4/d*b*u+2*((M+M^3)/d)*u^2)) ≤ (d^2*(P*ε))/2 := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hm
  have hE0 : 0 ≤ E := le_trans zero_le_one hE
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  let x := 4*P*ε
  let A := E*ε + 4*E*ε*x + 2*(M+M^3)*x^2
  have hx : 0 ≤ x := by
    unfold x
    positivity
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hbound :
      multiplier M * (E*ε + M*(p.q*d)*x^2 + (p.q*d)*A) ≤ P*ε/2 := by
    rcases le_total (multiplier M) 0 with hneg | hpos
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg hneg ?_) ?_ <;> positivity
    · refine le_trans ?_ hsmall
      apply mul_le_mul_of_nonneg_left _ hpos
      exact add_le_add
        (add_le_add (le_refl (E*ε))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN hM0) (sq_nonneg x)))
        (mul_le_mul_of_nonneg_right hN hA)
  change u = d^2*x at u0
  calc
    _ = d^2 * (multiplier M * (E*ε + M*(p.q*d)*x^2 + (p.q*d)*A)) := by
      rw [u0, b0, c0]
      unfold A
      field_simp <;> ring
    _ ≤ d^2 * (P*ε/2) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg d)
    _ = (d^2*(P*ε))/2 := by ring

end Node

end TwistBand
