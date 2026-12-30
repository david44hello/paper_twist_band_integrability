-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestScale
public import TwistBand.TestWeightX
public import TwistBand.TestScaledY
public import TwistBand.TestInterpolationI
public import TwistBand.TestEq
public import TwistBand.TestRoot
public import TwistBand.TestJetTransfer
public import TwistBand.TestBackwardCoeff
public import TwistBand.ProjectFlipCoefficient

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Disk Spectral Division

/-- Promote the axis comparison to every weighted horizontal row. The
parameter derivative costs Q²/η and is only needed at divisible modes. -/
theorem row_of_equations {α d η τ r a b x v : ℝ} {K Q : ℕ}
    {R G X Y E : Trial} {H : Modes} {I : ℤ → ℂ}
    (h : DivisionData (reflection R) H I α d η K Q)
    (hη : 0 < η) (ht : η/(Q:ℝ)^2 < τ)
    (hr : 0 < r) (hv : |v| ≤ r) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hsub : resonantBound (reflection R) α d r (K*Q) b)
    (hX : Joint.Field a r τ X) (hY : Joint.Field a r τ Y)
    (hx0 : rowBound 2 (Joint.sectionAt X a) r x)
    (hy : ∀ t : ℂ, ‖t-(a:ℂ)‖ ≤ τ → rowBound 1 (Joint.sectionAt Y t) r b)
    (he : ∀ n ∈ support (K*Q), Equations a n (I (-n)) (H (-n))
      (coeffs G n) (coeffs X n) (coeffs Y n) (coeffs E n)) :
    Row a Q K η x b (reversed I v) (atHeight v (reflectedModes H)) (atHeight v (coeffs G))
      (atHeight v (coeffs X)) (atHeight v (coeffs Y)) (atHeight v (coeffs E)) := by
  have hq := h.scale.pos
  have ht0 := lt_trans (show 0 < η/(Q:ℝ)^2 by positivity) ht
  have haa : ‖(a:ℂ)-(a:ℂ)‖ ≤ τ := by simpa using ht0.le
  exact ⟨fun n hn => height_eqns (he n hn) (weightAt v n),weighted_values h hb hsub hv,
    fun n _ => coeff_bound_one hr hY haa hv (hy _ haa) n,
    fun n _ => differentiated_bound hq hη hr ht hY hv hy n,
    estimated_X hr hx ht0.le hv hX hx0⟩

end Testing

end TwistBand
