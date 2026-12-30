-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem start_defect {C : ℝ} (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) {y : ℂ} (hy : y ∈ strip (S/4)) :
    let p := step L V A R Z α t
    Joint.defect L (lift V Z α) (transport L V A Z α C) y t = (p.R+p.Y) y := by
  let p := step L V A R Z α t
  have hs := p.start_at ((t - α) * C) y (hm.input y hy)
  change Phase.euler p.L p.t p.W y -
    Phase.nabla p.t (deriv p.g * p.J - fun _ => (t - α) * C) y =
      (p.R + p.Y) y
  rw [hs, add_sub_cancel_left]

end Origin

end TwistBand
