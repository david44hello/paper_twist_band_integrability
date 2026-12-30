-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem back_row {f : Fn} {t : ℂ} (hc : ContinuousOn f (strip (r+a)))
    (hp : Function.Periodic f (period:ℂ)) (ha : 0 < a) (ht : |t.im| ≤ a)
    (hv : |v| ≤ r) {b : ℝ} (hb : 0 < b) (hs : rowBound 2 f (r+a) b) :
    LTwo (horizontalRow v) (back t f) b := by
  have hshift (u : ℝ) (hu : |u| ≤ r) : |u - t.im| ≤ r + a := by
    rw [abs_le] at hu ht ⊢
    constructor <;> linarith
  refine row_two_of_bound ?_ hv hb ?_
  · have hmap : MapsTo (fun z : ℂ => z - t) (strip r) (strip (r+a)) := by
      intro z hz
      change |(z - t).im| ≤ r + a
      rw [Complex.sub_im]
      exact hshift z.im hz
    have hcont : Continuous (fun z : ℂ => z - t) :=
      continuous_id.sub continuous_const
    exact hc.comp hcont.continuousOn hmap
  · intro u hu
    have heq (x : ℝ) :
        (x : ℂ) + (u : ℂ) * Complex.I - t =
          (x : ℂ) + ((u - t.im : ℝ) : ℂ) * Complex.I - (t.re : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hrow : rowPower 2 (back t f) u =
        rowPower 2 (back (t.re : ℂ) f) (u - t.im) := by
      simp only [rowPower, back, heq]
    rw [hrow, row_translate hc hp (hshift u hu) 2 t.re]
    exact hs (u - t.im) (hshift u hu)

end Slab

end TwistBand
