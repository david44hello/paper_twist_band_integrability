-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem height_eqns (h : Equations t n I H G X Y E) (c : ℂ) :
    Equations t n (I*c) (fun z => H z*c) (fun z => G z*c)
      (fun z => X z*c) (fun z => Y z*c) (fun z => E z*c) := by
  refine ⟨h.hH.mul_const c, h.hG.mul_const c, h.hX.mul_const c,
    h.hY.mul_const c, ?_, ?_, ?_⟩
  · simp only [h.zero, zero_mul]
  · intro hm
    simpa only [zero_mul] using (h.jet hm).mul_const c
  · filter_upwards [h.localEq] with z hz
    simpa only [sub_mul, add_mul, mul_assoc] using
      congrArg (fun w : ℂ => w * c) hz

end Testing

end TwistBand
