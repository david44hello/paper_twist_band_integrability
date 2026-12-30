-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip
public import TwistBand.CutoffLiftLaws
public import TwistBand.CutoffMean

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row Cutoff WeightedEuler

theorem real_weighted_euler {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℂ → ℂ} {α s : ℝ}
    (h : Generating F U Ω L) (hs : 0 < s) (hc : CutoffLift s V) (hfit : fits Ω V α s)
    (y : ℝ) :
    trace (euler L V α) y = E (r₁ L) (r₂ L) (trace V) α y := by
  obtain ⟨_, _, _, _, hV, hdV, _⟩ := cutoff_lift_laws hc
  change (euler L V α y).re = _
  rw [euler, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    hdV y, hV y, hV (y + α), hV (y - α)]
  simp only [E, r₁, r₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re]

end TwistBand
