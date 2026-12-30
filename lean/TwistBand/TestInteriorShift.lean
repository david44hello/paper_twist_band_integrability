-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSample
public import TwistBand.TiltShiftCoeff
public import TwistBand.TiltLocal
public import TwistBand.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
open Testing Disk
variable {τ g h j : ℝ} {G X Y E : Trial} {f : Fn}
theorem norm_shifted (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ (sectionAt H a) (strip r))
    (hp : Function.Periodic (sectionAt H a) (period:ℂ)) (n : ℤ) (v : ℝ) :
    ‖atHeight v (coeffs (forward H)) n a‖ = ‖atHeight v (coeffs H) n a‖ := by
  have hcast : ((a / 2 : ℝ) : ℂ) = (a : ℂ) / 2 := by
    push_cast <;> rfl
  have hs : coeffs (forward H) n a =
      wave n ((a / 2 : ℝ) : ℂ) * coeffs H n a := by
    simpa only [coeffs, forward, sectionAt, hcast] using
      (shifted_trace hr hh hp (a / 2) n)
  have hw : ‖wave n ((a / 2 : ℝ) : ℂ)‖ = 1 := by
    simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  unfold atHeight
  rw [hs, mul_assoc, norm_mul, hw, one_mul]

end Tilt

end TwistBand
