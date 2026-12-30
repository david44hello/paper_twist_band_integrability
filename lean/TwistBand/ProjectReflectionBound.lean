-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectFlipBound
public import TwistBand.PoissonTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem back_error {B : Trial} {n : ℕ}
    (ha : Joint.Field α (r+|t.im|) d A) (hb : Joint.Field α (r+|t.im|) d B)
    (ht : ‖t-(α:ℂ)‖ ≤ d)
    (he : rowBound n (Phase.delta t (sectionAt B t) - sectionAt (reflection A) t) r b) :
    rowBound n (backward (sectionAt (reflection B) t) t + sectionAt A t) r b := by
  let E : Fn := Phase.delta t (sectionAt B t) - sectionAt (reflection A) t
  let F : Fn := backward (sectionAt (reflection B) t) t + sectionAt A t
  have hA : ∀ z : ℂ, A (z + (period : ℂ)) t = A z t := ha.per t ht
  have hB : ∀ z : ℂ, B (z + (period : ℂ)) t = B z t := hb.per t ht
  have hF (z : ℂ) : F z = -E (-z + (period : ℂ)) := by
    have hAz := hA (z - (period : ℂ))
    rw [sub_add_cancel] at hAz
    change B (-z) t - B (-(z - t)) t + A z t =
      -(B ((-z + (period : ℂ)) + t) t - B (-z + (period : ℂ)) t -
        A (-(-z + (period : ℂ))) t)
    rw [show -(z - t) = -z + t by ring,
      show -(-z + (period : ℂ)) = z - (period : ℂ) by ring,
      add_right_comm (-z) (period : ℂ) t, hB, hB, ← hAz]
    ring
  intro v hv
  change rowPower n F v ≤ b ^ n
  have hv' : |-v| ≤ r := by simpa only [abs_neg] using hv
  have hbound : rowPower n E (-v) ≤ b ^ n := he (-v) hv'
  refine le_trans (le_of_eq ?_) hbound
  let g : ℝ → ℝ := fun x =>
    ‖E ((x : ℂ) + ((-v : ℝ) : ℂ) * Complex.I)‖ ^ n
  have hfun :
      (fun x : ℝ => ‖F ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ n) =
        fun x : ℝ => g (period - x) := by
    funext x
    dsimp only [g]
    rw [hF, norm_neg, Complex.ofReal_sub, Complex.ofReal_neg]
    rw [show -((x : ℂ) + (v : ℂ) * Complex.I) + (period : ℂ) =
      (period : ℂ) - (x : ℂ) + -(v : ℂ) * Complex.I by ring]
  unfold rowPower
  rw [hfun]
  change (∫ x in (0 : ℝ)..period, g (period - x)) / period =
    (∫ x in (0 : ℝ)..period, g x) / period
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

end Projected

end TwistBand
