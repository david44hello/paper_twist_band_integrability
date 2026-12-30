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
theorem tilt_field_bound (h : Regular α r' d' 1 W) (hB : bounded α r' d' 1 W b)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt W t) (period:ℂ))
    (hd : d+|a-α| ≤ d') (hr : r+d ≤ r') :
    Joint.Field a r d W ∧ ∀ z ∈ closedBox a r d, ‖W z.1 z.2‖ ≤ b := by
  have hraw : Raw a r d W :=
    local_raw h zero_le_one (by simpa only [one_mul] using hr) hd
  refine ⟨⟨hraw.an, fun t _ => hp t, hraw.real⟩, ?_⟩
  intro z hz
  have ht : ‖z.2 - (a : ℂ)‖ ≤ d := hz.2
  apply hB z
  constructor
  · rw [one_mul]
    exact (add_le_add hz.1 (Joint.im_le ht)).trans hr
  · calc
      ‖z.2 - (α : ℂ)‖ ≤ ‖z.2 - (a : ℂ)‖ + ‖(a : ℂ) - (α : ℂ)‖ := by
        simpa only [dist_eq_norm] using dist_triangle z.2 (a : ℂ) (α : ℂ)
      _ ≤ d + |a - α| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add_left ht _
      _ ≤ d' := hd

end Tilt

end TwistBand
