-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood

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
theorem local_raw (h : Regular α r d ν W)
    (hn : 0 ≤ ν) (hr : r'+ν*d' ≤ r) (hd : d'+|a-α| ≤ d) :
    Raw a r' d' W := by
  have hsub : closedBox a r' d' ⊆ box α r d ν := by
    intro z hz
    have hy : |z.1.im| ≤ r' := by
      first | exact hz.1 | exact hz.2
    have ht : ‖z.2 - (a : ℂ)‖ ≤ d' := by
      first | exact hz.2 | exact hz.1
    have hi : |z.2.im| ≤ d' := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z.2 - (a : ℂ))).trans ht
    refine ⟨(add_le_add hy (mul_le_mul_of_nonneg_left hi hn)).trans hr, ?_⟩
    calc
      ‖z.2 - (α : ℂ)‖ =
          ‖(z.2 - (a : ℂ)) + ((a : ℂ) - (α : ℂ))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖z.2 - (a : ℂ)‖ + ‖(a : ℂ) - (α : ℂ)‖ := norm_add_le _ _
      _ ≤ d' + |a - α| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add ht le_rfl
      _ ≤ d := hd
  exact ⟨fun z hz => h.an z (hsub hz),
    fun z hz => h.per z (hsub hz),
    fun z hz => h.real z (hsub hz)⟩

end Tilt

end TwistBand
