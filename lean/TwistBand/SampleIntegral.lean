-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss
theorem bound_integral {d : ℝ} {p : ℕ} (hd : 0 < d)
    {f : Fn} {G : ℝ → ℝ} (hc : Continuous G)
    (v : ℝ) (hf : ∀ x : ℝ, ∀ z : ℂ, ‖z - (x+(v:ℂ)*Complex.I)‖ ≤ d/2 → ‖f z‖^p ≤ G x)
    (x : ℝ) (z : ℂ) (hz : ‖z - (x+(v:ℂ)*Complex.I)‖ ≤ d/4) :
    d/4 * ‖f z‖^p ≤ ∫ y in x..x+d/4, G y := by
  have hab : x ≤ x + d/4 := by linarith
  have hpoint : ∀ y ∈ Icc x (x + d/4), ‖f z‖^p ≤ G y := by
    intro y hy
    apply hf y z
    have hxy : ‖(x : ℂ) - (y : ℂ)‖ ≤ d/4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hy.1)]
      linarith [hy.2]
    calc
      ‖z - ((y : ℂ) + (v : ℂ) * Complex.I)‖ =
          ‖(z - ((x : ℂ) + (v : ℂ) * Complex.I)) +
            ((x : ℂ) - (y : ℂ))‖ := by
              congr 1
              ring
      _ ≤ ‖z - ((x : ℂ) + (v : ℂ) * Complex.I)‖ +
          ‖(x : ℂ) - (y : ℂ)‖ := norm_add_le _ _
      _ ≤ d/4 + d/4 := add_le_add hz hxy
      _ = d/2 := by ring
  calc
    d/4 * ‖f z‖^p = ∫ _y in x..x+d/4, ‖f z‖^p := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    _ ≤ ∫ y in x..x+d/4, G y :=
      intervalIntegral.integral_mono_on hab
        (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) hpoint

end Sample

end TwistBand
