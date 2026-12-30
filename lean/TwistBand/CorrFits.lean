-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.Extension
public import TwistBand.EulerMean
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Cutoff Division

theorem next_fits {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w) :
    fits Ω (make L α V A R w).W α (r+η*s) := by
  have hηs : 0 ≤ η*s := mul_nonneg h.hη.le h.hs.le
  have hsmall : k*s*e ≤ η*s/8 := by
    calc
      k*s*e = k*e*s := by ring
      _ ≤ (η/8)*s := mul_le_mul_of_nonneg_right h.small h.hs.le
      _ = η*s/8 := by ring
  have hw : ∀ y ∈ strip (r+η*s), ‖w y‖ ≤ η*s/8 := by
    intro y hy
    have hy' : y ∈ strip (r+2*(η*s)) := by
      change |y.im| ≤ r+η*s at hy
      change |y.im| ≤ r+2*(η*s)
      linarith only [hy, hηs]
    exact (h.hw.size y hy').trans hsmall
  have hg : ∀ y ∈ strip (r+η*s), y + w y ∈ strip (r+4*(η*s)) := by
    intro y hy
    have hwy := hw y hy
    change |y.im| ≤ r+η*s at hy
    change |(y + w y).im| ≤ r+4*(η*s)
    rw [Complex.add_im]
    calc
      |y.im + (w y).im| ≤ |y.im| + |(w y).im| := abs_add_le _ _
      _ ≤ |y.im| + ‖w y‖ :=
        add_le_add_right (Complex.abs_im_le_norm (w y)) _
      _ ≤ r+4*(η*s) := by linarith only [hy, hwy, hηs]
  intro z hz
  have hzα : z + (α : ℂ) ∈ strip (r+η*s) := by
    change |(z + (α : ℂ)).im| ≤ r+η*s
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  have hdist :
      ‖(z + (α : ℂ) + w (z+α)) - (z + w z + α)‖ ≤ M⁻¹ := by
    rw [show (z + (α : ℂ) + w (z+α)) - (z + w z + α) =
        w (z+α) - w z by ring]
    calc
      ‖w (z+α) - w z‖ ≤ ‖w (z+α)‖ + ‖w z‖ := norm_sub_le _ _
      _ ≤ η*s/8 + η*s/8 := add_le_add (hw _ hzα) (hw _ hz)
      _ ≤ 4*(η*s) := by linarith only [hηs]
      _ ≤ M⁻¹ := h.margin
  exact (h.hb.neighbor (z + w z) (hg z hz)
    (z + (α : ℂ) + w (z+α)) (hg _ hzα) hdist).1

end TwistBand
