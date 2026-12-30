-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Graph
public import TwistBand.SuccessorError
public import TwistBand.CutoffLiftLaws
public import TwistBand.ConvolutionDeriv
public import TwistBand.MaximalBound
public import TwistBand.PeriodicSobolev

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Kernel Cutoff

theorem slope_limits {u : ℝ → ℝ} (hb : BoundedSlopes u) :
    ∃ L : ℝ, boundedSpeed u L ∧ ∀ y, |deriv u y| ≤ L := by
  obtain ⟨m,M,hm,hM,h⟩ := hb
  have habs (x y : ℝ) : |u x - u y| ≤ M * |x-y| := by
    wlog hxy : y ≤ x generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact this y x (le_of_not_ge hxy)
    obtain ⟨hz,hz'⟩ := h y x hxy
    rw [abs_of_nonneg ((mul_nonneg hm.le (sub_nonneg.mpr hxy)).trans hz),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hz'
  refine ⟨M,⟨hM,habs⟩,?_⟩
  intro y
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' hM.le
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using habs x y

theorem filtered_successor {f u K : ℝ → ℝ} {V : ℝ → ℂ → ℂ} {α : ℝ}
    (hk : Moments K) (hu : PositiveSpeed u) (hv : BaseConjugacy f α u)
    (hf : ContDiff ℝ 1 f) (hl : Lift f) (hs : slopeControl u f) (hV : FilterLift K u V) :
    realSuccessor f (smooth K u) α := by
  obtain ⟨L,hL,hd⟩ := slope_limits hv.2.1
  refine successor_error hk hu.1 hL hf hd hs ?_
    (convolution_gradient hk hu.1 hv.1 hf hl α hv.2.2.2)
  intro s h
  rw [← hV.axis s h]
  exact (cutoff_lift_laws (hV.cutoff s h)).2.2.2.1

theorem bounded_derivative_on_period {u : ℝ → ℝ} (hl : Lift u) (f : ℝ → ℝ) (hf : W22 f)
    (hf' : Lift f) (hm : AverageControl) :
    ∃ M : ℝ → ℝ, MemLp M 2 (volume.restrict (Icc (u 0) (u period))) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (u 0) (u period))),
        majorant f x (M x) ∧ DifferentiableAt ℝ (deriv f) x := by
  have hper := lift_deriv_periodic hf'
  apply derivative_majorant hm hf.1 hper (sobolev_on_all_intervals hper hf.2.1 hf.2.2)
  rw [show u period = u 0 + period by simpa using hl 0]
  exact le_add_of_nonneg_right period_pos.le

end TwistBand
