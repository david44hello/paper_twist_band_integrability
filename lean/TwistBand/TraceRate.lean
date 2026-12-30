-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row Cutoff Kernel
theorem real_pair_estimate {γ f : ℝ → ℝ} {V : ℝ → ℂ → ℂ} {α : ℝ} {L : ComplexPlane → ℂ}
    (hh : ∃ H : ℝ, 0 < H ∧ ∀ z t : ℝ, |deriv γ t - deriv γ z| ≤ H * |t-z| ^ (1/2 : ℝ))
    (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f) (hfl : Lift f) (hed : EdgeLaw L γ f)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), Lift (trace (V s)) ∧ ContDiff ℝ 1 (trace (V s)))
    (hb : boundsOnEdges L γ f V α)
    (hct : ∀ᶠ s in 𝓝[>] (0:ℝ), admissibleInput (flux L f (trace (V s)) α) ∧
       admissibleInput (resid L f (trace (V s)) α))
    (hs : realSuccessor f (fun s => trace (V s)) α) :
    smallErrors L f V α := by
  obtain ⟨H, _, hH⟩ := hh
  obtain ⟨B, hB, hbounds⟩ := hb
  obtain ⟨hδ, D, _, hd⟩ := hs
  let C : ℝ := max B (max H D)
  have hBC : B ≤ C := le_max_left _ _
  have hHC : H ≤ C :=
    (le_max_left H D).trans (le_max_right B (max H D))
  have hDC : D ≤ C :=
    (le_max_right H D).trans (le_max_right B (max H D))
  refine real_axis_decay (V := fun s => trace (V s)) (α := α) (B := C)
    (hB.trans hBC) hγ hf hfl hed ?_ ?_ hδ ?_
  · intro z t
    exact (hH z t).trans
      (mul_le_mul_of_nonneg_right hHC (Real.rpow_nonneg (abs_nonneg _) _))
  · filter_upwards [hv, hbounds, hct] with s hvs hbs hcs
    refine ⟨hvs.1, hvs.2, ?_, hcs.1.1, hcs.2.1⟩
    exact {
      speed := fun t => (hbs.speed t).trans hBC
      mixed := fun t => (hbs.mixed t).trans hBC
      second := fun t => (hbs.second t).trans hBC
      left := fun t => (hbs.left t).trans
        (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
      right := fun t => (hbs.right t).trans
        (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
    }
  · filter_upwards [hd] with s hds
    exact hds.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg s))

end TwistBand
