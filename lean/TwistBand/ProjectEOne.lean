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
theorem one_perturbation {f g : Fn} (hf : ContinuousOn f (strip r))
    (hg : ContinuousOn g (strip r)) {c : ℝ}
    (hf1 : rowBound 1 f r b) (hg1 : supBound g r c) :
    rowBound 1 (-(f+g)) r (b+c) := by
  intro v hv
  have hp : 0 < period := by
    unfold period
    positivity
  let z : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hz : Continuous z := by
    unfold z
    fun_prop
  have hzmem : ∀ x : ℝ, z x ∈ strip r := by
    intro x
    change |(z x).im| ≤ r
    simpa [z, Complex.mul_im] using hv
  have hfz : Continuous (fun x => f (z x)) :=
    hf.comp_continuous hz hzmem
  have hgz : Continuous (fun x => g (z x)) :=
    hg.comp_continuous hz hzmem
  have hi : IntervalIntegrable (fun x => ‖f (z x)‖) volume 0 period :=
    hfz.norm.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x => ‖f (z x) + g (z x)‖) volume 0 period :=
    (hfz.add hgz).norm.intervalIntegrable _ _
  have hmono :
      (∫ x in (0 : ℝ)..period, ‖f (z x) + g (z x)‖) ≤
        ∫ x in (0 : ℝ)..period, (‖f (z x)‖ + c) := by
    apply intervalIntegral.integral_mono_on hp.le hs (hi.add hc)
    intro x _
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hg1 (z x) (hzmem x)))
  rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm period c] at hmono
  have hb := hf1 v hv
  change (∫ x in (0 : ℝ)..period, ‖f (z x)‖ ^ 1) / period ≤ b ^ 1 at hb
  change (∫ x in (0 : ℝ)..period, ‖-(f (z x) + g (z x))‖ ^ 1) / period ≤ (b+c) ^ 1
  simp only [pow_one, norm_neg] at hb ⊢
  apply (div_le_iff₀ hp).2
  rw [add_mul]
  exact hmono.trans (add_le_add ((div_le_iff₀ hp).1 hb) le_rfl)

end Projected

end TwistBand
