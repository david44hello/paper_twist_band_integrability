-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Row

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row WeightedEuler

theorem real_euler_periodic {f V : ℝ → ℝ} {α : ℝ}
    (hl : Lift V) (hf : Lift f) (hv : ContDiff ℝ 1 V) (hd : ContDiff ℝ 1 f) :
    Function.Periodic (δ f V α) period ∧ Function.Periodic (deriv (δ f V α)) period ∧
    Continuous (δ f V α) ∧ Continuous (deriv (δ f V α)) := by
  have hper : Function.Periodic (δ f V α) period := by
    intro y
    unfold δ
    rw [add_right_comm y period α, hl (y + α), hl y, hf (V y)]
    ring
  have hshift : ContDiff ℝ 1 (fun y : ℝ => y + α) :=
    contDiff_id.add contDiff_const
  have hδ : ContDiff ℝ 1 (δ f V α) :=
    (hv.comp hshift).sub (hd.comp hv)
  have hdiff : Differentiable ℝ (δ f V α) :=
    hδ.differentiable (by simp)
  refine ⟨hper, ?_, hδ.continuous, hδ.continuous_deriv (by simp)⟩
  intro y
  have ht : HasDerivAt (fun x : ℝ => x + period) 1 y :=
    (hasDerivAt_id' y).add_const period
  have hc : HasDerivAt ((δ f V α) ∘ (fun x : ℝ => x + period))
      (deriv (δ f V α) (y + period) * 1) y :=
    (hdiff (y + period)).hasDerivAt.comp y ht
  have heq : (δ f V α) ∘ (fun x : ℝ => x + period) = δ f V α :=
    funext fun x => hper x
  rw [heq, mul_one] at hc
  exact hc.unique (hdiff y).hasDerivAt

end TwistBand
