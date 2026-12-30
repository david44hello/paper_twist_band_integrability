-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Contour

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real

theorem rim_kernel {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X,ℂ))
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : ∀ x, f x ∈ sphere a r) :
    ∃ k : ℂ → C(X,ℂ), AnalyticAt ℂ k a ∧ ∀ z ∈ ball a r, ∀ x, k z x = (f x-z)⁻¹ := by
  let g : ℂ → C(X,ℂ) := fun z => f - ContinuousMap.const X z
  have hn (z : ℂ) (hz : z ∈ ball a r) (x : X) : g z x ≠ 0 := by
    change f x - z ≠ 0
    apply sub_ne_zero.mpr
    intro he
    have hx : dist (f x) a = r := mem_sphere.mp (hf x)
    rw [he] at hx
    exact (ne_of_lt (mem_ball.mp hz)) hx
  let u (z : ℂ) (hz : z ∈ ball a r) : C(X,ℂ)ˣ :=
    { val := g z
      inv := ⟨fun x => (g z x)⁻¹, (g z).continuous.inv₀ (hn z hz)⟩
      val_inv := by
        apply ContinuousMap.ext
        intro x
        exact mul_inv_cancel₀ (hn z hz x)
      inv_val := by
        apply ContinuousMap.ext
        intro x
        exact inv_mul_cancel₀ (hn z hz x) }
  have hu : IsUnit (g a) := ⟨u a (mem_ball_self hr), rfl⟩
  have hg : AnalyticAt ℂ g a := by
    let l : ℂ →ₗ[ℂ] C(X,ℂ) :=
      { toFun := fun z => ContinuousMap.const X z
        map_add' := by
          intro z w
          apply ContinuousMap.ext
          intro x
          rfl
        map_smul' := by
          intro z w
          apply ContinuousMap.ext
          intro x
          rfl }
    let c : ℂ →L[ℂ] C(X,ℂ) := ⟨l, l.continuous_of_finiteDimensional⟩
    have hc : AnalyticAt ℂ (fun z : ℂ => ContinuousMap.const X z) a := by
      change AnalyticAt ℂ (⇑c) a
      apply ContinuousLinearMap.analyticAt
    change AnalyticAt ℂ (fun z : ℂ => f - ContinuousMap.const X z) a
    exact analyticAt_const.sub hc
  have hi : AnalyticAt ℂ (Ring.inverse : C(X,ℂ) → C(X,ℂ)) (g a) := by
    have h : AnalyticOnNhd ℂ (Ring.inverse : C(X,ℂ) → C(X,ℂ))
        {v : C(X,ℂ) | IsUnit v} := by
      apply analyticOnNhd_inverse
    exact h (g a) hu
  refine ⟨Ring.inverse ∘ g, ?_, ?_⟩
  · first
    | exact hi.comp hg
    | exact hi.comp a hg
  · intro z hz x
    have he : Ring.inverse (↑(u z hz) : C(X,ℂ)) = ↑((u z hz)⁻¹) :=
      Ring.inverse_unit (u z hz)
    exact congrArg (fun v : C(X,ℂ) => v x) he

end Contour

end TwistBand
