-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Contour

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real

private def rimExt {a : ℂ} {r : ℝ} (g : C(Rim a r, ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ sphere a r then g ⟨z, hz⟩ else 0

private theorem rimExt_on {a : ℂ} {r : ℝ} (g : C(Rim a r, ℂ))
    {z : ℂ} (hz : z ∈ sphere a r) :
    rimExt g z = g ⟨z, hz⟩ := by
  unfold rimExt
  rw [dif_pos hz]

private theorem rimExt_continuousOn {a : ℂ} {r : ℝ}
    (g : C(Rim a r, ℂ)) : ContinuousOn (rimExt g) (sphere a r) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (sphere a r).domRestrict (rimExt g) = ⇑g := by
    funext p
    exact rimExt_on g p.property
  rw [he]
  exact g.continuous

private theorem rimExt_circleIntegrable {a : ℂ} {r : ℝ} (hr : 0 < r)
    (g : C(Rim a r, ℂ)) : CircleIntegrable (rimExt g) a r := by
  apply ContinuousOn.circleIntegrable <;>
    first
    | exact hr.le
    | exact hr
    | simpa only [abs_of_pos hr] using rimExt_continuousOn g

private theorem rimExt_integral_eq {a : ℂ} {r : ℝ} (hr : 0 < r)
    (g : C(Rim a r, ℂ)) (f : ℂ → ℂ) (hf : ∀ p, g p = f p.val) :
    (∮ z in C(a,r), rimExt g z) = ∮ z in C(a,r), f z := by
  have he : EqOn (rimExt g) f (sphere a r) := by
    intro z hz
    exact (rimExt_on g hz).trans (hf ⟨z, hz⟩)
  apply circleIntegral.integral_congr <;>
    first
    | exact hr.le
    | exact hr
    | simpa only [abs_of_pos hr] using he

private def rimIntegralLinear (a : ℂ) {r : ℝ} (hr : 0 < r) :
    C(Rim a r, ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∮ z in C(a,r), rimExt g z
  map_add' := by
    intro g h
    calc
      (∮ z in C(a,r), rimExt (g + h) z) =
          ∮ z in C(a,r), rimExt g z + rimExt h z := by
        apply rimExt_integral_eq hr
        intro p
        change g p + h p = rimExt g p.val + rimExt h p.val
        rw [rimExt_on g p.property, rimExt_on h p.property]
      _ = (∮ z in C(a,r), rimExt g z) + (∮ z in C(a,r), rimExt h z) :=
        circleIntegral.integral_add (rimExt_circleIntegrable hr g)
          (rimExt_circleIntegrable hr h)
  map_smul' := by
    intro c g
    change (∮ z in C(a,r), rimExt (c • g) z) =
      c * (∮ z in C(a,r), rimExt g z)
    calc
      (∮ z in C(a,r), rimExt (c • g) z) =
          ∮ z in C(a,r), c * rimExt g z := by
        apply rimExt_integral_eq hr
        intro p
        change c * g p = c * rimExt g p.val
        rw [rimExt_on g p.property]
      _ = c * (∮ z in C(a,r), rimExt g z) := by
        unfold circleIntegral
        simp only [smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro θ _
        exact mul_left_comm _ _ _

private theorem rimIntegralLinear_bound (a : ℂ) {r : ℝ} (hr : 0 < r)
    (g : C(Rim a r, ℂ)) :
    ‖rimIntegralLinear a hr g‖ ≤ (2 * π * r) * ‖g‖ := by
  change ‖∮ z in C(a,r), rimExt g z‖ ≤ (2 * π * r) * ‖g‖
  have hb : ∀ z ∈ sphere a r, ‖rimExt g z‖ ≤ ‖g‖ := by
    intro z hz
    rw [rimExt_on g hz]
    exact g.norm_coe_le_norm ⟨z, hz⟩
  simpa only [mul_assoc, mul_comm, mul_left_comm, abs_of_pos hr] using
    (circleIntegral.norm_integral_le_of_norm_le_const hr.le hb)

theorem rim_action (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ A : C(Rim a r, ℂ) →L[ℂ] ℂ, integralLaw a r A := by
  let L : C(Rim a r, ℂ) →L[ℂ] ℂ :=
    (rimIntegralLinear a hr).mkContinuous (2 * π * r)
      (rimIntegralLinear_bound a hr)
  refine ⟨(2*π*Complex.I : ℂ)⁻¹ • L, ?_⟩
  intro f _hf g hg
  change (2*π*Complex.I : ℂ)⁻¹ * (∮ z in C(a,r), rimExt g z) =
    (2*π*Complex.I : ℂ)⁻¹ * (∮ z in C(a,r), f z)
  rw [rimExt_integral_eq hr g f hg]

end Contour

end TwistBand
