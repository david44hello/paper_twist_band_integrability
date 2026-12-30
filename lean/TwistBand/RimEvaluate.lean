-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Contour

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real

private theorem continuousOn_kernel {a z : ℂ} {r : ℝ} (hz : z ∈ ball a r) :
    ContinuousOn (fun x : ℂ => (x - z)⁻¹) (sphere a r) := by
  have hc : ContinuousOn (fun x : ℂ => x - z) (sphere a r) :=
    continuousOn_id.sub continuousOn_const
  refine hc.inv₀ ?_
  intro x hx
  apply sub_ne_zero.mpr
  intro h
  subst x
  exact (mem_ball.mp hz).ne (mem_sphere.mp hx)

private theorem evaluate_one {a z : ℂ} {r : ℝ}
    {D : C(Rim a r, ℂ) →L[ℂ] ℂ} (hD : integralLaw a r D)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall a r))
    (hz : z ∈ ball a r) (g : C(Rim a r, ℂ))
    (hg : ∀ p, g p = (p.val - z)⁻¹ * f p.val) :
    D g = f z := by
  have hc : ContinuousOn (fun x : ℂ => (x - z)⁻¹ * f x) (sphere a r) :=
    (continuousOn_kernel hz).mul
      (hf.continuousOn.mono fun _ hx =>
        mem_closedBall.mpr (mem_sphere.mp hx).le)
  have hC : (∮ x in C(a,r), (x - z)⁻¹ * f x) =
      (2 * π * Complex.I : ℂ) * f z := by
    simpa only [smul_eq_mul] using hf.circleIntegral_sub_inv_smul hz
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by
    norm_num [mul_ne_zero_iff, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hD _ hc g hg, hC, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem evaluate_pair {a b : ℂ} {r : ℝ} (hr : 0 < r)
    {A : C(Rim a r, ℂ) →L[ℂ] ℂ} {B : C(Rim b r, ℂ) →L[ℂ] ℂ}
    {T : C(RimPair a b r, ℂ) →L[ℂ] ℂ}
    (ha : integralLaw a r A) (hb : integralLaw b r B) (ht : doubleLaw a b r T A B) :
    evaluation a b r T := by
  intro F hF z hz g hg
  have hz' : max (dist z.1 a) (dist z.2 b) < r := mem_ball.mp hz
  have hz₁ : z.1 ∈ ball a r :=
    mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) hz')
  have hz₂ : z.2 ∈ ball b r :=
    mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) hz')
  have slice (c : ℂ) (u : ℂ → ComplexPlane) (hu : Differentiable ℂ u)
      (hm : ∀ t ∈ closedBall c r, u t ∈ closedBall (a,b) r) :
      DifferentiableOn ℂ (fun t => F (u t)) (closedBall c r) := by
    intro t ht'
    exact ((hF _ (hm t ht')).differentiableAt.comp t (hu t)).differentiableWithinAt
  have hout : DifferentiableOn ℂ (fun y : ℂ => F (y,z.2)) (closedBall a r) := by
    refine slice a (fun y => (y,z.2)) (by fun_prop) ?_
    intro y hy
    apply mem_closedBall.mpr
    change max (dist y a) (dist z.2 b) ≤ r
    exact max_le (mem_closedBall.mp hy) (mem_ball.mp hz₂).le
  have hc : ContinuousOn (fun y : ℂ => (y - z.1)⁻¹ * F (y,z.2)) (sphere a r) :=
    (continuousOn_kernel hz₁).mul
      (hout.continuousOn.mono fun _ hy =>
        mem_closedBall.mpr (mem_sphere.mp hy).le)
  let h : C(Rim a r, ℂ) :=
    ⟨fun p => (p.val - z.1)⁻¹ * F (p.val,z.2),
      continuousOn_iff_continuous_restrict.mp hc⟩
  calc
    T g = A h := by
      apply ht g h
      intro p
      have hin : DifferentiableOn ℂ (fun t : ℂ => F (p.val,t))
          (closedBall b r) := by
        refine slice b (fun t => (p.val,t)) (by fun_prop) ?_
        intro t ht'
        apply mem_closedBall.mpr
        change max (dist p.val a) (dist t b) ≤ r
        exact max_le (mem_sphere.mp p.property).le (mem_closedBall.mp ht')
      have hconst : DifferentiableOn ℂ
          (fun _ : ℂ => (p.val - z.1)⁻¹) (closedBall b r) := by
        fun_prop
      have hmul : DifferentiableOn ℂ
          (fun t : ℂ => (p.val - z.1)⁻¹ * F (p.val,t)) (closedBall b r) :=
        hconst.mul hin
      symm
      refine evaluate_one hb (fun t => (p.val - z.1)⁻¹ * F (p.val,t))
        hmul hz₂ _ ?_
      intro q
      change g (p,q) = (q.val - z.2)⁻¹ * ((p.val - z.1)⁻¹ * F (p.val,q.val))
      rw [hg (p,q)]
      ring
    _ = F z := by
      exact evaluate_one ha (fun y => F (y,z.2)) hout hz₁ h (fun _ => rfl)

end Contour

end TwistBand
