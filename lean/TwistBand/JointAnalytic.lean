-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RimAction
public import TwistBand.RimPairAction
public import TwistBand.RimEvaluate
public import TwistBand.RimKernel
public import TwistBand.RimTransfer

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric

/-- Passing the double Cauchy formula to a uniform limit. The two Cauchy
kernels are analytic as functions with values in a Banach algebra. -/
theorem joint_uniform_analytic {U : Set ComplexPlane}
    {F : ℕ → ComplexPlane → ℂ} {f : ComplexPlane → ℂ}
    (hU : IsOpen U) (hF : ∀ n, AnalyticOnNhd ℂ (F n) U)
    (hu : TendstoUniformlyOn F f atTop U) : AnalyticOnNhd ℂ f U := by
  rintro ⟨a,b⟩ hp
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hcont : ContinuousOn f (closedBall (a,b) r) := by
    apply (hu.mono hsub).continuousOn
    exact (Eventually.of_forall fun n => (hF n).continuousOn.mono hsub).frequently
  obtain ⟨A,hA⟩ := rim_action a hr
  obtain ⟨B,hB⟩ := rim_action b hr
  obtain ⟨T,hT⟩ := pair_action a b r A B
  have ev := evaluate_pair hr hA hB hT
  let x : C(RimPair a b r,ℂ) := ⟨fun p => p.1.val,by fun_prop⟩
  let y : C(RimPair a b r,ℂ) := ⟨fun p => p.2.val,by fun_prop⟩
  obtain ⟨k,hk,hx⟩ := rim_kernel x (a:=a) hr (fun p => p.1.property)
  obtain ⟨l,hl,hy⟩ := rim_kernel y (a:=b) hr (fun p => p.2.property)
  have hmem (p : RimPair a b r) : (x p,y p) ∈ closedBall (a,b) r := by
    change max (dist p.1.val a) (dist p.2.val b) ≤ r
    exact max_le (mem_sphere.mp p.1.property).le (mem_sphere.mp p.2.property).le
  let g : C(RimPair a b r,ℂ) := ⟨fun p => f (x p,y p),
    hcont.comp_continuous (x.continuous.prodMk y.continuous) hmem⟩
  have h1 : AnalyticAt ℂ (fun z : ComplexPlane => k z.1) (a,b) :=
    AnalyticAt.comp (f:=Prod.fst) hk analyticAt_fst
  have h2 : AnalyticAt ℂ (fun z : ComplexPlane => l z.2) (a,b) :=
    AnalyticAt.comp (f:=Prod.snd) hl analyticAt_snd
  have han : AnalyticAt ℂ (fun z : ComplexPlane => T (k z.1*l z.2*g)) (a,b) :=
    AnalyticAt.comp (f := fun z : ComplexPlane => k z.1*l z.2*g) (T.analyticAt _)
      ((h1.mul h2).mul analyticAt_const)
  refine han.congr ?_
  filter_upwards [ball_mem_nhds (a,b) hr] with z hz
  have hz' : max (dist z.1 a) (dist z.2 b) < r := hz
  have hza := (max_lt_iff.mp hz').1
  have hzb := (max_lt_iff.mp hz').2
  exact transfer hr ev (fun n => (hF n).mono hsub) hcont (hu.mono hsub) z hz
    (k z.1*l z.2) (fun p => by rw [ContinuousMap.mul_apply,hx _ hza,hy _ hzb]; rfl)
    g (fun _ => rfl)

end Contour

end TwistBand
