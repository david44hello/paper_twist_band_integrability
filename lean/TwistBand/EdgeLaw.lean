-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Row

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row

private lemma coordinate_derivatives
    {g : ComplexPlane → ℂ} {D : ComplexPlane →L[ℂ] ℂ} {z : ComplexPlane}
    (hg : HasFDerivAt g D z) :
    L₁ g z.1 z.2 = D (1,0) ∧ L₂ g z.1 z.2 = D (0,1) := by
  have h₁ : HasDerivAt (fun a : ℂ => (a,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h₂ : HasDerivAt (fun b : ℂ => (z.1,b)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  constructor
  · exact (hg.comp_hasDerivAt z.1 h₁).deriv
  · exact (hg.comp_hasDerivAt z.2 h₂).deriv

private lemma real_coordinate_derivative
    {g : ComplexPlane → ℂ} {D : ComplexPlane →L[ℂ] ℂ} {p : Plane}
    (hg : HasFDerivAt g D ((p.1 : ℂ),(p.2 : ℂ))) :
    HasFDerivAt (fun q : Plane => (g (q.1,q.2)).re)
      (WeightedEuler.differential (D (1,0)).re (D (0,1)).re) p := by
  let ι : Plane →L[ℝ] ComplexPlane :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hr : HasFDerivAt g (D.restrictScalars ℝ) (ι p) :=
    hg.restrictScalars ℝ
  have he :
      Complex.reCLM.comp ((D.restrictScalars ℝ).comp ι) =
        WeightedEuler.differential (D (1,0)).re (D (0,1)).re := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    rw [WeightedEuler.differential_apply]
    change (D ((u : ℂ),(v : ℂ))).re = _
    have huv : ((u : ℂ),(v : ℂ)) =
        (u : ℂ) • ((1,0) : ComplexPlane) +
        (v : ℂ) • ((0,1) : ComplexPlane) := by
      apply Prod.ext <;> simp
    rw [huv, map_add, map_smul, map_smul]
    simp [smul_eq_mul, Complex.mul_re, mul_comm]
  rw [← he]
  exact Complex.reCLM.hasFDerivAt.comp p (hr.comp p ι.hasFDerivAt)

private lemma analytic_edge_derivative
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ L Ω)
    (p : Plane) (hp : ((p.1 : ℂ),(p.2 : ℂ)) ∈ Ω) :
    HasFDerivAt (r₂ L)
      (WeightedEuler.differential (r₁₂ L p) (r₂₂ L p)) p := by
  let z : ComplexPlane := (p.1,p.2)
  have hz : z ∈ Ω := hp
  have hc : ContDiffAt ℂ ⊤ L z := (ha z hz).contDiffAt
  have hd : DifferentiableAt ℂ (fderiv ℂ L) z :=
    (ha z hz).fderiv.differentiableAt
  let H := fderiv ℂ (fderiv ℂ L) z
  let D : ComplexPlane → (ComplexPlane →L[ℂ] ℂ) :=
    fun v => (ContinuousLinearMap.apply ℂ ℂ v).comp H
  have hev (v : ComplexPlane) (g : ComplexPlane → ℂ)
      (he : ∀ w, DifferentiableAt ℂ L w → g w = fderiv ℂ L w v) :
      HasFDerivAt g (D v) z := by
    have hcomp : HasFDerivAt (fun w => fderiv ℂ L w v) (D v) z :=
      (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw
    exact he w (ha w hw).differentiableAt
  have h₁ : HasFDerivAt (fun w : ComplexPlane => L₁ L w.1 w.2)
      (D (1,0)) z := by
    apply hev
    intro w hw
    exact (coordinate_derivatives hw.hasFDerivAt).1
  have h₂ : HasFDerivAt (fun w : ComplexPlane => L₂ L w.1 w.2)
      (D (0,1)) z := by
    apply hev
    intro w hw
    exact (coordinate_derivatives hw.hasFDerivAt).2
  have h₁₂ : D (0,1) (1,0) = L₁₂ L z.1 z.2 := by
    calc
      D (0,1) (1,0) = D (1,0) (0,1) := by
        exact hc.isSymmSndFDerivAt le_top (1,0) (0,1)
      _ = L₁₂ L z.1 z.2 := (coordinate_derivatives h₁).2.symm
  have h₂₂ : D (0,1) (0,1) = deriv (L₂ L z.1) z.2 :=
    (coordinate_derivatives h₂).2.symm
  have hr := real_coordinate_derivative (p := p) h₂
  rw [h₁₂, h₂₂] at hr
  exact hr

theorem edge_law {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ : ℝ → ℝ} (h : Generating F U Ω L)
    (hg : InvariantGraph F γ) (hm : GeneratesGraph F γ Ω L) :
    EdgeLaw L γ (successor F γ) := by
  constructor
  · intro x
    exact congrArg Complex.re (hm x).2
  · intro x
    obtain ⟨hx, he⟩ := hm x
    have hF := (h.real x (successor F γ x) hx).2.2
    rw [he, Complex.ofReal_re] at hF
    have hi := hg.2.2 x
    rw [hF] at hi
    change -(L₂ L x (successor F γ x)).re = γ (successor F γ x) at hi
    change (L₂ L x (successor F γ x)).re = -γ (successor F γ x)
    rw [← hi, neg_neg]
  · intro x
    exact analytic_edge_derivative h.op h.holomorphic
      (x, successor F γ x) (hm x).1

end TwistBand
