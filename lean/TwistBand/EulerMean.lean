-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip
public import TwistBand.CutoffLiftLaws
public import TwistBand.CutoffMean

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

private lemma em_pair_deriv {f g : ℂ → ℂ} {z a b : ℂ}
    (hf : HasDerivAt f a z) (hg : HasDerivAt g b z) :
    HasDerivAt (fun w => (f w, g w)) (a,b) z := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma em_shift_deriv {V : ℂ → ℂ} (z t : ℂ)
    (hv : HasDerivAt V (deriv V (z + t)) (z + t)) :
    HasDerivAt (fun w => V (w + t)) (deriv V (z + t)) z := by
  have hi : HasDerivAt (fun w : ℂ => w + t) 1 z :=
    (hasDerivAt_id' z).add_const t
  simpa [Function.comp_def] using hv.comp z hi

private lemma em_real_deriv {G : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hg : HasDerivAt G d (x : ℂ)) :
    HasDerivAt (fun y : ℝ => G y) d x := by
  have hi : HasFDerivAt (fun y : ℝ => (y : ℂ)) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasFDerivAt
  simpa [Function.comp_def] using
    ((hg.hasFDerivAt.restrictScalars ℝ).comp x hi).hasDerivAt

private lemma em_fderiv_apply {L : ComplexPlane → ℂ} {p : ComplexPlane}
    (hl : DifferentiableAt ℂ L p) (a b : ℂ) :
    fderiv ℂ L p (a,b) =
      a * L₁ L p.1 p.2 + b * L₂ L p.1 p.2 := by
  rcases p with ⟨x,X⟩
  have hd₁ : HasDerivAt (fun z : ℂ => (z,X)) (1,0) x :=
    em_pair_deriv (hasDerivAt_id' x) (hasDerivAt_const x X)
  have hd₂ : HasDerivAt (fun z : ℂ => (x,z)) (0,1) X :=
    em_pair_deriv (hasDerivAt_const X x) (hasDerivAt_id' X)
  have he₁ : L₁ L x X = fderiv ℂ L (x,X) (1,0) :=
    (hl.hasFDerivAt.comp_hasDerivAt x hd₁).deriv
  have he₂ : L₂ L x X = fderiv ℂ L (x,X) (0,1) :=
    (hl.hasFDerivAt.comp_hasDerivAt X hd₂).deriv
  have hv : (a,b) =
      a • ((1,0) : ComplexPlane) + b • ((0,1) : ComplexPlane) := by
    apply Prod.ext <;> simp
  change fderiv ℂ L (x,X) (a,b) = a * L₁ L x X + b * L₂ L x X
  rw [he₁, he₂, hv, map_add, map_smul, map_smul]
  <;> simp only [smul_eq_mul]

private lemma em_fderiv_period {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (p : ComplexPlane) (hp : p ∈ Ω) :
    fderiv ℂ L (p + ((period : ℂ), (period : ℂ))) = fderiv ℂ L p := by
  let v : ComplexPlane := (period, period)
  have hm : p + v ∈ Ω := (h.periodic p hp).1
  have ht : HasFDerivAt (fun q : ComplexPlane => q + v)
      (ContinuousLinearMap.id ℂ ComplexPlane) p :=
    (hasFDerivAt_id (𝕜 := ℂ) (x := p)).add_const v
  have hd := (h.holomorphic (p + v) hm).differentiableAt.hasFDerivAt.comp p ht
  have he : L =ᶠ[𝓝 p] L ∘ (fun q : ComplexPlane => q + v) := by
    filter_upwards [h.op.mem_nhds hp] with q hq
    exact (h.periodic q hq).2.2.symm
  change fderiv ℂ L (p + v) = fderiv ℂ L p
  simpa using (hd.congr_of_eventuallyEq he).fderiv.symm

private lemma em_axis_periodic {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, f ((x : ℂ) + period) = f x) :
    Function.Periodic (fun z : ℂ => f (z.re : ℂ)) (period : ℂ) := by
  intro z
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_add]
  exact hf z.re

private lemma em_axis_mean (E G R D : ℂ → ℂ) (α : ℝ)
    (hg : ∀ x : ℝ, G ((x : ℂ) + period) = G x)
    (hr : ∀ x : ℝ, R ((x : ℂ) + period) = R x)
    (hd : ∀ x : ℝ, HasDerivAt G (D x) (x : ℂ))
    (he : ∀ x : ℝ, D x = E x + backward R α x)
    (hcd : Continuous (fun x : ℝ => D x))
    (hcr : Continuous (fun x : ℝ => R x)) :
    MeanZero E := by
  have hcs : Continuous (fun x : ℝ => R ((x : ℂ) - α)) := by
    have ht : Continuous (fun x : ℝ => x - α) :=
      continuous_id.sub continuous_const
    simpa only [Function.comp_def, Complex.ofReal_sub] using hcr.comp ht
  have hce : Continuous (fun x : ℝ => E x) := by
    have heq : (fun x : ℝ => E x) =
        (fun x : ℝ => D x - (R x - R ((x : ℂ) - α))) := by
      funext x
      rw [he x, backward, add_sub_cancel_right]
    rw [heq]
    exact hcd.sub (hcr.sub hcs)
  refine zero_euler_mean_of_periodic_action E (fun z => G z.re) α
    (em_axis_periodic hg) (fun z => R z.re) (em_axis_periodic hr) ?_ hce ?_
  · intro x
    simpa only [he x, backward, Complex.ofReal_re, Complex.sub_re,
      Complex.ofReal_sub] using em_real_deriv (hd x)
  · simpa only [Complex.ofReal_re] using hcr

theorem generated_mean_zero {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℂ → ℂ} {α s : ℝ} (h : Generating F U Ω L)
    (hs : 0 < s) (hc : CutoffLift s V) (hfit : fits Ω V α s) :
    MeanZero (euler L V α) := by
  obtain ⟨ha, hdeg, _⟩ := cutoff_lift_laws hc
  have hv : ∀ z : ℂ, HasDerivAt V (deriv V z) z :=
    fun z => (ha z (mem_univ z)).differentiableAt.hasDerivAt
  have hcv : Continuous V :=
    continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt
  have hcvd : Continuous (deriv V) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ha z (mem_univ z)).deriv.continuousAt
  have hdper : ∀ z : ℂ, deriv V (z + period) = deriv V z := by
    intro z
    have ht := em_shift_deriv z (period : ℂ) (hv (z + period))
    have heq : (fun w : ℂ => V (w + period)) =
        (fun w : ℂ => V w + period) := funext hdeg
    rw [heq] at ht
    exact ht.unique ((hv z).add_const (period : ℂ))
  let P : ℂ → ComplexPlane := fun z => (V z, V (z + α))
  let G : ℂ → ℂ := fun z => L (P z)
  let D : ℂ → ℂ := fun z =>
    fderiv ℂ L (P z) (deriv V z, deriv V (z + α))
  let R : ℂ → ℂ := fun z =>
    fderiv ℂ L (P z) (0, deriv V (z + α))
  have hmem : ∀ x : ℝ, P x ∈ Ω := by
    intro x
    exact hfit (x : ℂ) (by simpa [strip] using hs.le)
  have hpper : ∀ z : ℂ,
      P (z + period) = P z + ((period : ℂ), (period : ℂ)) := by
    intro z
    change (V (z + period), V (z + period + α)) =
      (V z + period, V (z + α) + period)
    rw [add_right_comm z (period : ℂ) (α : ℂ), hdeg, hdeg]
  have hg : ∀ x : ℝ, G ((x : ℂ) + period) = G x := by
    intro x
    change L (P ((x : ℂ) + period)) = L (P x)
    rw [hpper]
    exact (h.periodic (P x) (hmem x)).2.2
  have hr : ∀ x : ℝ, R ((x : ℂ) + period) = R x := by
    intro x
    dsimp only [R]
    rw [hpper, em_fderiv_period h (P x) (hmem x),
      add_right_comm (x : ℂ) (period : ℂ) (α : ℂ), hdper]
  have hpder : ∀ z : ℂ,
      HasDerivAt P (deriv V z, deriv V (z + α)) z := by
    intro z
    exact em_pair_deriv (hv z) (em_shift_deriv z (α : ℂ) (hv (z + α)))
  have hd : ∀ x : ℝ, HasDerivAt G (D x) (x : ℂ) := by
    intro x
    exact (h.holomorphic (P x) (hmem x)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (x : ℂ) (hpder x)
  have he : ∀ x : ℝ, D x = euler L V α x + backward R α x := by
    intro x
    have hm : P ((x : ℂ) - α) ∈ Ω := by
      simpa only [Complex.ofReal_sub] using hmem (x - α)
    have h₀ := (h.holomorphic (P x) (hmem x)).differentiableAt
    have h₁ := (h.holomorphic (P ((x : ℂ) - α)) hm).differentiableAt
    dsimp only [D, backward, R]
    rw [em_fderiv_apply h₀, em_fderiv_apply h₀, em_fderiv_apply h₁]
    simp only [P, euler, sub_add_cancel]
    ring
  have ht : Continuous (fun z : ℂ => z + α) :=
    continuous_id.add continuous_const
  have hcp : Continuous P := hcv.prodMk (hcv.comp ht)
  have hcf : Continuous (fun x : ℝ => fderiv ℂ L (P x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have houter : ContinuousAt (fun z : ℂ => fderiv ℂ L (P z)) (x : ℂ) :=
      (h.holomorphic (P x) (hmem x)).fderiv.continuousAt.comp hcp.continuousAt
    have hi : ContinuousAt (fun y : ℝ => (y : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt
    exact houter.comp hi
  have hc₀ : Continuous (fun x : ℝ => deriv V x) :=
    hcvd.comp Complex.continuous_ofReal
  have hc₁ : Continuous (fun x : ℝ => deriv V ((x : ℂ) + α)) :=
    (hcvd.comp ht).comp Complex.continuous_ofReal
  have hzero : Continuous (fun _ : ℝ => (0 : ℂ)) := continuous_const
  have hcd : Continuous (fun x : ℝ => D x) :=
    hcf.clm_apply (hc₀.prodMk hc₁)
  have hcr : Continuous (fun x : ℝ => R x) :=
    hcf.clm_apply (hzero.prodMk hc₁)
  exact em_axis_mean (euler L V α) G R D α hg hr hd he hcd hcr

end TwistBand
