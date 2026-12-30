-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
open scoped ComplexConjugate

private lemma weight_mem_add {z : ℂ} {r : ℝ}
    (hz : z ∈ strip r) (a : ℝ) :
    z + (a : ℂ) ∈ strip r := by
  simpa [strip] using hz

private lemma weight_horizontal_deriv {f : Fn} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (deriv f z) (0 : ℝ) := by
  have hi : HasFDerivAt (fun t : ℝ => z + (t : ℂ))
      Complex.ofRealCLM (0 : ℝ) :=
    Complex.ofRealCLM.hasFDerivAt.const_add z
  have hd : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ)
      (z + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]
    exact hf.hasFDerivAt.restrictScalars ℝ
  have hc := (hd.comp (0 : ℝ) hi).hasDerivAt
  change HasDerivAt (fun t : ℝ => f (z + (t : ℂ)))
    (fderiv ℂ f z ((1 : ℝ) : ℂ)) (0 : ℝ) at hc
  rw [Complex.ofReal_one] at hc
  exact hc

private lemma weight_reflect_deriv {f g : Fn} {z : ℂ}
    (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g (conj z))
    (he : Filter.Eventually (fun t : ℝ =>
      g (conj (z + (t : ℂ))) = conj (f (z + (t : ℂ)))) (𝓝 (0 : ℝ))) :
    deriv g (conj z) = conj (deriv f z) := by
  have hc : HasDerivAt (fun t : ℝ => conj (f (z + (t : ℂ))))
      (conj (deriv f z)) (0 : ℝ) :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (weight_horizontal_deriv hf)
  have he' : (fun t : ℝ => g (conj z + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => conj (f (z + (t : ℂ)))) := by
    filter_upwards [he] with t ht
    simpa only [map_add, Complex.conj_ofReal] using ht
  exact (weight_horizontal_deriv hg).unique (hc.congr_of_eventuallyEq he')

private lemma weight_speed_period {V : Fn} {r : ℝ}
    (hV : LiftOn r V) {z : ℂ} (hz : z ∈ strip r) :
    deriv V (z + period) = deriv V z := by
  have hd := Phase.hasDerivAt_shift (period : ℂ) V z
    (hV.an _ (weight_mem_add hz period)).differentiableAt
  have he : Phase.shift (period : ℂ) V =
      (fun w => V w + (period : ℂ)) :=
    funext hV.period_eq
  rw [he] at hd
  exact hd.unique ((hV.an z hz).differentiableAt.hasDerivAt.add_const
    (period : ℂ))

private lemma weight_speed_real {V : Fn} {r : ℝ}
    (hV : LiftOn r V) {z : ℂ} (hz : z ∈ strip r) :
    deriv V (conj z) = conj (deriv V z) := by
  have hc : conj z ∈ strip r := by
    simpa [strip] using hz
  refine weight_reflect_deriv (hV.an z hz).differentiableAt
    (hV.an _ hc).differentiableAt ?_
  exact Eventually.of_forall fun t => hV.real _ (weight_mem_add hz t)

private lemma weight_slice_diff {G : ComplexPlane → ℂ}
    {i : ℂ → ComplexPlane} {z : ℂ}
    (hi : DifferentiableAt ℂ i z) (hg : AnalyticAt ℂ G (i z)) :
    DifferentiableAt ℂ (fun t => G (i t)) z := by
  exact hg.differentiableAt.comp z hi

private lemma weight_first_real {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁ L (conj x) (conj X) = conj (L₁ L x X) := by
  have hd : ∀ a b : ℂ, (a,b) ∈ Ω →
      DifferentiableAt ℂ (fun t => L (t,b)) a := by
    intro a b hab
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t,b)) a := by
      fun_prop
    exact weight_slice_diff hi (h.holomorphic _ hab)
  refine weight_reflect_deriv (f := fun t => L (t,X))
    (g := fun t => L (t,conj X)) (hd x X hp)
    (hd _ _ (h.symmetric _ hp).1) ?_
  have hc : Continuous (fun t : ℝ => (x + (t : ℂ),X)) := by
    fun_prop
  have hm : (fun t : ℝ => (x + (t : ℂ),X)) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) := by
    apply (h.op.preimage hc).mem_nhds
    simpa using hp
  filter_upwards [hm] with t ht
  change (x + (t : ℂ),X) ∈ Ω at ht
  exact (h.symmetric _ ht).2

private lemma weight_mixed_real {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L)
    (ha : AnalyticOnNhd ℂ (edgeD₁ L) Ω)
    {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁₂ L (conj x) (conj X) = conj (L₁₂ L x X) := by
  have hd : ∀ a b : ℂ, (a,b) ∈ Ω →
      DifferentiableAt ℂ (L₁ L a) b := by
    intro a b hab
    have hi : DifferentiableAt ℂ (fun t : ℂ => (a,t)) b := by
      fun_prop
    exact weight_slice_diff hi (ha _ hab)
  refine weight_reflect_deriv (f := L₁ L x) (g := L₁ L (conj x))
    (hd x X hp) (hd _ _ (h.symmetric _ hp).1) ?_
  have hc : Continuous (fun t : ℝ => (x,X + (t : ℂ))) := by
    fun_prop
  have hm : (fun t : ℝ => (x,X + (t : ℂ))) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) := by
    apply (h.op.preimage hc).mem_nhds
    simpa using hp
  filter_upwards [hm] with t ht
  change (x,X + (t : ℂ)) ∈ Ω at ht
  exact weight_first_real h ht

private lemma weight_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {g : E → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun y => g (f y)) z := by
  exact hg.comp hf

theorem weight_analytic {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {V : Fn} {α r M : ℝ} (h : Generating F U Ω L)
    (hM : 1 ≤ M) (hV : LiftOn r V) (hb : Bounds L Ω α r M V) :
    AnalyticOnNhd ℂ (coeff L V α) (strip r) ∧
    (∀ z ∈ strip r, coeff L V α (z+period) = coeff L V α z) ∧
    ∀ z ∈ strip r, coeff L V α (star z) = star (coeff L V α z) := by
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h₁ := edge_reg_first h hL
  have h₁₂ := edge_reg_second h h₁
  have hfit : ∀ z ∈ strip r, (V z,V (z+α)) ∈ Ω := by
    intro z hz
    have hd : ‖(z + (α : ℂ)) - (z + (α : ℂ))‖ ≤ M⁻¹ := by
      rw [sub_self, norm_zero]
      exact inv_nonneg.mpr (zero_le_one.trans hM)
    exact (hb.neighbor z hz _ (weight_mem_add hz α) hd).1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have ht : AnalyticAt ℂ (fun t : ℂ => t + (α : ℂ)) z := by
      exact (show AnalyticAt ℂ (fun t : ℂ => t) z from analyticAt_id).add
        (show AnalyticAt ℂ (fun _ : ℂ => (α : ℂ)) z from analyticAt_const)
    have hv := hV.an z hz
    have hw := hV.an _ (weight_mem_add hz α)
    have hshift : AnalyticAt ℂ (fun t : ℂ => V (t + α)) z :=
      weight_comp ht hw
    have hpair : AnalyticAt ℂ
        (fun t : ℂ => (V t,V (t + α))) z := by
      first
      | exact hv.prodMk hshift
      | exact hv.prod hshift
    have hm : AnalyticAt ℂ
        (fun t : ℂ => L₁₂ L (V t) (V (t + α))) z :=
      weight_comp hpair (h₁₂.1 _ (hfit z hz))
    exact (hv.deriv.mul (weight_comp ht hw.deriv)).mul hm
  · intro z hz
    have hw := weight_mem_add hz α
    have hp : L₁₂ L (V z + period) (V (z + α) + period) =
        L₁₂ L (V z) (V (z + α)) :=
      h₁₂.2 _ (hfit z hz)
    unfold coeff
    rw [add_right_comm z (period : ℂ) (α : ℂ),
      weight_speed_period hV hz, weight_speed_period hV hw,
      hV.period_eq z, hV.period_eq (z + α), hp]
  · intro z hz
    have hw := weight_mem_add hz α
    have ht : conj z + (α : ℂ) = conj (z + (α : ℂ)) := by
      rw [map_add, Complex.conj_ofReal]
    change coeff L V α (conj z) = conj (coeff L V α z)
    unfold coeff
    rw [ht, weight_speed_real hV hz, weight_speed_real hV hw,
      hV.real z hz, hV.real _ hw, weight_mixed_real h h₁.1 (hfit z hz),
      map_mul, map_mul]

end TwistBand
