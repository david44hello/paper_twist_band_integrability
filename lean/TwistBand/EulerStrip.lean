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
open scoped ComplexConjugate

private lemma euler_coord_derivs {L : ComplexPlane → ℂ} {x X : ℂ}
    (hL : AnalyticAt ℂ L (x,X)) :
    HasDerivAt (fun a : ℂ => L (a,X)) (fderiv ℂ L (x,X) (1,0)) x ∧
    HasDerivAt (fun b : ℂ => L (x,b)) (fderiv ℂ L (x,X) (0,1)) X := by
  have hx : HasDerivAt (fun a : ℂ => (a,X)) ((1,0) : ComplexPlane) x := by
    first
    | exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x X)
    | exact (hasDerivAt_id' x).prod (hasDerivAt_const x X)
  have hX : HasDerivAt (fun b : ℂ => (x,b)) ((0,1) : ComplexPlane) X := by
    first
    | exact (hasDerivAt_const X x).prodMk (hasDerivAt_id' X)
    | exact (hasDerivAt_const X x).prod (hasDerivAt_id' X)
  have hd := hL.differentiableAt.hasFDerivAt
  constructor
  · exact hd.comp_hasDerivAt x hx
  · exact hd.comp_hasDerivAt X hX

private lemma euler_partial_analytic {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ L Ω)
    {p : ComplexPlane} (hp : p ∈ Ω) :
    AnalyticAt ℂ (fun q : ComplexPlane => L₁ L q.1 q.2) p ∧
    AnalyticAt ℂ (fun q : ComplexPlane => L₂ L q.1 q.2) p := by
  have hd : AnalyticAt ℂ (fderiv ℂ L) p := (ha p hp).fderiv
  have hev (v : ComplexPlane) :
      AnalyticAt ℂ (fun q => fderiv ℂ L q v) p := by
    have hv : AnalyticAt ℂ (fun _ : ComplexPlane => v) p := analyticAt_const
    first
    | exact hd.clm_apply hv
    | exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hd
  have he₁ : (fun q : ComplexPlane => fderiv ℂ L q (1,0)) =ᶠ[𝓝 p]
      (fun q => L₁ L q.1 q.2) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (euler_coord_derivs (x := q.1) (X := q.2) (ha q hq)).1.deriv.symm
  have he₂ : (fun q : ComplexPlane => fderiv ℂ L q (0,1)) =ᶠ[𝓝 p]
      (fun q => L₂ L q.1 q.2) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (euler_coord_derivs (x := q.1) (X := q.2) (ha q hq)).2.deriv.symm
  constructor
  · first
    | exact (hev (1,0)).congr he₁
    | exact (hev (1,0)).congr he₁.symm
  · first
    | exact (hev (0,1)).congr he₂
    | exact (hev (0,1)).congr he₂.symm

private lemma euler_shift_deriv {f g : ℂ → ℂ} {x p b : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (x+p))
    (he : (fun t => g (t+p)) =ᶠ[𝓝 x] (fun t => f t + b)) :
    deriv g (x+p) = deriv f x := by
  have hd : HasDerivAt (fun t => g (t+p)) (deriv g (x+p)) x := by
    simpa only [Function.comp_def, mul_one, one_mul] using
      hg.hasDerivAt.comp x ((hasDerivAt_id' x).add_const p)
  exact hd.deriv.symm.trans (he.deriv_eq.trans (hf.hasDerivAt.add_const b).deriv)

private lemma euler_reflect_deriv {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (conj x))
    (he : ∀ᶠ t in 𝓝 x, g (conj t) = conj (f t)) :
    deriv g (conj x) = conj (deriv f x) := by
  have hc : Continuous (fun t : ℂ => conj t) := continuous_star
  have ht : Tendsto (fun t : ℂ => conj t) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t htx
    change t ≠ x at htx
    change conj t ≠ conj x
    intro h
    apply htx
    simpa using congrArg (fun w : ℂ => conj w) h
  have h₁ : Tendsto (fun t : ℂ => slope g (conj x) (conj t))
      (𝓝[≠] x) (𝓝 (deriv g (conj x))) :=
    (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp ht
  have h₂ : Tendsto (fun t : ℂ => conj (slope f x t))
      (𝓝[≠] x) (𝓝 (conj (deriv f x))) :=
    (hc.tendsto (deriv f x)).comp
      (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  have he' : ∀ᶠ t in 𝓝[≠] x, g (conj t) = conj (f t) :=
    he.filter_mono nhdsWithin_le_nhds
  filter_upwards [he'] with t hte
  simp only [slope_def_field, hte, he.self_of_nhds, map_div₀, map_sub]

lemma euler_partial_laws {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    (L₁ L (x+period) (X+period) = L₁ L x X ∧
     L₂ L (x+period) (X+period) = L₂ L x X) ∧
    L₁ L (conj x) (conj X) = conj (L₁ L x X) ∧
    L₂ L (conj x) (conj X) = conj (L₂ L x X) := by
  have hm : ∀ᶠ q in 𝓝 (x,X), q ∈ Ω := h.op.mem_nhds hp
  have ch : Continuous (fun a : ℂ => (a,X)) := by fun_prop
  have cv : Continuous (fun b : ℂ => (x,b)) := by fun_prop
  have mh : ∀ᶠ a in 𝓝 x, (a,X) ∈ Ω := (ch.tendsto x).eventually hm
  have mv : ∀ᶠ b in 𝓝 X, (x,b) ∈ Ω := (cv.tendsto X).eventually hm
  have d := euler_coord_derivs (h.holomorphic (x,X) hp)
  have dp := euler_coord_derivs
    (h.holomorphic (x+period,X+period) (h.periodic (x,X) hp).1)
  have ds := euler_coord_derivs
    (h.holomorphic (conj x,conj X) (h.symmetric (x,X) hp).1)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine euler_shift_deriv (p := (period : ℂ)) (b := 0)
      d.1.differentiableAt dp.1.differentiableAt ?_
    filter_upwards [mh] with a ha
    simpa only [add_zero] using (h.periodic (a,X) ha).2.2
  · refine euler_shift_deriv (p := (period : ℂ)) (b := 0)
      d.2.differentiableAt dp.2.differentiableAt ?_
    filter_upwards [mv] with b hb
    simpa only [add_zero] using (h.periodic (x,b) hb).2.2
  · refine euler_reflect_deriv d.1.differentiableAt ds.1.differentiableAt ?_
    filter_upwards [mh] with a ha
    exact (h.symmetric (a,X) ha).2
  · refine euler_reflect_deriv d.2.differentiableAt ds.2.differentiableAt ?_
    filter_upwards [mv] with b hb
    exact (h.symmetric (x,b) hb).2

private lemma euler_analytic_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {g : E → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun y => g (f y)) z := by
  exact hg.comp hf

theorem generated_strip {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℂ → ℂ} {α s r : ℝ} (h : Generating F U Ω L)
    (hc : CutoffLift s V) (hfit : fits Ω V α r) :
    AnalyticOnNhd ℂ (euler L V α) (strip r) ∧
    (∀ z ∈ strip r, euler L V α (z+period) = euler L V α z) ∧
    ∀ z ∈ strip r, euler L V α (star z) = star (euler L V α z) := by
  have hlift := cutoff_lift_laws hc
  have ha (z : ℂ) : AnalyticAt ℂ V z := hlift.1 z (mem_univ z)
  have hp : ∀ z : ℂ, V (z+period) = V z + period := hlift.2.1
  have hs : ∀ z : ℂ, V (conj z) = conj (V z) := hc.1
  have hback (z : ℂ) (hz : z ∈ strip r) : (V (z-α),V z) ∈ Ω := by
    have hz' : z - (α : ℂ) ∈ strip r := by
      simpa [strip] using hz
    simpa only [sub_add_cancel] using hfit (z-α) hz'
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h₁ := (euler_partial_analytic h.op h.holomorphic (hfit z hz)).1
    have h₂ := (euler_partial_analytic h.op h.holomorphic (hback z hz)).2
    have ap : AnalyticAt ℂ (fun y : ℂ => y + (α : ℂ)) z :=
      analyticAt_id.add analyticAt_const
    have am : AnalyticAt ℂ (fun y : ℂ => y - (α : ℂ)) z :=
      analyticAt_id.sub analyticAt_const
    have avp : AnalyticAt ℂ (fun y : ℂ => V (y+α)) z :=
      euler_analytic_comp (g := V) ap (ha (z+α))
    have avm : AnalyticAt ℂ (fun y : ℂ => V (y-α)) z :=
      euler_analytic_comp (g := V) am (ha (z-α))
    have af : AnalyticAt ℂ (fun y : ℂ => (V y,V (y+α))) z := by
      first
      | exact (ha z).prodMk avp
      | exact (ha z).prod avp
    have ab : AnalyticAt ℂ (fun y : ℂ => (V (y-α),V y)) z := by
      first
      | exact avm.prodMk (ha z)
      | exact avm.prod (ha z)
    have a₁ := euler_analytic_comp
      (g := fun q : ComplexPlane => L₁ L q.1 q.2) af h₁
    have a₂ := euler_analytic_comp
      (g := fun q : ComplexPlane => L₂ L q.1 q.2) ab h₂
    exact (ha z).deriv.mul (a₁.add a₂)
  · intro z hz
    have hd : deriv V (z+period) = deriv V z :=
      euler_shift_deriv (f := V) (g := V) (x := z)
        (p := (period : ℂ)) (b := (period : ℂ))
        (ha z).differentiableAt (ha (z+period)).differentiableAt
        (Eventually.of_forall hp)
    have h₁ := (euler_partial_laws h (hfit z hz)).1.1
    have h₂ := (euler_partial_laws h (hback z hz)).1.2
    have ep : z + (period : ℂ) + (α : ℂ) = z + α + period := by ring
    have em : z + (period : ℂ) - (α : ℂ) = z - α + period := by ring
    unfold euler
    rw [hd, ep, em, hp z, hp (z+α), hp (z-α), h₁, h₂]
  · intro z hz
    have hd : deriv V (conj z) = conj (deriv V z) :=
      euler_reflect_deriv (f := V) (g := V) (x := z)
        (ha z).differentiableAt (ha (conj z)).differentiableAt
        (Eventually.of_forall hs)
    have h₁ := (euler_partial_laws h (hfit z hz)).2.1
    have h₂ := (euler_partial_laws h (hback z hz)).2.2
    have ep : conj z + (α : ℂ) = conj (z + (α : ℂ)) := by simp
    have em : conj z - (α : ℂ) = conj (z - (α : ℂ)) := by simp
    change euler L V α (conj z) = conj (euler L V α z)
    unfold euler
    rw [hd, ep, em, hs z, hs (z+α), hs (z-α), h₁, h₂, map_mul, map_add]

end TwistBand
