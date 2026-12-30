-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

private lemma slab_slice_analytic
    (han : AnalyticOnNhd ℂ (Function.uncurry W) (closedBox α r d))
    (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt W t) (strip r) := by
  intro z hz
  have houter : AnalyticAt ℂ (Function.uncurry W) (z,t) :=
    han (z,t) ⟨hz, ht⟩
  have hinner : AnalyticAt ℂ (fun x : ℂ => (x,t)) z := by
    first
    | exact analyticAt_id.prodMk analyticAt_const
    | exact analyticAt_id.prod analyticAt_const
    | fun_prop
  change AnalyticAt ℂ (Function.uncurry W ∘ (fun x : ℂ => (x,t))) z
  apply AnalyticAt.comp <;> assumption

open Phase Phase.Step Slab in
private lemma slab_increment_eq (L : ComplexPlane → ℂ) (V A R w : Trial) (t : ℂ) :
    (phaseAt L V A R w t).D = sectionAt (increment w) t := by
  funext z
  change (phaseAt L V A R w t).D z = Phase.delta t (sectionAt w t) z
  first
  | rw [D_same] <;> rfl
  | simp only [phaseAt, Phase.Step.D, Phase.Step.g, Phase.delta, sectionAt] <;> ring
  | rfl

theorem slab_data (h : Patch L Ω γ K V α r' d a M)
    (he : Errors L α r' d s e V A R)
    (hc : Raw α (r+6*a) d (coeffAt L V))
    (hr : 0 < r) (ha : 0 < a) (hs : a ≤ s) (he0 : 0 < e)
    (hk : 1 ≤ k) (htiny : k*s*e ≤ a/16)
    (hdom : r+8*a ≤ r') (hd : d ≤ a/16) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hw : AnalyticOnNhd ℂ (sectionAt w t) (strip (r+6*a)))
    (hu : supBound (sectionAt w t) (r+6*a) (k*s*e))
    (hD : AnalyticOnNhd ℂ (sectionAt (increment w) t) (strip (r+4*a)) ∧
        Function.Periodic (sectionAt (increment w) t) (period:ℂ))
    (hb : rowBound 2 (sectionAt (increment w) t) (r+4*a) (k*s^2*e)) :
    Slab.Data (phaseAt L V A R w t) Ω r a s e M k := by
  have him : |t.im| ≤ a/16 := by
    have hnorm := Complex.abs_im_le_norm (t - (α : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hnorm
    exact hnorm.trans (ht.trans hd)
  have h6 : r+6*a ≤ r' := by
    linarith only [ha, hdom]
  have hsub8 : strip (r+8*a) ⊆ strip r' := by
    intro z hz
    change |z.im| ≤ r+8*a at hz
    exact hz.trans hdom
  have hsub6 : strip (r+6*a) ⊆ strip r' := by
    intro z hz
    change |z.im| ≤ r+6*a at hz
    exact hz.trans h6
  have hshifted : ∀ z ∈ strip (r+6*a), z+t ∈ strip r' := by
    intro z hz
    change |z.im| ≤ r+6*a at hz
    change |(z+t).im| ≤ r'
    rw [Complex.add_im]
    apply (abs_add_le z.im t.im).trans
    linarith only [hz, him, ha, hdom]
  have hv := slab_slice_analytic h.lift.analytic ht
  have hA := Projected.slice_analytic he.flux ht
  have hR := Projected.slice_analytic he.residue ht
  have hcoef := slab_slice_analytic hc.an ht
  have hinc := slab_increment_eq L V A R w t
  refine {
    same := rfl
    hr := hr
    ha := ha
    hs := ha.trans_le hs
    he := he0
    hm := h.size
    hk := hk
    ha1 := hs
    tiny := htiny
    shift := him
    v := fun z hz => hv z (hsub8 hz)
    bound := ?_
    edge := ?_
    coef := ⟨hcoef, ?_⟩
    flux := ⟨fun z hz => hA z (hsub6 hz), he.flux.per t ht⟩
    rest := ⟨fun z hz => hR z (hsub6 hz), he.residue.per t ht⟩
    sizeA := ?_
    sizeR := ?_
    pair := ?_
    w := ⟨hw, hu⟩
    diff := ?_
    sizeD := ?_
  }
  · intro z hz
    exact (h.speed (z,t) ⟨hsub8 hz, ht⟩).2.1
  · intro z hz x hx hdist
    have hedge := h.edge (z,t) ⟨hsub8 hz, ht⟩ x (hsub8 hx) hdist
    exact ⟨hedge.1, hedge.2.1⟩
  · intro z hz
    have hdist : ‖(z+t)-(z+t)‖ ≤ 2*a := by
      rw [sub_self, norm_zero]
      positivity
    have hedge := h.edge (z,t) ⟨hsub6 hz, ht⟩ (z+t) (hshifted z hz) hdist
    exact hedge.2.2.2.2.1
  · intro y hy
    exact he.sizeA t ht y (hy.trans h6)
  · intro y hy
    exact he.sizeR t ht y (hy.trans h6)
  · intro z hz
    change |z.im| ≤ r+4*a at hz
    have hz' : |z.im| ≤ r' := by
      linarith only [hz, ha, hdom]
    have hmargin : |z.im| + |t.im| ≤ r' := by
      linarith only [hz, him, ha, hdom]
    exact he.eqn (z,t) ⟨hz', ht⟩ hmargin
  · rw [hinc]
    exact hD
  · rw [hinc]
    exact hb

end Joint

end TwistBand
