-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.ProjectSlice
public import TwistBand.StripInversionData
public import TwistBand.JetLift
public import TwistBand.FieldDifference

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

private lemma delta_box (hd : 0 ≤ d) (hh : a+d ≤ r)
    {z : ComplexPlane} (hz : z ∈ closedBox α a d) :
    z ∈ closedBox α r d ∧ (z.1+z.2,z.2) ∈ closedBox α r d := by
  rcases hz with ⟨hy, ht⟩
  have him : |z.2.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans ht
  have har : a ≤ r := (le_add_of_nonneg_right hd).trans hh
  refine ⟨⟨hy.trans har, ht⟩, ⟨?_, ht⟩⟩
  change |(z.1 + z.2).im| ≤ r
  rw [Complex.add_im]
  exact (abs_add_le _ _).trans ((add_le_add hy him).trans hh)

private lemma delta_shift_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun p : ComplexPlane => (p.1+p.2,p.2)) z := by
  let S : ComplexPlane →L[ℂ] ComplexPlane :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ)
  change AnalyticAt ℂ S z
  apply ContinuousLinearMap.analyticAt

private lemma delta_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun p => g (f p)) z := by
  exact hg.comp hf

theorem raw_delta (h : Field α r d w) (hd : 0 ≤ d) (hh : a+d ≤ r) :
    Field α a d (fun y t => Phase.delta t (sectionAt w t) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz₀, hz₁⟩ := delta_box hd hh hz
    have ha₀ := h.analytic z hz₀
    have ha₁ := h.analytic (z.1+z.2,z.2) hz₁
    have hs := delta_shift_analytic z
    have hc := delta_comp (g := Function.uncurry w) hs ha₁
    exact hc.sub ha₀
  · intro t ht y
    have hp : ∀ x : ℂ, w (x + (period : ℂ)) t = w x t :=
      h.per t ht
    change w (y + (period : ℂ) + t) t - w (y + (period : ℂ)) t =
      w (y + t) t - w y t
    rw [add_right_comm y (period : ℂ) t, hp (y + t), hp y]
  · intro z hz
    obtain ⟨hz₀, hz₁⟩ := delta_box hd hh hz
    change w (conj z.1 + conj z.2) (conj z.2) - w (conj z.1) (conj z.2) =
      conj (w (z.1 + z.2) z.2 - w z.1 z.2)
    rw [← map_add, map_sub]
    exact congrArg₂ (fun x y : ℂ => x - y)
      (h.real (z.1+z.2,z.2) hz₁) (h.real z hz₀)

end Joint

end TwistBand
