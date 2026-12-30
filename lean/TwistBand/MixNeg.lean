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

private lemma mixNeg_mem {z : ComplexPlane} (hz : z ∈ closedBox α r d) :
    (-z.1, z.2) ∈ closedBox α r d := by
  refine ⟨?_, hz.2⟩
  change |(-z.1).im| ≤ r
  rw [Complex.neg_im, abs_neg]
  exact hz.1

private lemma mixNeg_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun w : ComplexPlane => (-w.1, w.2)) z := by
  let f : ComplexPlane →L[ℂ] ComplexPlane :=
    (-(ContinuousLinearMap.fst ℂ ℂ ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  change AnalyticAt ℂ (⇑f) z
  apply ContinuousLinearMap.analyticAt

private lemma mixNeg_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  exact hg.comp hf

theorem reflect_field (h : Field α r d A) : Field α r d (Projected.reflection A) := by
  constructor
  · intro z hz
    have ha := h.analytic (-z.1, z.2) (mixNeg_mem hz)
    have hc := mixNeg_comp (g := Function.uncurry A) (mixNeg_analytic z) ha
    first
    | exact hc
    | exact hc.neg
  · intro t ht y
    have hp := h.per t ht (-y - (period : ℂ))
    change A (-y - (period : ℂ) + (period : ℂ)) t =
      A (-y - (period : ℂ)) t at hp
    rw [sub_add_cancel] at hp
    have hy : -(y + (period : ℂ)) = -y - (period : ℂ) := by
      abel
    simp only [sectionAt, Projected.reflection, hy, ← hp]
  · intro z hz
    have hr : A (conj (-z.1)) (conj z.2) = conj (A (-z.1) z.2) :=
      h.real (-z.1, z.2) (mixNeg_mem hz)
    rw [map_neg] at hr
    simp only [Projected.reflection, map_neg, hr]

end Joint

end TwistBand
