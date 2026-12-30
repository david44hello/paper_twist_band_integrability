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
theorem field_compose (hV : Shape α r d V) (hw : Field α a d w)
    (hb : ∀ z ∈ closedBox α a d, ‖w z.1 z.2‖ ≤ b) (hs : a+b ≤ r) :
    Shape α a d (fun y t => V (y+w y t) t) ∧ Shape α a d (fun y t => y+w y t) := by
  let g : Trial := fun y t => y + w y t
  let G : ComplexPlane → ComplexPlane := fun z => (g z.1 z.2, z.2)
  have hmaps : MapsTo G (closedBox α a d) (closedBox α r d) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    change |(z.1 + w z.1 z.2).im| ≤ r
    rw [Complex.add_im]
    calc
      |z.1.im + (w z.1 z.2).im| ≤ |z.1.im| + |(w z.1 z.2).im| :=
        abs_add_le _ _
      _ ≤ a + b :=
        add_le_add hz.1 ((Complex.abs_im_le_norm _).trans (hb z hz))
      _ ≤ r := hs
  have hg : Shape α a d g := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hfst : AnalyticAt ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) z := by
        apply ContinuousLinearMap.analyticAt
      exact hfst.add (hw.analytic z hz)
    · intro z hz
      have hp : w (z.1 + period) z.2 = w z.1 z.2 :=
        hw.per z.2 hz.2 z.1
      change z.1 + (period : ℂ) + w (z.1 + period) z.2 =
        z.1 + w z.1 z.2 + period
      rw [hp, add_right_comm]
    · intro z hz
      change conj z.1 + w (conj z.1) (conj z.2) =
        conj (z.1 + w z.1 z.2)
      rw [hw.real z hz, map_add]
  refine ⟨⟨?_, ?_, ?_⟩, hg⟩
  · intro z hz
    have hsnd : AnalyticAt ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
      apply ContinuousLinearMap.analyticAt
    have hG : AnalyticAt ℂ G z := by
      first
      | exact (hg.analytic z hz).prodMk hsnd
      | exact (hg.analytic z hz).prod hsnd
    have houter : AnalyticAt ℂ (Function.uncurry V) (G z) :=
      hV.analytic (G z) (hmaps hz)
    change AnalyticAt ℂ ((Function.uncurry V) ∘ G) z
    apply AnalyticAt.comp <;> assumption
  · intro z hz
    change V (g (z.1 + period) z.2) z.2 =
      V (g z.1 z.2) z.2 + period
    rw [hg.degree z hz]
    exact hV.degree (G z) (hmaps hz)
  · intro z hz
    change V (g (conj z.1) (conj z.2)) (conj z.2) =
      conj (V (g z.1 z.2) z.2)
    rw [hg.real z hz]
    exact hV.real (G z) (hmaps hz)

end Joint

end TwistBand
