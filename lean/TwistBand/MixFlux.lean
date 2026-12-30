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
theorem flux_compose (hA : Raw α r d A) (hw : Field α a d w)
    (hb : ∀ z ∈ closedBox α a d, ‖w z.1 z.2‖ ≤ b) (hs : a+b ≤ r) :
    Raw α a d (fun y t => A (y+w y t) t) := by
  let g : ComplexPlane → ComplexPlane := fun z => (z.1 + w z.1 z.2, z.2)
  have hmem : ∀ z ∈ closedBox α a d, g z ∈ closedBox α r d := by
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
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hfst : AnalyticAt ℂ (fun p : ComplexPlane => p.1) z := by
      apply (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    have hsnd : AnalyticAt ℂ (fun p : ComplexPlane => p.2) z := by
      apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    have hwz : AnalyticAt ℂ (Function.uncurry w) z := hw.analytic z hz
    have hg : AnalyticAt ℂ g z := by
      first
      | exact (hfst.add hwz).prodMk hsnd
      | exact (hfst.add hwz).prod hsnd
    change AnalyticAt ℂ (Function.uncurry A ∘ g) z
    exact (hA.an (g z) (hmem z hz)).comp hg
  · intro z hz
    have hp : w (z.1 + period) z.2 = w z.1 z.2 :=
      hw.per z.2 hz.2 z.1
    change A (z.1 + period + w (z.1 + period) z.2) z.2 =
      A (z.1 + w z.1 z.2) z.2
    rw [hp, add_right_comm]
    exact hA.period_eq (g z) (hmem z hz)
  · intro z hz
    change A (conj z.1 + w (conj z.1) (conj z.2)) (conj z.2) =
      conj (A (z.1 + w z.1 z.2) z.2)
    rw [hw.real z hz, ← map_add]
    exact hA.real (g z) (hmem z hz)

end Joint

end TwistBand
