-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectSymmetricH
public import TwistBand.ProjectSymmetricI
public import TwistBand.ProjectSymPoly
public import TwistBand.ProjectInputMean

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral
open scoped ComplexConjugate

theorem output_field {α d d' η w D r r' : ℝ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {Q K : ℕ}
    (h : DivisionData A H I α d η K Q)
    (hw : 0 < w) (hr : 0 ≤ r) (hD : d ≤ D) (hd : d' < d)
    (ha : Joint.Field α r D A) :
    Joint.Field α r' d' (out w (K*Q) H) ∧ vanishes (out w (K*Q) H) α d' := by
  obtain ⟨han,hper⟩ := polynomial_regular (r:=r') h w
  have sub : Joint.closedBox α r' d' ⊆ Joint.closedBox α r' d :=
    fun _ hz => ⟨hz.1,hz.2.trans hd.le⟩
  refine ⟨⟨han.mono sub,fun t _ => hper t,?_⟩,fun _ _ => polynomial_mean _ _⟩
  intro z hz
  unfold out
  apply polynomial_symmetry
  intro n hn
  obtain ⟨hret,hneg⟩ := retained_mode hn
  have hi := constant_symmetry h hr hD ha hn hneg
  have hs := mode_symmetry h hr hD ha hret.1 hn hneg hi (hz.2.trans_lt hd)
  rw [factor_symmetry hw,hs,map_mul]
  rfl

end Projected

end TwistBand
