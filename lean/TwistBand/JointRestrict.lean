-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem shrink {u : ℝ → ℝ} {L : ComplexPlane → ℂ} {α r d δ r' d' e δ' e' : ℝ} {V : Trial}
    (hr : r' ≤ r) (hd : d' ≤ d) (hδ : δ ≤ δ') (he : e ≤ e')
    (hv : Shape α r d V) (hn : close u α r d δ V) (hs : small L α r d e V) :
    Shape α r' d' V ∧ close u α r' d' δ' V ∧ small L α r' d' e' V := by
  have hbox : closedBox α r' d' ⊆ closedBox α r d := by
    intro z hz
    exact ⟨le_trans hz.1 hr, le_trans hz.2 hd⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun z hz => hv.analytic z (hbox hz),
           fun z hz => hv.degree z (hbox hz),
           fun z hz => hv.real z (hbox hz)⟩
  · intro z hz
    obtain ⟨hval, hslope⟩ := hn z (hbox hz)
    exact ⟨hval.trans hδ, hslope.trans hδ⟩
  · intro z hz hmargin
    exact (hs z (hbox hz) (hmargin.trans hr)).trans he

end Joint

end TwistBand
