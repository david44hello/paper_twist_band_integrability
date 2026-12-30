-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.LimitPassing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem limit_close {α r d δ : ℝ} {V : ℕ → Trial} {W : Trial} {u : ℝ → ℝ}
    (hn : ∀ j, close u α r d δ (V j))
    (hc : ∀ z ∈ closedBox α r d, Tendsto (fun j => V j z.1 z.2) atTop (𝓝 (W z.1 z.2)) ∧
      Tendsto (fun j => slope (V j) z.1 z.2) atTop (𝓝 (slope W z.1 z.2))) :
    close u α r d δ W := by
  intro z hz
  obtain ⟨hv, hs⟩ := hc z hz
  constructor
  · exact le_of_tendsto (hv.sub_const (Complex.ofReal (u z.1.re))).norm
      (Eventually.of_forall fun j => (hn j z hz).1)
  · exact le_of_tendsto (hs.sub_const (Complex.ofReal (deriv u z.1.re))).norm
      (Eventually.of_forall fun j => (hn j z hz).2)

end Joint

end TwistBand
