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
theorem under_change {u : ℝ → ℝ} {α r d δ r' d' e : ℝ} {V W : Trial}
    (hr : r' ≤ r) (hd : d' ≤ d) (hc : close u α r d δ V)
    (h : change α r' d' e V W) : close u α r' d' (δ+e) W := by
  intro z hz
  have hz' : z ∈ closedBox α r d :=
    ⟨le_trans hz.1 hr, le_trans hz.2 hd⟩
  obtain ⟨hv, hs⟩ := hc z hz'
  obtain ⟨hw, ht⟩ := h z hz
  have tri {a b c : ℂ} (hab : ‖a - b‖ ≤ e) (hbc : ‖b - c‖ ≤ δ) :
      ‖a - c‖ ≤ δ + e := by
    calc
      ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
        simpa only [dist_eq_norm] using dist_triangle a b c
      _ ≤ e + δ := add_le_add hab hbc
      _ = δ + e := add_comm e δ
  exact ⟨tri hw hv, tri ht hs⟩

end Joint

end TwistBand
