-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainContract
public import TwistBand.ChainUnif

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain

theorem fixed_point {q : ℕ} {r : ℝ} {U : Set ℂ} {T : ℂ → Vec → Vec}
    (h : MapData q r U T) :
    ∃ W : ℂ → Vec, valid q r U W ∧ ∀ y ∈ U, T y (W y) = W y ∧
      ∀ D, fixed q D → size q D r → T y D = D → D = W y := by
  have hv := iterate_data h
  obtain ⟨W,hw⟩ := uniform_iterate h hv (iterate_decay h (contract h) hv)
  exact ⟨W,finish h hw⟩

end Chain

end TwistBand
