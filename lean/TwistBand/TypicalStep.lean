-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TypicalCover
public import TwistBand.TypicalSum
public import TwistBand.TypicalFull

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Typical
open scoped ENNReal

/-- A cover by n+1 intervals suffices. The two intervals at the ends
of the period are each counted at their full length. -/
theorem fail_size {Q : ℕ} {c : ℝ} (hQ : 0 < Q) (hc : 0 < c) (hc1 : c ≤ 1) :
    volume (fail Q c) ≤ ENNReal.ofReal (4*c) := by
  have sub : fail Q c ⊆ ⋃ m : ℕ, bad (m+1) Q c := by
    rintro α ⟨hα,h⟩
    by_contra hx
    apply h
    intro n hn z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact le_of_not_gt (fun hlt => hx (mem_iUnion.mpr ⟨m,hα,z,hlt⟩))
  exact (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun _ => bad_size (Nat.succ_pos _) hQ hc hc1)).trans
      (bound_sum hQ hc)))

end Typical

/-- The almost-everywhere assertion of Section 6 for the fixed
exponent two, on one full period. -/
theorem typical_steps : ∀ᵐ α ∂volume.restrict (Ico 0 period),
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧ Typical.good Q c α :=
  Typical.almost_all (fun _ hQ _ hc h1 => Typical.fail_size hQ hc h1)

end TwistBand
