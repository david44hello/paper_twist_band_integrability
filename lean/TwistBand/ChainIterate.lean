-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem iterate_data {U : Set ℂ} {T : ℂ → Vec → Vec} (h : MapData q r U T)
    (n : ℕ) : valid q r U (iterate T n) := by
  have hr : 0 ≤ r := h.radius.le
  induction n with
  | zero =>
      change valid q r U (fun _ => (0 : Vec))
      constructor
      · intro y hy
        constructor
        · simp [fixed, total, integrate]
        · exact size.const (z := 0) (b := r) q (by simpa using hr)
      · intro j y hy
        change AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) y
        apply analyticAt_const
  | succ n ih =>
      have hstep : iterate T (n+1) = fun y => T y (iterate T n y) := by
        funext y
        exact Function.iterate_succ_apply' (T y) n (0 : Vec)
      have hinput : ∀ y ∈ U, fixed q (iterate T n y) ∧
          size q (iterate T n y) (4*r) := by
        intro y hy
        obtain ⟨hf, hs⟩ := ih.1 y hy
        exact ⟨hf, hs.mono hr (by linarith only [hr])⟩
      rw [hstep]
      constructor
      · intro y hy
        obtain ⟨hf, hs⟩ := hinput y hy
        obtain ⟨hf', hs'⟩ := h.maps y hy (iterate T n y) hf hs
        exact ⟨hf', hs'.mono (by linarith only [hr]) (by linarith only [hr])⟩
      · intro j y hy
        obtain ⟨hf, hs⟩ := hinput y hy
        exact h.an y hy (z := y) id (iterate T n) rfl
          (by apply analyticAt_id) hf hs (fun i => ih.2 i y hy) j

end Chain

end TwistBand
