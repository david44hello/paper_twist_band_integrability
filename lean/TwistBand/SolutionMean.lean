-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Spectral

theorem solution_mean {α r : ℝ} {f : Fn} (hr : 0 < r) (hf : StripFunction r f)
    (hcoef : ∀ n : ℤ, coefficient (row (solution α f) 0) n =
       coefficient (row f 0) n / symbol α n) :
    MeanZero (solution α f) := by
  have hzero : symbol α 0 = 0 := by
    simp [symbol, Divisors.multiplier, wave]
  have h := hcoef 0
  rw [hzero, div_zero] at h
  have hp : 0 < period := by
    unfold period
    positivity
  have hp' : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne'
  unfold coefficient at h
  unfold MeanZero
  simpa [row, wave] using (div_eq_iff hp').mp h

theorem solution_l2 {α r B : ℝ} {f : Fn}
    (hsol : StripFunction r (solution α f))
    (h2 : l2control α f r B)
    (hcoef : ∀ v : ℝ, |v| ≤ r → ∀ n : ℤ, coefficient (row (solution α f) v) n =
       coefficient (row f v) n / symbol α n)
    (hparseval : ∀ v : ℝ, |v| ≤ r →
       HasSum (fun n : ℤ => ‖coefficient (row (solution α f) v) n‖ ^ 2) (rowPower 2 (solution α f) v)) :
    rowBound 2 (solution α f) r B := by
  intro v hv
  apply le_of_tendsto (hparseval v hv)
  filter_upwards with s
  change (∑ n ∈ s, ‖coefficient (row (solution α f) v) n‖ ^ 2) ≤ B ^ 2
  simp only [hcoef v hv]
  exact h2 v hv s

end TwistBand
