-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss
theorem continuous_sum {q : ℕ} {d : ℝ} (hq : 0 < q) (hd : 0 < d) (hs : d ≤ period/q)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f period) (h0 : ∀ x, 0 ≤ f x)
    (x : ℝ) :
    ∑ j ∈ Finset.range q, (∫ y in x+j*(period/q)..x+j*(period/q)+d, f y) ≤
      ∫ y in (0:ℝ)..period, f y := by
  let a : ℕ → ℝ := fun j => x + (j : ℝ) * (period / q)
  have hint (u v : ℝ) : IntervalIntegrable f volume u v :=
    hc.intervalIntegrable u v
  have hsum (n : ℕ) :
      ∑ j ∈ Finset.range n, (∫ y in a j..a j + d, f y) ≤
        ∫ y in x..a n, f y := by
    induction n with
    | zero =>
        simp [a]
    | succ n ih =>
        have hle : a n + d ≤ a n.succ := by
          simp only [a, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact add_le_add le_rfl hs
        have hgap : 0 ≤ ∫ y in a n + d..a n.succ, f y :=
          intervalIntegral.integral_nonneg hle (fun y _ => h0 y)
        rw [Finset.sum_range_succ]
        calc
          _ ≤ (∫ y in x..a n, f y) + (∫ y in a n..a n + d, f y) :=
            add_le_add ih le_rfl
          _ = ∫ y in x..a n + d, f y :=
            intervalIntegral.integral_add_adjacent_intervals
              (hint x (a n)) (hint (a n) (a n + d))
          _ ≤ (∫ y in x..a n + d, f y) +
              (∫ y in a n + d..a n.succ, f y) :=
            le_add_of_nonneg_right hgap
          _ = ∫ y in x..a n.succ, f y :=
            intervalIntegral.integral_add_adjacent_intervals
              (hint x (a n + d)) (hint (a n + d) (a n.succ))
  have hq' : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hend : a q = x + period := by
    dsimp [a]
    rw [mul_comm (q : ℝ), div_mul_cancel₀ _ hq']
  have htrans : (∫ y in period..x + period, f y) =
      ∫ y in (0 : ℝ)..x, f y := by
    have heq : (fun y : ℝ => f (y + period)) = f :=
      funext (fun y => hp y)
    calc
      _ = ∫ y in (0 : ℝ)..x, f (y + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = ∫ y in (0 : ℝ)..x, f y := by
        rw [heq]
  have hperiod : (∫ y in x..x + period, f y) =
      ∫ y in (0 : ℝ)..period, f y := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 x) (hint x (x + period))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 period) (hint period (x + period))
    rw [htrans] at h₂
    linarith only [h₁, h₂]
  have h := hsum q
  rw [hend, hperiod] at h
  exact h

end Sample

end TwistBand
