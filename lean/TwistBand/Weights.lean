-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.BlockEstimate
public import TwistBand.ModeBound
public import TwistBand.Separated
public import TwistBand.SineGrid
public import TwistBand.WeightedBlocks

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Divisors

/-- A summable majorant for the inverse multipliers at every admissible scale.
The block sum uses a larger exponent than the sharp dyadic bound. -/
theorem weighted_divisors {α c τ : ℝ} (hc : 0 < c) (ht : 2 ≤ τ) :
    ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → test α c τ Q → weightedBound α C B Q := by
  obtain ⟨M,b,hm,hgrid⟩ := grid_bound_of_gap (α := α) hc ht (multiplier_sine α)
    (fun _ hQ h => separation_grid hc ht hQ h)
  obtain ⟨C,hC,hs⟩ := sum_of_blocks (α := α) hm (exponential_block b)
  exact ⟨C,b+2,hC,fun Q hQ h => hs Q hQ (hgrid Q hQ h)⟩

theorem weighted_scales {α : ℝ} (h : Admissible α) :
    ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧ weightedBound α C B Q := by
  obtain ⟨c,τ,hc,hτ,hscale⟩ := h
  obtain ⟨C,B,hC,hb⟩ := weighted_divisors (α := α) hc hτ
  refine ⟨C,B,hC,?_⟩
  intro N
  obtain ⟨Q,hQ,ht⟩ := hscale N
  exact ⟨Q,hQ,hb Q (Nat.zero_le N |>.trans_lt hQ) ht⟩

end TwistBand
