-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Words

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open scoped ENNReal

theorem dim_of_normalized_steps (E : Set ℝ) (he : dimH E ≤ (1 / 2 : ℝ≥0∞))
    (hcover : ∀ α : ℝ, ¬Admissible α → Irrational (α/period) → Int.fract (α/period) ∈ E) :
    dimH {α : ℝ | ¬Admissible α} ≤ (1 / 2 : ℝ≥0∞) := by
  have hp : period ≠ 0 := by
    unfold period
    positivity
  have hLip (k : ℤ) :
      LipschitzWith ⟨|period|, abs_nonneg _⟩
        (fun x : ℝ => (x + (k : ℝ)) * period) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_of_eq
    change dist ((x + (k : ℝ)) * period) ((y + (k : ℝ)) * period) =
      |period| * dist x y
    rw [Real.dist_eq, Real.dist_eq, ← abs_mul]
    exact congrArg (fun t : ℝ => |t|) (by ring)
  let S : ℚ ⊕ ℤ → Set ℝ := Sum.elim
    (fun q : ℚ => {(q : ℝ) * period})
    (fun k : ℤ => (fun x : ℝ => (x + (k : ℝ)) * period) '' E)
  have hsub : {α : ℝ | ¬Admissible α} ⊆ ⋃ i, S i := by
    intro α hα
    by_cases hr : ∃ q : ℚ, (q : ℝ) = α / period
    · obtain ⟨q, hq⟩ := hr
      refine Set.mem_iUnion.mpr ⟨Sum.inl q, ?_⟩
      change α = (q : ℝ) * period
      rw [hq, div_mul_cancel₀ _ hp]
    · have hi : Irrational (α / period) := by
        intro h
        exact hr h
      refine Set.mem_iUnion.mpr ⟨Sum.inr ⌊α / period⌋, ?_⟩
      change α ∈ (fun x : ℝ => (x + (⌊α / period⌋ : ℝ)) * period) '' E
      refine ⟨Int.fract (α / period), hcover α hα hi, ?_⟩
      change (Int.fract (α / period) + (⌊α / period⌋ : ℝ)) * period = α
      rw [Int.fract, sub_add_cancel, div_mul_cancel₀ _ hp]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  cases i with
  | inl q =>
    change dimH ({(q : ℝ) * period} : Set ℝ) ≤ (1 / 2 : ℝ≥0∞)
    simp
  | inr k =>
    change dimH ((fun x : ℝ => (x + (k : ℝ)) * period) '' E) ≤ (1 / 2 : ℝ≥0∞)
    refine le_trans ?_ he
    apply (hLip k).dimH_image_le

end TwistBand
