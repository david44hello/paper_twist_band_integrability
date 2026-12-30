-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem count_small (J : Finset ℤ) (x : ℤ → ℝ) {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hb : ∀ i ∈ J, |x i| ≤ R*d)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → d ≤ |x i-x j|) :
    (J.card:ℝ) ≤ 2*R+1 := by
  let y : ℤ → ℝ := fun i => x i / d + R
  have hy : ∀ i ∈ J, 0 ≤ y i ∧ y i ≤ 2 * R := by
    intro i hi
    obtain ⟨hl, hu⟩ := abs_le.mp (hb i hi)
    have hl' : -R ≤ x i / d := by
      apply (le_div_iff₀ hd).2
      rw [neg_mul]
      exact hl
    have hu' : x i / d ≤ R := (div_le_iff₀ hd).2 hu
    dsimp only [y]
    constructor <;> linarith
  let b : ℤ → ℕ := fun i => ⌊y i⌋₊
  have hinj : Set.InjOn b (↑J : Set ℤ) := by
    intro i hi j hj hij
    by_contra hne
    have hi₁ : (b i : ℝ) ≤ y i := Nat.floor_le (hy i hi).1
    have hi₂ : y i < (b i : ℝ) + 1 := Nat.lt_floor_add_one (y i)
    have hj₁ : (b j : ℝ) ≤ y j := Nat.floor_le (hy j hj).1
    have hj₂ : y j < (b j : ℝ) + 1 := Nat.lt_floor_add_one (y j)
    rw [hij] at hi₁ hi₂
    have hdiff : |y i - y j| < 1 := by
      apply abs_lt.mpr
      constructor
      · linarith only [hi₁, hj₂]
      · linarith only [hi₂, hj₁]
    have heq : y i - y j = (x i - x j) / d := by
      dsimp only [y]
      rw [sub_div]
      ring
    rw [heq, abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul] at hdiff
    exact (not_lt_of_ge (hs i hi j hj hne)) hdiff
  have hsub : J.image b ⊆ Finset.range (⌊2 * R⌋₊ + 1) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (hy i hi).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  calc
    (J.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ 2 * R + 1 := by
      linarith only [Nat.floor_le (show 0 ≤ 2 * R by positivity)]

end Disk

end TwistBand
