-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem column_total (hb : 0 ≤ b) {f : ℤ → ℂ}
    (h : ∀ n ∈ Projected.support N, ‖f n‖ ≤ b) :
    ∑ n ∈ Projected.support N, ‖f n‖^2 ≤ ((2*N+1:ℝ)*b)^2 := by
  have hcard : (Projected.support N).card ≤ 2 * N + 1 := by
    calc
      _ ≤ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by
        unfold Projected.support
        exact Finset.card_le_card (Finset.erase_subset _ _)
      _ = 2 * N + 1 := by
        rw [Int.card_Icc]
        omega
  have hcast : ((Projected.support N).card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    exact_mod_cast hcard
  calc
    _ ≤ ∑ _n ∈ Projected.support N, b ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [sq, sq]
      exact mul_le_mul (h n hn) (h n hn) (norm_nonneg _) hb
    _ = ((Projected.support N).card : ℝ) * b ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ) + 1) ^ 2 * b ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
      refine hcast.trans ?_
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [sq_nonneg (N : ℝ)]
    _ = ((2*N+1:ℝ)*b)^2 := by
      rw [mul_pow]

end Tilt

end TwistBand
