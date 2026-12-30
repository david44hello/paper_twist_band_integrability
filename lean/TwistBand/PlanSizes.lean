-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {p q N B j C : ℕ} {P M e h u δ s a v b x y k z Y : ℝ}
theorem cutoff_size (hu : 2 ≤ u) (hd : δ = (u⁻¹)^4) (hN : N = ⌈u^6⌉₊) :
    1 ≤ N ∧ u^6 ≤ (N:ℝ) ∧ 2 ≤ size N δ ∧ size N δ ≤ u^8 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h6 : 1 ≤ u^6 := one_le_pow₀ hu1
  have hlow : u^6 ≤ (N : ℝ) := by
    rw [hN]
    exact Nat.le_ceil _
  have hhigh : (N : ℝ) < u^6 + 1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one (by positivity)
  have hNr : (1 : ℝ) ≤ (N : ℝ) := h6.trans hlow
  have hδ : δ⁻¹ = u^4 := by
    rw [hd, inv_pow, inv_inv]
  have h4 : u^4 ≤ u^6 := pow_le_pow_right₀ hu1 (by decide)
  have h2 : 4 ≤ u^2 := by
    nlinarith [sq_nonneg (u - 2)]
  have h8 : 4 * u^6 ≤ u^8 := by
    calc
      4 * u^6 ≤ u^2 * u^6 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u^8 := by ring
  refine ⟨by exact_mod_cast hNr, hlow, ?_, ?_⟩
  · rw [size, hδ]
    linarith only [hNr, show 0 ≤ u^4 by positivity]
  · rw [size, hδ]
    linarith only [hhigh, h4, h6, h8]

end Tilt.Price

end TwistBand
