-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges
public import TwistBand.DyadicAdd
public import TwistBand.DyadicMul
public import TwistBand.DyadicPow
public import TwistBand.DyadicScalar
public import TwistBand.DyadicParams

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem width_data {r d r' d' δ : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16384)
    (hQ : 0 < Q) (hs : s = 1/(Q:ℝ)) (hm : 100*(η⁻¹)^3*s ≤ 1)
    (hδ : 0 < δ) (hδ' : (2*δ⁻¹)*s ≤ 1)
    (hu : 1/32*s ≤ r') (hu' : 1/32*s^2 ≤ d') (hv : d ≤ 1/16*s^2)
    (hr : r'+256*(η*s) = r) (hd : d'+256*(η*s^2) = d) :
    let a := η*s
    let D := η*s^2
    0 < r' ∧ 0 < d' ∧ 2*a+d ≤ δ ∧ d ≤ a/16 ∧
    d ≤ Disk.width Q ∧ 2*D ≤ η^3*s ∧ 6*a < r' ∧ η^3*s ≤ a ∧
    4*d < r' ∧ a ≤ s := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hsmall : 100*s ≤ η^3 := by
    have hdiv : 100*s / η^3 ≤ 1 := by
      rw [div_eq_mul_inv, ← inv_pow, mul_right_comm]
      exact hm
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hη 3)).mp hdiv
  have hδs : 2*s ≤ δ := by
    have hdiv : 2*s / δ ≤ 1 := by
      rw [div_eq_mul_inv, mul_right_comm]
      exact hδ'
    simpa only [one_mul] using (div_le_iff₀ hδ).mp hdiv
  have hη1 : η ≤ 1 := by
    linarith only [hη']
  have hη2 : η^2 ≤ η := by
    nlinarith only [mul_le_mul_of_nonneg_right hη1 hη.le]
  have hη3 : η^3 ≤ η^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hη1 (sq_nonneg η)]
  have hs2 : 2*s ≤ η^2 := by
    linarith only [hsmall, hη3, hs0]
  have hsη : s ≤ η := by
    linarith only [hs2, hη2, hs0]
  have ha : η*s ≤ 1/16384*s :=
    mul_le_mul_of_nonneg_right hη' hs0.le
  have hdsmall : d ≤ η*s/16 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hsη hs0.le]
  have hw : Disk.width Q = s^2/10 := by
    rw [Disk.width, hs]
    field_simp <;> ring
  dsimp only
  refine ⟨?_, ?_, ?_, hdsmall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) hu
  · exact lt_of_lt_of_le (by positivity) hu'
  · linarith only [ha, hdsmall, hδs, hs0]
  · rw [hw]
    linarith only [hv, sq_nonneg s]
  · nlinarith only [mul_le_mul_of_nonneg_right hs2 (mul_pos hη hs0).le]
  · linarith only [ha, hu, hs0]
  · exact mul_le_mul_of_nonneg_right (hη3.trans hη2) hs0.le
  · linarith only [hdsmall, ha, hu, hs0]
  · linarith only [ha, hs0]

end Joint.Charges

end TwistBand
