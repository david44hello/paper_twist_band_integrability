-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem sample_grid (hQ : 0 < Q) (hq : 0 < q) (hq' : Q ≤ 4*q)
    (hs : s = 1/(Q:ℝ)) (hη : 0 < η) (he : η ≤ 1)
    (hu : q ≤ 2*K*Q) (hK : (K:ℝ)*η^3 ≤ 1) :
    let a := η^3*s
    a ≤ period/q ∧ (q:ℝ)*a ≤ 2 ∧ 80*period/(a*q) ≤ 10000*(η⁻¹)^3 ∧
      1 ≤ 10000*(η⁻¹)^3 := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp₁ : 6 < period := by
    unfold period
    linarith only [Real.pi_gt_three]
  have hp₂ : period < 8 := by
    unfold period
    linarith only [Real.pi_lt_four]
  have hratio₁ : (1 : ℝ)/4 ≤ (q : ℝ)/(Q : ℝ) := by
    apply (le_div_iff₀ hQr).2
    have hcast : (Q : ℝ) ≤ 4*(q : ℝ) := by exact_mod_cast hq'
    linarith only [hcast]
  have hratio₂ : (q : ℝ)/(Q : ℝ) ≤ 2*(K : ℝ) := by
    apply (div_le_iff₀ hQr).2
    exact_mod_cast hu
  have hη3 : 0 < η^3 := pow_pos hη 3
  have hη3le : η^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hη.le he 3
  have hprod : η^3*s*(q : ℝ) = η^3*((q : ℝ)/(Q : ℝ)) := by
    rw [hs]
    ring
  have hupper : η^3*s*(q : ℝ) ≤ 2 := by
    rw [hprod]
    calc
      _ ≤ η^3*(2*(K : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio₂ hη3.le
      _ ≤ 2 := by linarith only [hK]
  have hlower : η^3/4 ≤ η^3*s*(q : ℝ) := by
    rw [hprod]
    linarith only [mul_le_mul_of_nonneg_left hratio₁ hη3.le]
  have hpos : 0 < η^3*s*(q : ℝ) :=
    lt_of_lt_of_le (by positivity) hlower
  have hinv : 10000*(η⁻¹)^3 = 10000/η^3 := by
    simp only [div_eq_mul_inv, inv_pow]
  dsimp only
  rw [hinv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hqr).2
    linarith only [hupper, hp₁]
  · rw [mul_comm (q : ℝ)]
    exact hupper
  · apply (div_le_div_iff₀ hpos hη3).2
    linarith only [mul_le_mul_of_nonneg_right hp₂.le hη3.le,
      hlower, hη3]
  · apply (le_div_iff₀ hη3).2
    linarith only [hη3le]

end Joint.Charges

end TwistBand
