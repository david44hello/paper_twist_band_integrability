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
theorem node_motion (hQ : 0 < Q) (hs : s = 1/(Q:ℝ)) (hη : 0 < η)
    (he : 0 < e) (hP : 1 ≤ P) (hu : q ≤ 2*K*Q)
    (hk : k = 100*((K:ℝ)+1)*P*(η⁻¹)^3) :
    let v := (η^3*s)^2*(P*(e*(η⁻¹)^9))
    let u := (q:ℝ)*v
    u ≤ k*s*e ∧ 2*(v+u/(η*s)*(2*η*s^2)) ≤ k*s^2*e := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hK0 : 0 ≤ (K : ℝ) := by positivity
  have hqs : (q : ℝ) * s ≤ 2 * (K : ℝ) := by
    rw [hs, one_div, ← div_eq_mul_inv]
    apply (div_le_iff₀ hQr).2
    exact_mod_cast hu
  have hv : (η^3*s)^2*(P*(e*(η⁻¹)^9)) = P*(η⁻¹)^3*s^2*e := by
    field_simp <;> ring
  have hmove (w : ℝ) : w/(η*s)*(2*η*s^2) = 2*w*s := by
    field_simp <;> ring
  have h₁ : (q : ℝ)*s ≤ 100*((K : ℝ)+1) := by
    linarith only [hqs, hK0]
  have h₂ : 2*(1+2*((q : ℝ)*s)) ≤ 100*((K : ℝ)+1) := by
    linarith only [hqs, hK0]
  dsimp only
  rw [hv, hk, hmove]
  constructor
  · calc
      _ = ((q : ℝ)*s) * (P*(η⁻¹)^3*s*e) := by ring
      _ ≤ (100*((K : ℝ)+1)) * (P*(η⁻¹)^3*s*e) :=
        mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring
  · calc
      _ = (2*(1+2*((q : ℝ)*s))) * (P*(η⁻¹)^3*s^2*e) := by ring
      _ ≤ (100*((K : ℝ)+1)) * (P*(η⁻¹)^3*s^2*e) :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by ring

end Joint.Charges

end TwistBand
