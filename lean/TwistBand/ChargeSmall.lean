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

private lemma summand_bounds {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ B : ℝ}
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (h₄ : 0 ≤ a₄) (h₅ : 0 ≤ a₅) (h₆ : 0 ≤ a₆)
    (h₇ : 0 ≤ a₇) (h₈ : 0 ≤ a₈) (h₉ : 0 ≤ a₉)
    (ht : a₁+a₂+(a₃+a₄)+(a₅+a₆)+a₇+a₈+a₉ ≤ B) :
    a₁ ≤ B ∧ a₂ ≤ B ∧ a₃ ≤ B ∧ a₄ ≤ B ∧ a₅ ≤ B ∧
    a₆ ≤ B ∧ a₇ ≤ B ∧ a₈ ≤ B ∧ a₉ ≤ B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [ht, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

private lemma small_displacement {a l s e : ℝ}
    (hl : 0 < l) (hs : 0 < s) (ha : 16*l*a*e ≤ 1) :
    a*s*e ≤ (l⁻¹*s)/16 := by
  rw [mul_comm l⁻¹ s, ← div_eq_mul_inv, div_div,
    le_div_iff₀ (by positivity : 0 < l*16)]
  calc
    a*s*e*(l*16) = 16*l*a*e*s := by ring
    _ ≤ 1*s := mul_le_mul_of_nonneg_right ha hs.le
    _ = s := one_mul s

theorem requirements (hl : 1 ≤ l) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hc : 0 ≤ c)
    (hs : 0 < s) (he : 0 < e) (hK : 0 ≤ i)
    (ht : 100*l^3+i+(P^2+32*P)*l^9+16*l*(k+j)+M*j+2*M*j*l+c ≤ B)
    (hsB : s*B ≤ 1) (heB : B*e ≤ 1) :
    100*l^3*s ≤ 1 ∧ i*s ≤ 1 ∧ P^2*(e*l^9) ≤ 1 ∧ 32*P*(e*l^9) ≤ 1 ∧
    k*s*e ≤ (l⁻¹*s)/16 ∧ j*s*e ≤ (l⁻¹*s)/16 ∧ M*j*s ≤ B ∧
    2*M*j*s/(l⁻¹*s) ≤ B ∧ c ≤ B ∧ s ≤ 1 ∧ e ≤ 1 := by
  have hl0 : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hj0 : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have hl3 : 1 ≤ l^3 := one_le_pow₀ hl
  have h100 : 1 ≤ 100*l^3 := by
    linarith only [hl3]
  have h₁ : 0 ≤ 100*l^3 := by positivity
  have h₃ : 0 ≤ P^2*l^9 := by positivity
  have h₄ : 0 ≤ 32*P*l^9 := by positivity
  have h₅ : 0 ≤ 16*l*k := by positivity
  have h₆ : 0 ≤ 16*l*j := by positivity
  have h₇ : 0 ≤ M*j := by positivity
  have h₈ : 0 ≤ 2*M*j*l := by positivity
  rw [add_mul (P^2) (32*P) (l^9), mul_add (16*l) k j] at ht
  obtain ⟨hlB, hiB, hP2B, hP32B, hkB, hjB, hMjB, hMjlB, hcB⟩ :=
    summand_bounds h₁ hK h₃ h₄ h₅ h₆ h₇ h₈ hc ht
  have hB : 1 ≤ B := h100.trans hlB
  rw [mul_comm s B] at hsB
  have scale_s : ∀ a : ℝ, a ≤ B → a*s ≤ 1 := by
    intro a ha
    exact (mul_le_mul_of_nonneg_right ha hs.le).trans hsB
  have scale_e : ∀ a : ℝ, a ≤ B → a*e ≤ 1 := by
    intro a ha
    exact (mul_le_mul_of_nonneg_right ha he.le).trans heB
  have hs1 : s ≤ 1 := by
    simpa only [one_mul] using scale_s 1 hB
  have he1 : e ≤ 1 := by
    simpa only [one_mul] using scale_e 1 hB
  refine ⟨scale_s _ hlB, scale_s _ hiB, ?_, ?_,
    small_displacement hl0 hs (scale_e _ hkB),
    small_displacement hl0 hs (scale_e _ hjB),
    ?_, ?_, hcB, hs1, he1⟩
  · calc
      P^2*(e*l^9) = P^2*l^9*e := by ring
      _ ≤ 1 := scale_e _ hP2B
  · calc
      32*P*(e*l^9) = 32*P*l^9*e := by ring
      _ ≤ 1 := scale_e _ hP32B
  · calc
      M*j*s ≤ M*j*1 := mul_le_mul_of_nonneg_left hs1 h₇
      _ = M*j := mul_one _
      _ ≤ B := hMjB
  · rw [div_le_iff₀ (by positivity : 0 < l⁻¹*s)]
    calc
      2*M*j*s = (2*M*j*l)*(l⁻¹*s) := by
        rw [← mul_assoc (2*M*j*l) l⁻¹ s,
          mul_assoc (2*M*j) l l⁻¹, mul_inv_cancel₀ hl0.ne', mul_one]
      _ ≤ B*(l⁻¹*s) :=
        mul_le_mul_of_nonneg_right hMjlB (by positivity)

end Joint.Charges

end TwistBand
