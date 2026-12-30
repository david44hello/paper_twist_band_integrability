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
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}

private lemma summands_le (hs : a + b ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ Y ∧ b ≤ Y :=
  ⟨(le_add_of_nonneg_right hb).trans hs,
   (le_add_of_nonneg_left ha).trans hs⟩

theorem absorb (hP : 2 ≤ P) (hM : 1 ≤ M) (he : 0 < e)
    (hJ : 0 ≤ x) (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (ht : 1+(x^2+32*x+16*k)*P^6+2*P*u+2*M*P*u+z ≤ Y)
    (hy : Y*e ≤ 1) :
    e ≤ 1 ∧ x^2*(e*P^6) ≤ 1 ∧ 32*x*(e*P^6) ≤ 1 ∧
    k*radius P*(e*P^6) ≤ radius P/16 ∧ 2*P*(u*e) ≤ 1 ∧
    2*M*P*u ≤ Y ∧ z ≤ Y := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨h₄, hzY⟩ := summands_le ht (by positivity) hz
  obtain ⟨h₃, hMuY⟩ := summands_le h₄ (by positivity) (by positivity)
  obtain ⟨h₂, huY⟩ := summands_le h₃ (by positivity) (by positivity)
  obtain ⟨h₁, hblock⟩ := summands_le h₂ (by positivity) (by positivity)
  rw [add_mul, add_mul] at hblock
  obtain ⟨hx, hkY⟩ := summands_le hblock (by positivity) (by positivity)
  obtain ⟨hx2Y, hx32Y⟩ := summands_le hx (by positivity) (by positivity)
  have scale (t : ℝ) (htY : t ≤ Y) : t*e ≤ 1 :=
    (mul_le_mul_of_nonneg_right htY he.le).trans hy
  have scaleP (t : ℝ) (htY : t*P^6 ≤ Y) : t*(e*P^6) ≤ 1 := by
    rw [mul_comm e, ← mul_assoc]
    exact scale _ htY
  refine ⟨?_, scaleP _ hx2Y, scaleP _ hx32Y, ?_, ?_, hMuY, hzY⟩
  · simpa only [one_mul] using scale 1 h₁
  · have hr : 0 ≤ radius P := sq_nonneg (P⁻¹)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    calc
      k*radius P*(e*P^6)*16 = (16*k*(e*P^6))*radius P := by ring
      _ ≤ 1*radius P := mul_le_mul_of_nonneg_right (scaleP _ hkY) hr
      _ = radius P := one_mul _
  · rw [← mul_assoc]
    exact scale _ huY

end Tilt.Price

end TwistBand
