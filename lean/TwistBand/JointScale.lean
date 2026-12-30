-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma fraction_coprime (r : ℚ) :
    IsCoprime r.num (r.den : ℤ) := by
  exact Rat.isCoprime_num_den r

private lemma fraction_num (r : ℚ) :
    (r.num : ℝ) = (r : ℝ) * (r.den : ℝ) := by
  have hd : (r.den : ℝ) ≠ 0 := by
    exact_mod_cast r.den_nz
  rw [Rat.cast_def, div_mul_cancel₀ _ hd]

private lemma fraction_step_den (a : ℤ) (r : ℚ) (hr : 0 < (r : ℝ)) :
    (((a : ℚ) + r⁻¹).den : ℝ) = (r.num : ℝ) := by
  let s : ℚ := (a : ℚ) + r⁻¹
  have hs : (s : ℝ) = (a : ℝ) + (r : ℝ)⁻¹ := by
    simp [s]
  have hp : 0 < (r.num : ℝ) := by
    rw [fraction_num]
    exact mul_pos hr (by exact_mod_cast r.den_pos)
  have he : (s.num - a * (s.den : ℤ)) * r.num =
      (s.den : ℤ) * (r.den : ℤ) := by
    have he' : ((s.num : ℝ) - (a : ℝ) * (s.den : ℝ)) * (r.num : ℝ) =
        (s.den : ℝ) * (r.den : ℝ) := by
      rw [fraction_num s, fraction_num r, hs]
      field_simp <;> ring
    exact_mod_cast he'
  have hd₁ : (s.den : ℤ) ∣ r.num := by
    obtain ⟨u, v, huv⟩ := fraction_coprime s
    refine ⟨u * (r.den : ℤ) + (u * a + v) * r.num, ?_⟩
    linear_combination u * he - r.num * huv
  have hd₂ : r.num ∣ (s.den : ℤ) := by
    obtain ⟨u, v, huv⟩ := fraction_coprime r
    refine ⟨u * (s.den : ℤ) + v * (s.num - a * (s.den : ℤ)), ?_⟩
    linear_combination -v * he - (s.den : ℤ) * huv
  have hp' : 0 < r.num := by exact_mod_cast hp
  have hs' : 0 < (s.den : ℤ) := by exact_mod_cast s.den_pos
  have hden : (s.den : ℤ) = r.num :=
    le_antisymm (Int.le_of_dvd hp' hd₁) (Int.le_of_dvd hs' hd₂)
  change (s.den : ℝ) = (r.num : ℝ)
  exact_mod_cast hden

private lemma real_floor_ge_one {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by
  have h : (1 : ℤ) ≤ ⌊x⌋ :=
    Int.le_floor.mpr (by simpa using hx)
  exact_mod_cast h

private def convergentError (x : ℝ) (r : ℚ) : ℝ :=
  |x - (r : ℝ)| * (r.den : ℝ)^2

private lemma convergent_error_step {x y : ℝ} {a : ℤ} {r s : ℚ}
    (hy : 0 < y) (hr : 0 < (r : ℝ))
    (hx : x = (a : ℝ) + y⁻¹)
    (hs : (s : ℝ) = (a : ℝ) + (r : ℝ)⁻¹)
    (hd : (s.den : ℝ) = (r.num : ℝ)) :
    convergentError x s = convergentError y r * (r : ℝ) / y := by
  have hdiff : x - (s : ℝ) = ((r : ℝ) - y) / (y * (r : ℝ)) := by
    rw [hx, hs]
    field_simp <;> ring
  unfold convergentError
  rw [hdiff, abs_div, abs_mul, abs_of_pos hy, abs_of_pos hr,
    abs_sub_comm (r : ℝ) y, hd, fraction_num r]
  field_simp <;> ring

private lemma convergent_estimates (n : ℕ) (x : ℝ) (hx : Irrational x) :
    let r := Real.convergent x n
    (n : ℝ) ≤ (r.den : ℝ) ∧
    convergentError x r ≤ 1 ∧
    (1 ≤ x → (n : ℝ) + 1 ≤ (r.num : ℝ) ∧
      convergentError x r * (r : ℝ) ≤ x) := by
  induction n generalizing x with
  | zero =>
    have hz : Real.convergent x 0 = (⌊x⌋ : ℚ) :=
      Real.convergent_zero x
    have hq : convergentError x (⌊x⌋ : ℚ) ≤ 1 := by
      have h0 : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
      have hden : (⌊x⌋ : ℚ).den = 1 := by simp
      unfold convergentError
      rw [Rat.cast_intCast, abs_of_nonneg h0, hden, Nat.cast_one,
        one_pow, mul_one]
      exact (Int.fract_lt_one x).le
    simp only [hz, Nat.cast_zero, zero_add]
    refine ⟨by positivity, hq, ?_⟩
    intro hx1
    have ha := real_floor_ge_one hx1
    constructor
    · simpa using ha
    · have hm : convergentError x (⌊x⌋ : ℚ) * (⌊x⌋ : ℝ) ≤ (⌊x⌋ : ℝ) :=
        mul_le_of_le_one_left (le_trans zero_le_one ha) hq
      simpa only [Rat.cast_intCast] using hm.trans (Int.floor_le x)
  | succ n ih =>
    have hf : 0 < Int.fract x := by
      refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
      intro h
      apply hx
      refine ⟨(⌊x⌋ : ℚ), ?_⟩
      rw [Rat.cast_intCast]
      change (0 : ℝ) = x - (⌊x⌋ : ℝ) at h
      linarith
    let y : ℝ := (Int.fract x)⁻¹
    have hy : 0 < y := inv_pos.mpr hf
    have hy1 : 1 ≤ y := by
      change 1 ≤ (Int.fract x)⁻¹
      rw [← one_div, le_div_iff₀ hf, one_mul]
      exact (Int.fract_lt_one x).le
    have hxy : x = (⌊x⌋ : ℝ) + y⁻¹ := by
      dsimp only [y]
      rw [inv_inv]
      unfold Int.fract
      ring
    have hyi : Irrational y := by
      rintro ⟨q, hq⟩
      apply hx
      refine ⟨(⌊x⌋ : ℚ) + q⁻¹, ?_⟩
      rw [Rat.cast_add, Rat.cast_intCast, Rat.cast_inv, hq]
      exact hxy.symm
    let r := Real.convergent y n
    let s := Real.convergent x (n + 1)
    have hq : convergentError y r ≤ 1 := (ih y hyi).2.1
    have haux : (n : ℝ) + 1 ≤ (r.num : ℝ) ∧
        convergentError y r * (r : ℝ) ≤ y :=
      (ih y hyi).2.2 hy1
    have hn := haux.1
    have hp : 0 < (r.num : ℝ) :=
      lt_of_lt_of_le (by positivity) hn
    have hr : 0 < (r : ℝ) := by
      rw [Rat.cast_def]
      exact div_pos hp (by exact_mod_cast r.den_pos)
    have hs : s = (⌊x⌋ : ℚ) + r⁻¹ := by
      change Real.convergent x (n + 1) =
        (⌊x⌋ : ℚ) + (Real.convergent (Int.fract x)⁻¹ n)⁻¹
      rw [Real.convergent] <;> simp [one_div, hf.ne', add_comm]
    have hsr : (s : ℝ) = (⌊x⌋ : ℝ) + (r : ℝ)⁻¹ := by
      rw [hs, Rat.cast_add, Rat.cast_intCast, Rat.cast_inv]
    have hd : (s.den : ℝ) = (r.num : ℝ) := by
      rw [hs]
      exact fraction_step_den ⌊x⌋ r hr
    have heq : convergentError x s = convergentError y r * (r : ℝ) / y :=
      convergent_error_step hy hr hxy hsr hd
    have hq' : convergentError x s ≤ 1 := by
      rw [heq, div_le_iff₀ hy, one_mul]
      exact haux.2
    refine ⟨?_, hq', ?_⟩
    · change ((n + 1 : ℕ) : ℝ) ≤ (s.den : ℝ)
      rw [Nat.cast_add, Nat.cast_one, hd]
      exact hn
    · intro hx1
      have ha := real_floor_ge_one hx1
      constructor
      · change ((n + 1 : ℕ) : ℝ) + 1 ≤ (s.num : ℝ)
        have hnum : (s.num : ℝ) =
            (⌊x⌋ : ℝ) * (r.num : ℝ) + (r.den : ℝ) := by
          rw [fraction_num s, hsr, hd, fraction_num r]
          field_simp <;> ring
        have hden : (1 : ℝ) ≤ (r.den : ℝ) := by
          have hden' : 1 ≤ r.den := r.den_pos
          exact_mod_cast hden'
        rw [Nat.cast_add, Nat.cast_one, hnum]
        exact add_le_add (hn.trans (le_mul_of_one_le_left hp.le ha)) hden
      · change convergentError x s * (s : ℝ) ≤ x
        rw [hsr, mul_add]
        have hleft : convergentError x s * (⌊x⌋ : ℝ) ≤ (⌊x⌋ : ℝ) :=
          mul_le_of_le_one_left (le_trans zero_le_one ha) hq'
        have hright : convergentError x s * (r : ℝ)⁻¹ ≤ y⁻¹ := by
          calc
            _ = convergentError y r / y := by
              rw [heq]
              field_simp <;> ring
            _ ≤ y⁻¹ := by
              simpa only [one_div] using div_le_div_of_nonneg_right hq hy.le
        exact (add_le_add hleft hright).trans hxy.ge

theorem arbitrarily_small {α : ℝ} (hi : Irrational (α/period)) (N : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, let Q := (Real.convergent (α/period) j).den
             N < Q ∧ 1/(Q:ℝ) < ε ∧ Disk.Scale α Q := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (N : ℝ) (1 / ε))
  let r := Real.convergent (α / period) j
  have hest := convergent_estimates j (α / period) hi
  have hd : (j : ℝ) ≤ (r.den : ℝ) := hest.1
  have hq : convergentError (α / period) r ≤ 1 := hest.2.1
  have hdpos : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hN : (N : ℝ) < (r.den : ℝ) :=
    ((le_max_left _ _).trans_lt hj).trans_le hd
  have hN' : N < r.den := by exact_mod_cast hN
  have hε : 1 / ε < (r.den : ℝ) :=
    ((le_max_right _ _).trans_lt hj).trans_le hd
  have hsmall : 1 / (r.den : ℝ) < ε := by
    rw [div_lt_iff₀ hdpos, mul_comm]
    exact (div_lt_iff₀ he).mp hε
  have herr : |α / period - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
    rw [le_div_iff₀ (pow_pos hdpos 2)]
    exact hq
  rw [Rat.cast_def] at herr
  refine ⟨j, hN', hsmall, ?_⟩
  exact ⟨r.den_pos, r.num, fraction_coprime r, herr⟩

end Joint

end TwistBand
