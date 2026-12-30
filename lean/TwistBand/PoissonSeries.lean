-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.FourierAction
public import TwistBand.WaveYoung

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}

private lemma poisson_hasSum_int {F : ℤ → ℂ} {s t : ℂ}
    (hp : HasSum (fun n : ℕ => F n) s)
    (hn : HasSum (fun n : ℕ => F (Int.negSucc n)) t) :
    HasSum F (s + t) := by
  let p : ℤ → ℂ := fun
    | .ofNat n => F (Int.ofNat n)
    | .negSucc _ => 0
  let q : ℤ → ℂ := fun
    | .ofNat _ => 0
    | .negSucc n => F (Int.negSucc n)
  have hp' : HasSum p s := by
    have hi : Function.Injective Int.ofNat := by
      intro i j h
      exact Int.ofNat.inj h
    have hz : ∀ k ∉ Set.range Int.ofNat, p k = 0 := by
      intro k hk
      cases k with
      | ofNat n => exact (hk ⟨n, rfl⟩).elim
      | negSucc n => rfl
    exact (hi.hasSum_iff hz).mp hp
  have hn' : HasSum q t := by
    have hi : Function.Injective Int.negSucc := by
      intro i j h
      exact Int.negSucc.inj h
    have hz : ∀ k ∉ Set.range Int.negSucc, q k = 0 := by
      intro k hk
      cases k with
      | ofNat n => rfl
      | negSucc n => exact (hk ⟨n, rfl⟩).elim
    exact (hi.hasSum_iff hz).mp hn
  have he : (fun k => p k + q k) = F := by
    funext k
    cases k with
    | ofNat n => exact add_zero (F (Int.ofNat n))
    | negSucc n => exact zero_add (F (Int.negSucc n))
  have hs : HasSum (fun k => p k + q k) (s + t) := hp'.add hn'
  rw [he] at hs
  exact hs

private lemma poisson_term_nat (d x : ℝ) (n : ℕ) :
    (weight d (n : ℤ) : ℂ) * wave (n : ℤ) x =
      ((Real.exp (-d) : ℂ) * wave 1 x) ^ n := by
  unfold weight wave
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

private lemma poisson_term_neg (d x : ℝ) (n : ℕ) :
    (weight d (-(n : ℤ)) : ℂ) * wave (-(n : ℤ)) x =
      (conj ((Real.exp (-d) : ℂ) * wave 1 x)) ^ n := by
  rw [← map_pow, ← poisson_term_nat d x n]
  simp only [weight, wave, Int.cast_neg, abs_neg, Complex.ofReal_neg,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    neg_mul, mul_neg]

theorem kernel_formula (hd : 0 < d) (x : ℝ) :
    let z := (Real.exp (-d):ℂ)*wave 1 x
    kernel d x = (1-z)⁻¹ + (1-conj z)⁻¹ - 1 := by
  let z := (Real.exp (-d) : ℂ) * wave 1 x
  let F : ℤ → ℂ := fun n => (weight d n : ℂ) * wave n x
  have hw : ‖wave 1 x‖ = 1 := by
    simp [wave, Complex.norm_exp, Complex.mul_re]
  have hz : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hd
  have hcz : ‖conj z‖ < 1 := by
    simpa only [Complex.norm_conj] using hz
  have hpos : ∀ n : ℕ, F n = z ^ n := by
    intro n
    exact poisson_term_nat d x n
  have hneg : ∀ n : ℕ, F (-(n : ℤ)) = (conj z) ^ n := by
    intro n
    simpa only [F, z, Int.cast_neg] using poisson_term_neg d x n
  have hp : HasSum (fun n : ℕ => F n) (1 - z)⁻¹ := by
    simp only [hpos]
    exact hasSum_geometric_of_norm_lt_one hz
  have hn : HasSum (fun n : ℕ => F (Int.negSucc n))
      ((1 - conj z)⁻¹ * conj z) := by
    change HasSum (fun n : ℕ => F (-((n + 1 : ℕ) : ℤ)))
      ((1 - conj z)⁻¹ * conj z)
    simp only [hneg, pow_succ]
    exact (hasSum_geometric_of_norm_lt_one hcz).mul_right (conj z)
  have hne : 1 - conj z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hcz
    exact lt_irrefl _ hcz
  have htail : (1 - conj z)⁻¹ * conj z = (1 - conj z)⁻¹ - 1 := by
    calc
      (1 - conj z)⁻¹ * conj z =
          (1 - conj z)⁻¹ - (1 - conj z)⁻¹ * (1 - conj z) := by ring
      _ = (1 - conj z)⁻¹ - 1 := by rw [inv_mul_cancel₀ hne]
  change (∑' n : ℤ, F n) = (1 - z)⁻¹ + (1 - conj z)⁻¹ - 1
  rw [(poisson_hasSum_int hp hn).tsum_eq, htail]
  ring

end Poisson

end TwistBand
