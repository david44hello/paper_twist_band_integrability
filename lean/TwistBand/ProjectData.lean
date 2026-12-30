-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRegOut
public import TwistBand.ProjectScale
public import TwistBand.ProjectRegular
public import TwistBand.ProjectTerm
public import TwistBand.ProjectValue
public import TwistBand.ProjectRow
public import TwistBand.ProjectFormula
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral

variable {A : Trial} {H : Modes} {I : ℤ → ℂ} {K Q N : ℕ} {α d r D η w v : ℝ}

theorem exist_data (hs : Scale α Q) (hk : K ≤ Q) (hd : d ≤ width Q)
    (hη : 0 < η) (he : η ≤ 1) (hr : 0 ≤ r) (hD : d+η/(Q:ℝ)^2 < D)
    (ha : Joint.Field α r D A) :
    ∃ H I, DivisionData A H I α d η K Q := by
  obtain ⟨H,I,h⟩ := regularize_all hs hk hd hη (support (K*Q))
    (fun _ hn => (retained_mode hn).1) (coeffs A)
    (fun n _ => input_analytic hD hr ha n)
  exact ⟨H,I,hs,hk,hd,hη,he,h⟩

theorem height_mode (h : DivisionData A H I α d η K Q) (v : ℝ)
    (hr : 0 ≤ r) (hD : d < D) (ha : Joint.Field α r D A) (n : ℤ)
    (hn : n ∈ support (K*Q)) :
    Mode α d η Q n (atHeight v (coeffs A) n) (atHeight v H n) (I n * weightAt v n) :=
  scaled_mode (input_analytic hD hr ha n) (h.modes n hn) _

theorem factor_bound (hw : 0 < w) (N : ℕ) (n : ℤ) : ‖factor w N n‖ ≤ 1 := by
  obtain ⟨h1,h2,_⟩ := Poisson.truncation hw N n
  rw [factor,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1]
  exact h2

theorem factor_symmetry (hw : 0 < w) (N : ℕ) (n : ℤ) :
    factor w N (-n) = star (factor w N n) := by
  simp only [factor,(Poisson.truncation hw N n).2.2.1, Complex.star_def,Complex.conj_ofReal]

theorem phased_factor (hw : 0 < w) (z : ℂ) (N : ℕ) :
    ∃ χ : ℤ → ℂ, (∀ n, ‖χ n‖ ≤ 1) ∧
      ∀ n, χ n * weightAt z.im n = factor w N n * wave n z := by
  have hn (n : ℤ) : weightAt z.im n ≠ 0 := by
    unfold weightAt
    exact_mod_cast (Real.exp_pos _).ne'
  refine ⟨fun n => factor w N n * wave n z / weightAt z.im n,?_,fun n => div_mul_cancel₀ _ (hn n)⟩
  intro n
  rw [norm_div,norm_mul,wave_bound]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hn n))).mpr
    (mul_le_mul_of_nonneg_right (factor_bound hw N n) (norm_nonneg _))

theorem height_out (hw : 0 < w) (z t : ℂ) (N : ℕ) (H : Modes) :
    ∃ χ : ℤ → ℂ, (∀ n, ‖χ n‖ ≤ 1) ∧
      out w N H z t = ∑ n ∈ support N, χ n * atHeight z.im H n t := by
  obtain ⟨χ,hχ,h⟩ := phased_factor hw z N
  refine ⟨χ,hχ,?_⟩
  unfold out polynomial
  apply Finset.sum_congr rfl
  intro n _
  unfold atHeight
  rw [mul_left_comm, h]
  ring

end Projected

end TwistBand
