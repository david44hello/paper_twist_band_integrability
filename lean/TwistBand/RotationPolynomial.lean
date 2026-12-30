-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.WaveDerivative
public import TwistBand.Project
public import TwistBand.DivisionShift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
open Cutoff Spectral

private lemma rotation_zero_coeff {f : ℝ → ℝ}
    (h0 : (∫ x in (0 : ℝ)..period, f x) = 0) :
    coefficient (fun y => Complex.ofReal (f y)) 0 = 0 := by
  have hcast (μ : Measure ℝ) :
      (∫ x, Complex.ofReal (f x) ∂μ) =
        Complex.ofReal (∫ x, f x ∂μ) := by
    first
    | exact MeasureTheory.integral_ofReal
    | exact MeasureTheory.integral_complex_ofReal
    | exact Complex.ofRealLI.integral_comp_comm f
  have hc : (∫ x in (0 : ℝ)..period, Complex.ofReal (f x)) = 0 := by
    unfold intervalIntegral at h0 ⊢
    rw [hcast, hcast, ← Complex.ofReal_sub, h0, Complex.ofReal_zero]
  simp only [coefficient, wave, Int.cast_zero, neg_zero, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, hc, zero_div]

private lemma rotation_supported_bound {s : ℝ} (hs : 0 < s)
    {n : ℤ} (hn : n ∈ supported s) :
    |(n : ℝ)| * s ≤ 1 := by
  have hn' : |n| ≤ ⌊s⁻¹⌋ := by
    unfold supported at hn
    exact abs_le.mpr (Finset.mem_Icc.mp hn)
  have hcast : |(n : ℝ)| ≤ (⌊s⁻¹⌋ : ℤ) := by
    exact_mod_cast hn'
  calc
    |(n : ℝ)| * s ≤ s⁻¹ * s :=
      mul_le_mul_of_nonneg_right (hcast.trans (Int.floor_le _)) hs.le
    _ = 1 := inv_mul_cancel₀ hs.ne'

private lemma rotation_mode {α : ℝ} (hi : Irrational (α / period))
    (a : ℤ → ℂ) (ha : a 0 = 0) (n : ℤ) (z : ℂ) :
    a n / Division.symbol α n * wave n (z + α) -
      a n / Division.symbol α n * wave n z =
        a n * wave n z := by
  by_cases hn : n = 0
  · simp [hn, ha]
  have hw : wave n (z + α) = wave n z * wave n α := by
    unfold wave
    rw [mul_add, Complex.exp_add]
  rw [hw]
  calc
    _ = (a n / Division.symbol α n * Division.symbol α n) * wave n z := by
      unfold Division.symbol Divisors.multiplier
      ring
    _ = a n * wave n z := by
      rw [div_mul_cancel₀ _ (multiplier_nonzero hi hn)]

private lemma rotation_symmetrize {α : ℝ} {Z p : Fn}
    (ha : AnalyticOnNhd ℂ Z univ)
    (hp : Function.Periodic Z (period : ℂ))
    (he : ∀ z : ℂ, Z (z + α) - Z z = p z)
    (hr : ∀ z, p (conj z) = conj (p z)) :
    ∃ W : Fn, AnalyticOnNhd ℂ W univ ∧ Function.Periodic W (period : ℂ) ∧
      (∀ z, W (conj z) = conj (W z)) ∧
      ∀ z : ℂ, W (z + α) - W z = p z := by
  let R : Fn := fun z => conj (Z (conj z))
  have dZ : Differentiable ℂ Z := by
    intro z
    exact (ha z (mem_univ z)).differentiableAt
  have dR : Differentiable ℂ R := by
    intro z
    simpa [R, Function.comp_def] using
      (dZ (conj z)).hasDerivAt.conj_conj.differentiableAt
  have hd : Differentiable ℂ (fun z => (Z z + R z) / 2) :=
    (dZ.add dR).div_const (2 : ℂ)
  refine ⟨fun z => (Z z + R z) / 2, ?_, ?_, ?_, ?_⟩
  · exact hd.differentiableOn.analyticOnNhd isOpen_univ
  · intro z
    simp [R, hp z, hp (conj z)]
  · intro z
    have htwo : conj (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by ring, map_add, map_one]
    simp [R, add_comm, htwo]
  · intro z
    have hR : R (z + α) - R z = p z := by
      simpa [R, hr] using
        congrArg (fun w : ℂ => conj w) (he (conj z))
    calc
      _ = ((Z (z + α) - Z z) + (R (z + α) - R z)) / 2 := by ring
      _ = p z := by
        rw [he z, hR]
        ring

theorem solve_polynomial {α s : ℝ} {χ f : ℝ → ℝ} (hi : Irrational (α/period))
    (hs : 0 < s) (h0 : (∫ x in (0:ℝ)..period, f x) = 0)
    (hr : ∀ z, filterPoly χ s f (conj z) = conj (filterPoly χ s f z)) :
    ∃ Z : Fn, AnalyticOnNhd ℂ Z univ ∧ Function.Periodic Z (period:ℂ) ∧
      (∀ z, Z (conj z) = conj (Z z)) ∧
      ∀ z : ℂ, Z (z+α)-Z z = filterPoly χ s f z := by
  let a : ℤ → ℂ := fun n =>
    coefficient (fun y => Complex.ofReal (f y)) n * (χ (s*n) : ℂ)
  have ha : a 0 = 0 := by
    simp only [a, rotation_zero_coeff h0, zero_mul]
  let Z : Fn := fun z =>
    ∑ n ∈ supported s, a n / Division.symbol α n * wave n z
  have ht : trig s 1 Z := by
    refine ⟨supported s, fun n => a n / Division.symbol α n, ?_, ?_⟩
    · intro n hn
      exact rotation_supported_bound hs hn
    · intro z
      simp [Z, wave]
  obtain ⟨hZ, hp⟩ := trig_laws ht
  have he : ∀ z : ℂ, Z (z + α) - Z z = filterPoly χ s f z := by
    intro z
    dsimp only [Z, filterPoly]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    exact rotation_mode hi a ha n z
  exact rotation_symmetrize hZ hp he hr

end Joint

end TwistBand
