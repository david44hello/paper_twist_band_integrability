-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma jet_symbol_deriv {a : ℝ} (hm : Testing.m n a = 0) :
    HasDerivAt (Testing.m n) (Complex.I * ((n : ℝ) : ℂ)) (a : ℂ) := by
  let k : ℂ := Complex.I * ((n : ℝ) : ℂ)
  have hw : Complex.exp (k * (-(a : ℂ))) = 1 :=
    (sub_eq_zero.mp hm).symm
  have hd : HasDerivAt (fun z : ℂ => k * (-z)) (k * (-1)) (a : ℂ) :=
    (hasDerivAt_id' (a : ℂ)).neg.const_mul k
  change HasDerivAt (fun z : ℂ => 1 - Complex.exp (k * (-z))) k (a : ℂ)
  simpa only [hw, one_mul, mul_one, mul_neg_one, neg_neg, zero_sub] using
    hd.cexp.const_sub (1 : ℂ)

private lemma jet_symbol_norm (hn : n ≠ 0) :
    1 ≤ ‖Complex.I * ((n : ℝ) : ℂ)‖ := by
  have hp : (0 : ℤ) < |n| := abs_pos.mpr hn
  have hn1 : (1 : ℤ) ≤ |n| := by omega
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hn1

private lemma jet_symbol_lower {a : ℝ} (ha : a = Disk.center q i)
    (hq : 0 < q) (hm : Testing.m n a ≠ 0) :
    1 / (q : ℝ) ≤ 8 * ‖Testing.m n a‖ := by
  have hd : Disk.delta (-n) (a : ℂ) = -Testing.m n a := by
    simp only [Disk.delta, Testing.m, wave, Int.cast_neg, Complex.ofReal_neg,
      mul_neg, neg_mul, neg_sub]
  have hdn : Disk.delta (-n) (a : ℂ) ≠ 0 := by
    rw [hd]
    exact neg_ne_zero.mpr hm
  have hp := Disk.rational_phase_ne hdn
  have hlow : 1 / (q : ℝ) ≤ |Divisors.phase a (-n)| := by
    rw [ha] at hp ⊢
    exact Disk.rational_nonzero hq hp
  have hch := Disk.chord (n := -n) (t := (a : ℂ)) (by simp)
  rw [hd, norm_neg] at hch
  calc
    1 / (q : ℝ) ≤ |Divisors.phase a (-n)| := hlow
    _ ≤ Disk.coord (a : ℂ) (-n) := by
      unfold Disk.coord
      rw [Complex.ofReal_re]
      exact le_max_left _ _
    _ ≤ 8 * ‖Testing.m n a‖ := hch

theorem jet_value {H X Y E : Fn} {a : ℝ} (ha : a = Disk.center q i)
    (hq : 0 < q) (hn : n ≠ 0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Testing.Equations a n 0 H (fun _ => 0) X Y E)
    (hy : ‖Y a‖ ≤ b) (hy' : ‖deriv Y (a:ℂ)‖ ≤ c) :
    ‖H a-X a‖ ≤ 8*q*b+c := by
  have hloc : (fun z : ℂ => Testing.m n z * (H z - X z)) =ᶠ[𝓝 (a : ℂ)]
      (fun z => Y z - E z) := by
    filter_upwards [h.localEq] with z hz
    simp only [sub_zero, add_zero] at hz
    change Testing.m n z * (H z - X z) = Y z - E z
    rw [mul_sub, hz]
    ring
  by_cases hm : Testing.m n a = 0
  · have hleft := (jet_symbol_deriv hm).mul
      (h.hH.hasDerivAt.sub h.hX.hasDerivAt)
    have hright := h.hY.hasDerivAt.sub (h.jet hm)
    have he : (Complex.I * ((n : ℝ) : ℂ)) * (H a - X a) =
        deriv Y (a : ℂ) := by
      simpa [hm, mul_comm] using
        hleft.unique (hright.congr_of_eventuallyEq hloc)
    calc
      ‖H a - X a‖ ≤ ‖Complex.I * ((n : ℝ) : ℂ)‖ * ‖H a - X a‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (jet_symbol_norm hn)
      _ = ‖deriv Y (a : ℂ)‖ := by rw [← norm_mul, he]
      _ ≤ c := hy'
      _ ≤ 8*q*b+c := le_add_of_nonneg_left (by positivity)
  · have hval : Testing.m n a * (H a - X a) = Y a := by
      simpa only [h.zero, sub_zero] using hloc.eq_of_nhds
    have hmul : ‖Testing.m n a‖ * ‖H a - X a‖ ≤ b := by
      rw [← norm_mul, hval]
      exact hy
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have h1 : 1 ≤ 8 * ‖Testing.m n a‖ * (q : ℝ) :=
      (div_le_iff₀ hq').mp (jet_symbol_lower ha hq hm)
    calc
      ‖H a - X a‖ ≤ (8 * ‖Testing.m n a‖ * (q : ℝ)) * ‖H a - X a‖ :=
        le_mul_of_one_le_left (norm_nonneg _) h1
      _ = 8 * (q : ℝ) * (‖Testing.m n a‖ * ‖H a - X a‖) := by ring
      _ ≤ 8 * (q : ℝ) * b := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ 8*q*b+c := by
        push_cast
        exact le_add_of_nonneg_right hc

end Tilt

end TwistBand
