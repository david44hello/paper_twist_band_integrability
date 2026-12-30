-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltBalance
public import TwistBand.TakeControl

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

private lemma balanced_denominator {z : ℂ} (h : GoodValue M⁻¹ M z) :
    M⁻¹ ≤ ‖z‖ := by
  cases h
  linarith [Complex.re_le_norm z]

theorem balanced_size (hM : 1 ≤ M) (hx : 0 ≤ x)
    (hg : ∀ z ∈ box α r d (1/2), GoodValue M⁻¹ M (A z.1 z.2))
    (hh : bounded α r d (1/2) H x)
    (hb : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ‖originRatio r' A H t‖ ≤ M^2*x) :
    bounded α r d (1/2) (balanced r' A H) ((x+M^2*x)*M) ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∀ y : ℂ, (y,t) ∈ box α r d (1/2) →
      A y t * balanced r' A H y t = H y t + originRatio r' A H t := by
  have hp : 0 < M⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  constructor
  · intro z hz
    have hlow : M⁻¹ ≤ ‖A z.1 z.2‖ := balanced_denominator (hg z hz)
    have hinv : ‖(A z.1 z.2)⁻¹‖ ≤ M := by
      simpa only [norm_inv, one_div, inv_inv] using
        one_div_le_one_div_of_le hp hlow
    have hnum : ‖H z.1 z.2 + originRatio r' A H z.2‖ ≤ x + M^2*x :=
      (norm_add_le _ _).trans (add_le_add (hh z hz) (hb z.2 hz.2))
    unfold balanced
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul hnum hinv (norm_nonneg _)
      (add_nonneg hx (mul_nonneg (sq_nonneg M) hx))
  · intro t ht y hy
    have hA : A y t ≠ 0 := by
      apply norm_pos_iff.mp
      exact hp.trans_le (balanced_denominator (hg (y,t) hy))
    unfold balanced
    rw [mul_comm, div_mul_cancel₀ _ hA]

end Tilt

end TwistBand
