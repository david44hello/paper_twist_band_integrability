-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Row

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row WeightedEuler

theorem error_coefficients {L : ComplexPlane → ℂ} {γ f V : ℝ → ℝ} {α B : ℝ}
    (hl : EdgeLaw L γ f) (hb : EdgeBounds L γ f V α B) (hb1 : 1 ≤ B)
    (hc : Differentiable ℝ γ) (hf : Differentiable ℝ f) (hv : Differentiable ℝ V)
    (hh : ∀ z t : ℝ, |deriv γ t - deriv γ z| ≤ B * |t-z| ^ (1/2 : ℝ)) :
    (∀ y, (flux L f V α y)^2 ≤ B^4 * (δ f V α y)^2) ∧
    (∀ y, |resid L f V α y| ≤ B^2*((δ f V α y)^2 + (δ f V α (y-α))^2 +
    |δ f V α (y-α) * deriv (δ f V α) (y-α)| + |δ f V α (y-α)| ^ (3/2 : ℝ))) := by
  have hB : 0 ≤ B := zero_le_one.trans hb1
  constructor
  · intro y
    have h := abs_A₀_le (L₁₂ := r₁₂ L) (f := f) (V := V)
      hb.speed hb.mixed α y
    unfold flux
    calc
      (A₀ (r₁₂ L) f V α y)^2 = |A₀ (r₁₂ L) f V α y|^2 :=
        (sq_abs _).symm
      _ ≤ (B * B * |δ f V α y|)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = B^4 * (δ f V α y)^2 := by
        rw [mul_pow, sq_abs]
        ring
  · intro y
    have h := abs_R₀_le_of_holder
      (L₁ := r₁ L) (L₂ := r₂ L) (L₁₂ := r₁₂ L) (L₂₂ := r₂₂ L)
      (f := f) (γ := γ) (V := V)
      (M := B) (B := B) (C₁ := B) (C₂ := B) (H := B) (α := α)
      hl.first hl.second hl.derivative hf hc hv
      hb.speed hb.second hb.left hb.right hB hh y
    have hBB : B ≤ B^2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hb1 hB
    have hm := mul_le_mul_of_nonneg_right hBB
      (abs_nonneg (δ f V α (y-α) * deriv (δ f V α) (y-α)))
    unfold resid
    refine h.trans ?_
    linarith only [hm]

end TwistBand
