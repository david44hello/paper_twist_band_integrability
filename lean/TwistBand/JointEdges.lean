-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.LimitPassing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem real_pairs {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {u : ℝ → ℝ} {α M ρ δ r d : ℝ} {V : Trial}
    (h : Reference L Ω γ K u α M ρ) (hd : δ ≤ ρ/2)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (hr : 0 < r) (hδ : d ≤ δ) (hn : close u α r d δ V) :
    ∀ t : ℝ, |t-α| < d → ∀ y : ℝ, (V y t,V (y+t:ℝ) t) ∈ Ω ∧
      inBand γ K (V y t).re (L₁ L (V y t) (V (y+t:ℝ) t)).re ∧
      0 < (slope V y t).re := by
  intro t ht y
  have cast_bound (a b c : ℝ) (hab : |a - b| ≤ c) :
      ‖(a : ℂ) - (b : ℂ)‖ ≤ c := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hab
  have ht' : ‖(t : ℂ) - (α : ℂ)‖ ≤ d :=
    cast_bound t α d ht.le
  have hnear (x : ℝ) :
      ‖V x t - (u x : ℂ)‖ ≤ δ ∧
      ‖slope V x t - Complex.ofReal (deriv u x)‖ ≤ δ := by
    have hx : ((x : ℂ), (t : ℂ)) ∈ closedBox α r d := by
      refine ⟨?_, ht'⟩
      change |(x : ℂ).im| ≤ r
      rw [Complex.ofReal_im, abs_zero]
      exact hr.le
    simpa only [Complex.ofReal_re] using hn ((x : ℂ), (t : ℂ)) hx
  have hδρ : δ ≤ ρ := by
    linarith [h.slack]
  have hy : ‖V y t - (u y : ℂ)‖ ≤ ρ :=
    (hnear y).1.trans hδρ
  have hyt : |(y + t) - (y + α)| ≤ δ := by
    rw [show y + t - (y + α) = t - α by ring]
    exact ht.le.trans hδ
  have hu : ‖(u (y + t) : ℂ) - (u (y + α) : ℂ)‖ ≤ ρ / 2 :=
    cast_bound _ _ _ (hshift (y + t) (y + α) hyt).1
  have hY : ‖V (y + t : ℝ) t - (u (y + α) : ℂ)‖ ≤ ρ := by
    calc
      _ ≤ ‖V (y + t : ℝ) t - (u (y + t) : ℂ)‖ +
          ‖(u (y + t) : ℂ) - (u (y + α) : ℂ)‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (V (y + t : ℝ) t) (u (y + t) : ℂ) (u (y + α) : ℂ)
      _ ≤ δ + ρ / 2 := add_le_add (hnear (y + t)).1 hu
      _ ≤ ρ := by linarith
  have he := h.edge y (V y t) (V (y + t : ℝ) t) hy hY
  have hs := h.speed y (slope V y t) ((hnear y).2.trans hδρ)
  have hpos : 0 < M⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one h.size)
  exact ⟨he.1 (Metric.mem_ball_self hpos), he.2.2.1,
    lt_of_lt_of_le hpos hs.1⟩

end Joint

end TwistBand
