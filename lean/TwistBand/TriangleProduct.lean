-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row Cutoff

private lemma triple_product_diff_le {M η : ℝ}
    (hM : 0 < M) (hη : 0 < η) (hη1 : η ≤ 1)
    {x y w x₀ y₀ w₀ : ℂ}
    (hx : ‖x - x₀‖ ≤ η) (hy : ‖y - y₀‖ ≤ η) (hw : ‖w - w₀‖ ≤ η)
    (hx₀ : ‖x₀‖ ≤ M) (hy₀ : ‖y₀‖ ≤ M) (hw₀ : ‖w₀‖ ≤ M) :
    ‖x * y * w - x₀ * y₀ * w₀‖ ≤ η * (3 * (M + 1)^2) := by
  have hstep : M ≤ M + 1 := by linarith
  have hpos : 0 ≤ M + 1 := by linarith
  have hpert : ∀ p q : ℂ, ‖p - q‖ ≤ η → ‖q‖ ≤ M → ‖p‖ ≤ M + 1 := by
    intro p q hp hq
    calc
      ‖p‖ = ‖(p - q) + q‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add (hp.trans hη1) hq
      _ = M + 1 := add_comm _ _
  have hy' := hpert y y₀ hy hy₀
  have hw' := hpert w w₀ hw hw₀
  have hx₀' := hx₀.trans hstep
  have hy₀' := hy₀.trans hstep
  have hterm : ∀ d p q : ℂ, ‖d‖ ≤ η → ‖p‖ ≤ M + 1 → ‖q‖ ≤ M + 1 →
      ‖d * p * q‖ ≤ η * (M + 1)^2 := by
    intro d p q hd hp hq
    rw [norm_mul, norm_mul, pow_two, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul hd hp (norm_nonneg _) hη.le)
      hq (norm_nonneg _) (mul_nonneg hη.le hpos)
  have hid : x * y * w - x₀ * y₀ * w₀ =
      (x - x₀) * y * w + (y - y₀) * x₀ * w + (w - w₀) * x₀ * y₀ := by
    ring
  rw [hid]
  calc
    ‖(x - x₀) * y * w + (y - y₀) * x₀ * w + (w - w₀) * x₀ * y₀‖
        ≤ ‖(x - x₀) * y * w + (y - y₀) * x₀ * w‖ +
          ‖(w - w₀) * x₀ * y₀‖ := norm_add_le _ _
    _ ≤ ‖(x - x₀) * y * w‖ + ‖(y - y₀) * x₀ * w‖ +
          ‖(w - w₀) * x₀ * y₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ η * (M + 1)^2 + η * (M + 1)^2 + η * (M + 1)^2 :=
        add_le_add
          (add_le_add (hterm _ _ _ hx hy' hw') (hterm _ _ _ hy hx₀' hw'))
          (hterm _ _ _ hw hx₀' hy₀')
    _ = η * (3 * (M + 1)^2) := by ring

theorem product_control {u : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}
    {A : ℝ → ℝ} {a : ℝ → ℂ → ℂ}
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ z ∈ strip s, ‖deriv (V s) z - Complex.ofReal (deriv u z.re)‖ ≤ ε)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ z ∈ strip s, ‖a s z - Complex.ofReal (A z.re)‖ ≤ ε)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv u x| ≤ M ∧ |A x| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ strip s,
      ‖deriv (V s) z * deriv (V s) (z+α) * a s z -
        Complex.ofReal (deriv u z.re * deriv u (z.re+α) * A z.re)‖ ≤ ε := by
  obtain ⟨M, hM, hbound⟩ := hb
  intro ε hε
  let η : ℝ := min 1 (ε / (3 * (M + 1)^2))
  have hden : 0 < 3 * (M + 1)^2 := by positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hden)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / (3 * (M + 1)^2) := min_le_right _ _
  have hbudget : η * (3 * (M + 1)^2) ≤ ε :=
    (le_div_iff₀ hden).mp hηε
  filter_upwards [hV η hη, ha η hη] with s hsV hsa
  intro z hz
  have hz' : z + (α : ℂ) ∈ strip s := by
    simpa only [strip, Set.mem_setOf_eq, Complex.add_im, Complex.ofReal_im,
      add_zero] using hz
  have hshift := hsV (z + (α : ℂ)) hz'
  rw [Complex.add_re, Complex.ofReal_re] at hshift
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  refine (triple_product_diff_le hM hη hη1 (hsV z hz) hshift (hsa z hz)
    ?_ ?_ ?_).trans hbudget
  · simpa [Real.norm_eq_abs] using (hbound z.re).1
  · simpa [Real.norm_eq_abs] using (hbound (z.re + α)).1
  · simpa [Real.norm_eq_abs] using (hbound z.re).2

end TwistBand
