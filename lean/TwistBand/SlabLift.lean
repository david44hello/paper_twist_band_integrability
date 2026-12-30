-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartChanges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}

private lemma lift_strip_mono {u v : ℝ} (huv : u ≤ v) :
    strip u ⊆ strip v := by
  intro z hz
  change |z.im| ≤ u at hz
  exact hz.trans huv

private lemma lift_strip_convex (b : ℝ) : Convex ℝ (strip b) := by
  intro x hx y hy c d hc hd hcd
  change |x.im| ≤ b at hx
  change |y.im| ≤ b at hy
  change |(c • x + d • y).im| ≤ b
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  calc
    |c * x.im + d * y.im| ≤ |c * x.im| + |d * y.im| := abs_add_le _ _
    _ = c * |x.im| + d * |y.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ c * b + d * b :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc)
        (mul_le_mul_of_nonneg_left hy hd)
    _ = b := by rw [← add_mul, hcd, one_mul]

theorem changes (h : Data p Ω r a s e M k) (y : ℂ) (hy : y ∈ strip r)
    (h₁ : p.g y ∈ strip (r+a)) (h₂ : ‖deriv p.g y-1‖ ≤ (k*s/a)*e) :
    ‖p.W y-p.V y‖ ≤ M*k*s*e ∧ ‖deriv p.W y-deriv p.V y‖ ≤ (2*M*k*s/a)*e := by
  have hM : 0 ≤ M := le_trans zero_le_one h.hm
  have hy₆ : y ∈ strip (r+6*a) :=
    lift_strip_mono (by linarith only [h.ha]) hy
  have hy₇ : y ∈ strip (r+7*a) :=
    lift_strip_mono (by linarith only [h.ha]) hy
  have hg₇ : p.g y ∈ strip (r+7*a) :=
    lift_strip_mono (by linarith only [h.ha]) h₁
  have hy₈ : y ∈ strip (r+8*a) :=
    lift_strip_mono (by linarith only [h.ha]) hy
  have hg₈ : p.g y ∈ strip (r+8*a) :=
    lift_strip_mono (by linarith only [h.ha]) h₁
  have hmove : ‖p.g y - y‖ ≤ k*s*e := by
    simpa [Phase.Step.g] using h.w.2 y hy₆
  have hdiff : ∀ z ∈ strip (r+8*a), DifferentiableAt ℂ p.V z :=
    fun z hz => (h.v z hz).differentiableAt
  constructor
  · change ‖p.V (p.g y) - p.V y‖ ≤ M*k*s*e
    calc
      ‖p.V (p.g y) - p.V y‖ ≤ M * ‖p.g y - y‖ :=
        (lift_strip_convex (r+8*a)).norm_image_sub_le_of_norm_deriv_le
          hdiff h.bound hy₈ hg₈
      _ ≤ M * (k*s*e) := mul_le_mul_of_nonneg_left hmove hM
      _ = M*k*s*e := by ring
  · have han : AnalyticOnNhd ℂ (deriv p.V) (strip (r+7*a+a)) := by
      rw [show r+7*a+a = r+8*a by ring]
      exact fun z hz => (h.v z hz).deriv
    have hb : supBound (deriv p.V) (r+7*a+a) M := by
      rw [show r+7*a+a = r+8*a by ring]
      exact h.bound
    have hd : ‖deriv p.V (p.g y) - deriv p.V y‖ ≤ M/a * (k*s*e) := by
      calc
        ‖deriv p.V (p.g y) - deriv p.V y‖ ≤ M/a * ‖p.g y - y‖ :=
          phase_change_bound (r := r+7*a) (d := a) h.ha han hb
            y (p.g y) hy₇ hg₇
        _ ≤ M/a * (k*s*e) :=
          mul_le_mul_of_nonneg_left hmove (div_nonneg hM h.ha.le)
    rw [p.W_deriv y (hdiff _ hg₈) (h.w.1 y hy₆).differentiableAt]
    calc
      ‖deriv p.V (p.g y) * deriv p.g y - deriv p.V y‖ =
          ‖deriv p.V (p.g y) * (deriv p.g y - 1) +
            (deriv p.V (p.g y) - deriv p.V y)‖ := by
              congr 1
              ring
      _ ≤ ‖deriv p.V (p.g y) * (deriv p.g y - 1)‖ +
          ‖deriv p.V (p.g y) - deriv p.V y‖ := norm_add_le _ _
      _ ≤ M * ((k*s/a)*e) + M/a * (k*s*e) := by
        rw [norm_mul]
        exact add_le_add
          (mul_le_mul (h.bound _ hg₈) h₂ (norm_nonneg _) hM) hd
      _ = (2*M*k*s/a)*e := by ring

end Slab

end TwistBand
