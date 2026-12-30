-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

theorem tangent_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x M : ℝ}
    (hM : majorant f x M) (z : ℝ) :
    |tangentError f x z| ≤ M * (z-x)^2 := by
  exact WeightedEuler.taylorError_quadratic
    (g := f) (z := x) (w := z) (m := deriv f x)
    (fun t _ => hf t) hM.1 (fun t _ => hM.2 t)

private theorem tangent_remainder_bound {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (x : ℝ)
    (hd : DifferentiableAt ℝ (deriv f) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝 0,
      |tangentError f x (x + u) - deriv (deriv f) x * u^2 / 2| ≤
        ε * u^2 := by
  let a := deriv (deriv f) x
  let g : ℝ → ℝ := fun t => f t - (a / 2) * (t - x)^2
  have hg (t : ℝ) : HasDerivAt g (deriv f t - a * (t - x)) t := by
    have hl : HasDerivAt (fun y : ℝ => y - x) 1 t :=
      (hasDerivAt_id' t).sub_const x
    have hq : HasDerivAt (fun y : ℝ => (a / 2) * (y - x)^2)
        (a * (t - x)) t := by
      convert (hl.pow 2).const_mul (a / 2) using 1 <;> ring
    exact (hf t).hasDerivAt.sub hq
  have hlocal :
      {t : ℝ | |deriv f t - deriv f x - (t - x) * a| ≤
        ε * |t - x|} ∈ 𝓝 x := by
    have h := (hasDerivAt_iff_isLittleO.mp hd.hasDerivAt).bound hε
    change ∀ᶠ t : ℝ in 𝓝 x,
      |deriv f t - deriv f x - (t - x) * a| ≤ ε * |t - x|
    simpa only [Real.norm_eq_abs, smul_eq_mul, a] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
  have hb : ∀ t ∈ uIcc x (x + u),
      |deriv g t - deriv f x| ≤ ε * |t - x| := by
    intro t ht
    have htu : |t - x| ≤ |u| := by
      apply abs_le.mpr
      rcases mem_uIcc.mp ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        constructor <;> linarith [le_abs_self u, neg_le_abs u]
    have htδ : t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact htu.trans_lt hu
    rw [(hg t).deriv, show deriv f t - a * (t - x) - deriv f x =
      deriv f t - deriv f x - (t - x) * a by ring]
    exact hball htδ
  have h := WeightedEuler.taylorError_quadratic
    (g := g) (z := x) (w := x + u) (m := deriv f x)
    (fun t _ => (hg t).differentiableAt) hε.le hb
  have heq : WeightedEuler.taylorError g x (x + u) (deriv f x) =
      tangentError f x (x + u) - a * u^2 / 2 := by
    unfold WeightedEuler.taylorError tangentError
    dsimp only [g]
    ring
  rw [heq, add_sub_cancel_left] at h
  exact h

theorem tangent_limit {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ)
    (hd : DifferentiableAt ℝ (deriv f) x) (w : ℝ → ℝ) (v : ℝ)
    (hw : Tendsto (fun s => w s / s) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun s => tangentError f x (x + w s) / s^2)
      (𝓝[>] 0) (𝓝 (deriv (deriv f) x * v^2 / 2)) := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s :=
    self_mem_nhdsWithin
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hw.mul hid
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hs] with s hs'
    exact div_mul_cancel₀ _ hs'.ne'
  let a := deriv (deriv f) x
  let R : ℝ → ℝ := fun u => tangentError f x (x + u) - a * u^2 / 2
  have hr : Tendsto (fun s => R (w s) / s^2) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := v^2 + 1
    have hC : 0 < C := by
      dsimp [C]
      positivity
    have hvC : v^2 < C := by
      dsimp [C]
      linarith
    have hB : ∀ᶠ s : ℝ in 𝓝[>] 0, (w s / s)^2 < C :=
      (hw.pow 2).eventually
        (show ∀ᶠ y : ℝ in 𝓝 (v^2), y < C from Iio_mem_nhds hvC)
    have hbound := tangent_remainder_bound
      (hf.differentiable (by norm_num)) x hd (div_pos hε hC)
    filter_upwards [hw0.eventually hbound, hB] with s ht hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg s)]
    calc
      |R (w s)| / s^2 ≤ (ε / C * (w s)^2) / s^2 :=
        div_le_div_of_nonneg_right ht (sq_nonneg s)
      _ = ε / C * (w s / s)^2 := by
        rw [div_pow, mul_div_assoc]
      _ < ε / C * C :=
        mul_lt_mul_of_pos_left hb (div_pos hε hC)
      _ = ε := div_mul_cancel₀ ε hC.ne'
  have ht : Tendsto (fun s => a * (w s / s)^2 / 2)
      (𝓝[>] 0) (𝓝 (a * v^2 / 2)) :=
    (tendsto_const_nhds.mul (hw.pow 2)).div_const 2
  have h := hr.add ht
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with s
  change (tangentError f x (x + w s) - a * (w s)^2 / 2) / s^2 +
    a * (w s / s)^2 / 2 = tangentError f x (x + w s) / s^2
  rw [div_pow]
  ring

end TwistBand
