-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff

private lemma admissibleInput_bound {f : ℝ → ℝ} (hf : admissibleInput f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  obtain ⟨hc, hper⟩ := hf
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hi : (Icc (0 : ℝ) period).Nonempty := ⟨0, le_rfl, hp.le⟩
  obtain ⟨b, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hi hc.norm.continuousOn
  refine ⟨‖f b‖, fun x => ?_⟩
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  have hx : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith only [h₁, h₂]
  have he := hper.zsmul n (x - n • period)
  rw [sub_add_cancel] at he
  rw [he]
  exact hmax hx

theorem convolution_rows {χ K g} (h : KernelData χ K g)
    (s : ℝ) {f : ℝ → ℝ} (hf : admissibleInput f) (v : ℝ) :
    let u : ℝ → ℂ := fun x => convolve K s f (x + (v : ℂ)*Complex.I)
    Continuous u ∧ Function.Periodic u period := by
  intro u
  obtain ⟨C, hC⟩ := admissibleInput_bound hf
  have hfc : Continuous f := hf.1
  have hfp : Function.Periodic f period := hf.2
  have hK : MeasureTheory.Integrable (K (v / s)) := h.integrable _
  let F : ℝ → ℝ → ℂ :=
    fun x a => K (v / s) a * Complex.ofReal (f (x + s * a))
  have hu : u = fun x : ℝ => ∫ a : ℝ, F x a := by
    funext x
    simp [u, convolve, F, Complex.mul_re, Complex.mul_im]
  rw [hu]
  constructor
  · refine continuous_iff_continuousAt.mpr ?_
    intro x
    change Tendsto (fun y : ℝ => ∫ a : ℝ, F y a) (𝓝 x)
      (𝓝 (∫ a : ℝ, F x a))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a : ℝ => ‖K (v / s) a‖ * C) ?_ ?_ (hK.norm.mul_const C) ?_
    · refine Eventually.of_forall fun y => ?_
      have hc : Continuous (fun a : ℝ => Complex.ofReal (f (y + s * a))) := by
        fun_prop
      exact hK.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun a => ?_
      simpa only [F, norm_mul, Complex.norm_real] using
        mul_le_mul_of_nonneg_left (hC (y + s * a)) (norm_nonneg (K (v / s) a))
    · refine Eventually.of_forall fun a => ?_
      have hc : Continuous (fun y : ℝ => F y a) := by
        unfold F
        fun_prop
      exact hc.tendsto x
  · intro x
    have he : F (x + period) = F x := by
      funext a
      dsimp only [F]
      rw [add_right_comm x period (s * a), hfp (x + s * a)]
    change (∫ a : ℝ, F (x + period) a) = ∫ a : ℝ, F x a
    rw [he]

private lemma wave_period_exp (n : ℤ) :
    Complex.exp (Complex.I * (n : ℂ) * (period : ℂ)) = 1 := by
  unfold period
  push_cast
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    Complex.exp_int_mul_two_pi_mul_I n

theorem trig_laws {p : ℂ → ℂ} {s L : ℝ} (ht : trig s L p) :
    AnalyticOnNhd ℂ p univ ∧ Function.Periodic p (period : ℂ) := by
  obtain ⟨S, a, _, hp⟩ := ht
  have he : p = fun y : ℂ =>
      ∑ n ∈ S, a n * Complex.exp (Complex.I * n * y) := funext hp
  rw [he]
  constructor
  · have hd : Differentiable ℂ (fun y : ℂ =>
        ∑ n ∈ S, a n * Complex.exp (Complex.I * n * y)) := by
      fun_prop
    intro z _
    exact hd.analyticAt z
  · intro z
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_add, Complex.exp_add, wave_period_exp n, mul_one]

end TwistBand
