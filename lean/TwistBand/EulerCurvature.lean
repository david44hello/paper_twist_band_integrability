-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Energy

private theorem quotient_sq_le_of_increment {a b d h K M : ℝ}
    (hh : 0 < h) (hK : 0 < K)
    (hd : |d| ≤ M * h) (ha : |a| ≤ K * (|d| + |b|)) :
    (a / h)^2 ≤ 2 * K^2 * (M^2 + (b / h)^2) := by
  have hq : |a / h| ≤ K * (M + |b / h|) := by
    simp only [abs_div, abs_of_pos hh]
    rw [div_le_iff₀ hh]
    calc
      |a| ≤ K * (M * h + |b|) :=
        ha.trans (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) hK.le)
      _ = K * (M + |b| / h) * h := by
        rw [mul_assoc, add_mul, div_mul_cancel₀ _ hh.ne']
  have hsum : (M + |b / h|)^2 ≤ 2 * (M^2 + (b / h)^2) := by
    nlinarith only [sq_nonneg (M - |b / h|), sq_abs (b / h)]
  calc
    (a / h)^2 = |a / h|^2 := (sq_abs _).symm
    _ ≤ (K * (M + |b / h|))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hq 2
    _ = K^2 * (M + |b / h|)^2 := mul_pow _ _ _
    _ ≤ K^2 * (2 * (M^2 + (b / h)^2)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
    _ = 2 * K^2 * (M^2 + (b / h)^2) := by ring

private theorem continuous_sq_quotient {g : ℝ → ℝ}
    (hg : Continuous g) (h : ℝ) :
    Continuous (fun x => (quotient g h x)^2) := by
  have hshift : Continuous (fun x : ℝ => x + h) :=
    continuous_id.add continuous_const
  have hq : Continuous (quotient g h) :=
    ((hg.comp hshift).sub hg).div_const h
  have hmul : quotient g h * quotient g h =
      (fun x => (quotient g h x)^2) := by
    funext x
    rw [Pi.mul_apply, pow_two]
  rw [← hmul]
  exact hq.mul hq

theorem successor_energy_of_slope {γ V f : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic γ period)
    (hv : Lift V) (hb : BoundedSlopes V) (hen : bounded (deriv γ ∘ V))
    (hlip : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (V 0) (V (period+1)), ∀ y ∈ Icc (V 0) (V (period+1)),
       |deriv f y - deriv f x| ≤ K * (|y-x| + |deriv γ y - deriv γ x|)) :
    bounded (deriv f ∘ V) := by
  obtain ⟨e, he, hemono, _, _⟩ := slope_lift_homeomorph hb hv
  have hVc : Continuous V := by
    rw [← he]
    exact e.continuous
  have hVmono : Monotone V := by
    rw [← he]
    exact hemono.monotone
  obtain ⟨m, M, hm, hM, hs⟩ := hb
  obtain ⟨K, hK, hLip⟩ := hlip
  obtain ⟨C, hC, hbound⟩ := hen
  have hp : 0 < period := by
    unfold period
    positivity
  have hfc : Continuous (deriv f ∘ V) :=
    (hf.continuous_deriv le_rfl).comp hVc
  have hγc : Continuous (deriv γ ∘ V) :=
    (hγ.continuous_deriv le_rfl).comp hVc
  refine ⟨2 * K^2 * (period * M^2 + C), by positivity, ?_⟩
  have hsmall : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hbound, hsmall] with h henh hh
  have hh0 : 0 < h := hh.1
  have hh1 : h < 1 := hh.2
  have hpoint : ∀ x ∈ Icc (0 : ℝ) period,
      (quotient (deriv f ∘ V) h x)^2 ≤
        2 * K^2 * (M^2 + (quotient (deriv γ ∘ V) h x)^2) := by
    intro x hx
    have hx1 : x ≤ x + h := le_add_of_nonneg_right hh0.le
    have hx2 : x + h ≤ period + 1 := add_le_add hx.2 hh1.le
    have hxV : V x ∈ Icc (V 0) (V (period + 1)) :=
      ⟨hVmono hx.1, hVmono (hx1.trans hx2)⟩
    have hyV : V (x + h) ∈ Icc (V 0) (V (period + 1)) :=
      ⟨hVmono (hx.1.trans hx1), hVmono hx2⟩
    have hd : |V (x + h) - V x| ≤ M * h := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hVmono hx1))]
      simpa only [add_sub_cancel_left] using (hs x (x + h) hx1).2
    exact quotient_sq_le_of_increment hh0 hK hd (hLip _ hxV _ hyV)
  have hF := continuous_sq_quotient hfc h
  have hG := continuous_sq_quotient hγc h
  have hmajor : Continuous (fun x =>
      2 * K^2 * (M^2 + (quotient (deriv γ ∘ V) h x)^2)) :=
    continuous_const.mul (continuous_const.add hG)
  have hconst : IntervalIntegrable (fun _ : ℝ => M^2) volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hGint : IntervalIntegrable
      (fun x => (quotient (deriv γ ∘ V) h x)^2) volume 0 period :=
    hG.intervalIntegrable _ _
  calc
    (∫ x in (0 : ℝ)..period, (quotient (deriv f ∘ V) h x)^2) ≤
        ∫ x in (0 : ℝ)..period,
          2 * K^2 * (M^2 + (quotient (deriv γ ∘ V) h x)^2) :=
      intervalIntegral.integral_mono_on hp.le
        (hF.intervalIntegrable _ _) (hmajor.intervalIntegrable _ _) hpoint
    _ = 2 * K^2 * (period * M^2 +
        (∫ x in (0 : ℝ)..period, (quotient (deriv γ ∘ V) h x)^2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hconst hGint,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ 2 * K^2 * (period * M^2 + C) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl henh) (by positivity)

end TwistBand
