-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division
public import TwistBand.Phase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division
open scoped ComplexConjugate

private lemma zmd_period_pos : 0 < period := by
  unfold period
  positivity

private lemma zmd_row_mem {r v : ℝ} (hv : |v| ≤ r) (x : ℝ) :
    (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
  simpa [strip] using hv

private lemma zmd_axis_mem {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (x : ℂ) ∈ strip r := by
  simpa [strip] using hr.le

private lemma zmd_row_cont {r v : ℝ} {f : Fn}
    (hf : StripFunction r f) (hv : |v| ≤ r) :
    Continuous (fun x : ℝ => f ((x : ℂ) + (v : ℂ) * Complex.I)) := by
  let g : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hg : Continuous g :=
    Complex.continuous_ofReal.add continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  have hi : Tendsto g (𝓝 x) (𝓝 (g x)) := hg.continuousAt
  have ho : Tendsto f (𝓝 (g x)) (𝓝 (f (g x))) :=
    (hf.1 (g x) (zmd_row_mem hv x)).continuousAt
  exact ho.comp hi

private lemma zmd_axis_cont {r : ℝ} {f : Fn}
    (hr : 0 < r) (hf : StripFunction r f) :
    Continuous (fun x : ℝ => f (x : ℂ)) := by
  simpa using zmd_row_cont hf (v := 0) (by simpa using hr.le)

private lemma zmd_trace {r : ℝ} {f : Fn}
    (hr : 0 < r) (hf : StripFunction r f) : Phase.TraceInt f := by
  exact (zmd_axis_cont hr hf).intervalIntegrable 0 period

private lemma zmd_const {r : ℝ} (c : ℂ) (hc : conj c = c) :
    StripFunction r (fun _ => c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_const
  · intro z
    rfl
  · intro z hz
    exact hc.symm

private lemma zmd_sub {r : ℝ} {f g : Fn}
    (hf : StripFunction r f) (hg : StripFunction r g) :
    StripFunction r (f - g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (hf.1 z hz).sub (hg.1 z hz)
  · intro z
    simp only [Pi.sub_apply, hf.2.1 z, hg.2.1 z]
  · intro z hz
    simp only [Pi.sub_apply, hf.2.2 z hz, hg.2.2 z hz, map_sub]

private lemma zmd_add {r : ℝ} {f g : Fn}
    (hf : StripFunction r f) (hg : StripFunction r g) :
    StripFunction r (f + g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (hf.1 z hz).add (hg.1 z hz)
  · intro z
    simp only [Pi.add_apply, hf.2.1 z, hg.2.1 z]
  · intro z hz
    simp only [Pi.add_apply, hf.2.2 z hz, hg.2.2 z hz, map_add]

private lemma zmd_div {r : ℝ} {f a : Fn}
    (hf : StripFunction r f) (ha : StripFunction r a)
    (hne : ∀ z ∈ strip r, a z ≠ 0) :
    StripFunction r (f / a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (hf.1 z hz).div (ha.1 z hz) (hne z hz)
  · intro z
    simp only [Pi.div_apply, hf.2.1 z, ha.2.1 z]
  · intro z hz
    simp only [Pi.div_apply, hf.2.2 z hz, ha.2.2 z hz, map_div₀]

private lemma zmd_integral_map {f : Fn} (hf : Phase.TraceInt f)
    (L : ℂ →L[ℝ] ℝ) :
    L (∫ x in (0 : ℝ)..period, f (x : ℂ)) =
      ∫ x in (0 : ℝ)..period, L (f (x : ℂ)) := by
  rw [intervalIntegral.integral_of_le zmd_period_pos.le,
    intervalIntegral.integral_of_le zmd_period_pos.le]
  have hi : MeasureTheory.Integrable (fun x : ℝ => f (x : ℂ))
      (volume.restrict (Ioc (0 : ℝ) period)) := hf.1
  first
  | exact L.integral_comp_comm hi
  | exact (L.integral_comp_comm hi).symm

private lemma zmd_mean_conj {r : ℝ} {f : Fn}
    (hr : 0 < r) (hf : StripFunction r f) :
    conj (Phase.phaseMean f) = Phase.phaseMean f := by
  have him : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
    intro x
    have hx := hf.2.2 _ (zmd_axis_mem hr x)
    rw [Complex.conj_ofReal] at hx
    have hy := congrArg Complex.im hx
    rw [Complex.conj_im] at hy
    linarith
  have hi : (∫ x in (0 : ℝ)..period, f (x : ℂ)).im = 0 := by
    calc
      _ = ∫ x in (0 : ℝ)..period, (f (x : ℂ)).im :=
        zmd_integral_map (zmd_trace hr hf) Complex.imCLM
      _ = 0 := by simp [him]
  have hc : conj (∫ x in (0 : ℝ)..period, f (x : ℂ)) =
      ∫ x in (0 : ℝ)..period, f (x : ℂ) := by
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im, hi, neg_zero]
  rw [Phase.phaseMean, map_mul, map_inv₀, Complex.conj_ofReal, hc]

private lemma zmd_mean_re_lower {r b : ℝ} {f : Fn}
    (hr : 0 < r) (hf : StripFunction r f)
    (hb : ∀ x : ℝ, b ≤ (f (x : ℂ)).re) :
    b ≤ (Phase.phaseMean f).re := by
  have hRe : (∫ x in (0 : ℝ)..period, f (x : ℂ)).re =
      ∫ x in (0 : ℝ)..period, (f (x : ℂ)).re :=
    zmd_integral_map (zmd_trace hr hf) Complex.reCLM
  have hcont : Continuous (fun x : ℝ => (f (x : ℂ)).re) :=
    Complex.continuous_re.comp (zmd_axis_cont hr hf)
  unfold Phase.phaseMean
  rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hRe, mul_comm,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ zmd_period_pos).mpr
  calc
    b * period = ∫ _x in (0 : ℝ)..period, b := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in (0 : ℝ)..period, (f (x : ℂ)).re := by
      exact intervalIntegral.integral_mono_on zmd_period_pos.le
        (continuous_const.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) (fun x _ => hb x)

private lemma zmd_norm_mean_le (f : Fn) :
    ‖Phase.phaseMean f‖ ≤
      (∫ x in (0 : ℝ)..period, ‖f (x : ℂ)‖) / period := by
  have hi : ‖∫ x in (0 : ℝ)..period, f (x : ℂ)‖ ≤
      ∫ x in (0 : ℝ)..period, ‖f (x : ℂ)‖ := by
    rw [intervalIntegral.integral_of_le zmd_period_pos.le,
      intervalIntegral.integral_of_le zmd_period_pos.le]
    exact norm_integral_le_integral_norm _
  rw [Phase.phaseMean, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos zmd_period_pos, mul_comm,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hi zmd_period_pos.le

private lemma zmd_majorize {r R v k d : ℝ} {H A : Fn}
    (hh : StripFunction r H) (hA : StripFunction r A)
    (h2 : rowBound 2 H r R) (h1 : rowBound 2 A r R)
    (hv : |v| ≤ r) {g : ℝ → ℝ} (hg : Continuous g)
    (hk : 0 ≤ k)
    (h : ∀ x : ℝ, g x ≤
      k * (‖H ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 +
        ‖A ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) + d) :
    (∫ x in (0 : ℝ)..period, g x) / period ≤
      k * (R ^ 2 + R ^ 2) + d := by
  let u : ℝ → ℝ := fun x =>
    ‖H ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2
  let w : ℝ → ℝ := fun x =>
    ‖A ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2
  have hu : Continuous u := (zmd_row_cont hh hv).norm.pow 2
  have hw : Continuous w := (zmd_row_cont hA hv).norm.pow 2
  have hku : Continuous (fun x => k * (u x + w x)) :=
    continuous_const.mul (hu.add hw)
  have hd : Continuous (fun _ : ℝ => d) := continuous_const
  have hu' : (∫ x in (0 : ℝ)..period, u x) ≤ R ^ 2 * period :=
    (div_le_iff₀ zmd_period_pos).mp (h2 v hv)
  have hw' : (∫ x in (0 : ℝ)..period, w x) ≤ R ^ 2 * period :=
    (div_le_iff₀ zmd_period_pos).mp (h1 v hv)
  apply (div_le_iff₀ zmd_period_pos).mpr
  calc
    _ ≤ ∫ x in (0 : ℝ)..period, k * (u x + w x) + d := by
      exact intervalIntegral.integral_mono_on zmd_period_pos.le
        (hg.intervalIntegrable _ _)
        ((hku.add hd).intervalIntegrable _ _) (fun x _ => h x)
    _ = k * ((∫ x in (0 : ℝ)..period, u x) +
        (∫ x in (0 : ℝ)..period, w x)) + period * d := by
      rw [intervalIntegral.integral_add (hku.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hu.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ k * (R ^ 2 * period + R ^ 2 * period) + period * d :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu' hw') hk) le_rfl
    _ = (k * (R ^ 2 + R ^ 2) + d) * period := by ring

private lemma zmd_norm_div {M : ℝ} {a : ℂ}
    (ha : ‖a⁻¹‖ ≤ M) (z : ℂ) :
    ‖z / a‖ ≤ M * ‖z‖ := by
  rw [div_eq_mul_inv, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

private lemma zmd_linear_bound {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (x y : ℝ) :
    M * (x + y) ≤ M / (2 * R) * (x ^ 2 + y ^ 2) + M * R := by
  calc
    _ ≤ M * ((x ^ 2 + y ^ 2) / (2 * R) + R) := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 2 * R)]
      nlinarith [sq_nonneg (x - R), sq_nonneg (y - R)]
    _ = _ := by ring

private lemma zmd_numerator {r b M R : ℝ} {a A H : Fn}
    (hr : 0 < r) (hM : 0 ≤ M) (hR : 0 < R)
    (hh : StripFunction r H) (hA : StripFunction r A)
    (hn : StripFunction r ((H - A) / a))
    (he : ∀ z ∈ strip r, GoodValue b M (a z))
    (h1 : rowBound 2 A r R) (h2 : rowBound 2 H r R) :
    ‖Phase.phaseMean ((H - A) / a)‖ ≤ 2 * M * R := by
  have hv : |(0 : ℝ)| ≤ r := by simpa using hr.le
  calc
    _ ≤ (∫ x in (0 : ℝ)..period, ‖((H - A) / a) (x : ℂ)‖) / period :=
      zmd_norm_mean_le _
    _ ≤ M / (2 * R) * (R ^ 2 + R ^ 2) + M * R := by
      refine zmd_majorize hh hA h2 h1 hv
        (zmd_axis_cont hr hn).norm (by positivity) ?_
      intro x
      simp only [Pi.div_apply, Pi.sub_apply, Complex.ofReal_zero,
        zero_mul, add_zero]
      calc
        _ ≤ M * ‖H (x : ℂ) - A (x : ℂ)‖ :=
          zmd_norm_div (he _ (zmd_axis_mem hr x)).2.2.2 _
        _ ≤ M * (‖H (x : ℂ)‖ + ‖A (x : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hM
        _ ≤ _ := zmd_linear_bound hM hR _ _
    _ = 2 * M * R := by
      field_simp
      <;> ring

private lemma zmd_quotient_square {M D : ℝ} {a c : ℂ}
    (hM : 0 ≤ M) (hc : ‖c‖ ≤ D) (ha : ‖a⁻¹‖ ≤ M)
    (x y : ℂ) :
    ‖(x - y + c) / a‖ ^ 2 ≤
      4 * M ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 4 * M ^ 2 * D ^ 2 := by
  have htop : ‖(x - y + c) / a‖ ≤ M * (‖x‖ + ‖y‖ + D) := by
    refine (zmd_norm_div ha _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hM
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hc)
  calc
    _ ≤ (M * (‖x‖ + ‖y‖ + D)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htop 2
    _ = M ^ 2 * (‖x‖ + ‖y‖ + D) ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 4 * D ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      nlinarith only [sq_nonneg (‖x‖ - ‖y‖),
        sq_nonneg (‖x‖ - D), sq_nonneg (‖y‖ - D),
        sq_nonneg ‖x‖, sq_nonneg ‖y‖, sq_nonneg D]
    _ = _ := by ring

private lemma zmd_final_bound {M R q : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hq : 0 ≤ q) :
    4 * M ^ 2 * (R ^ 2 + R ^ 2) +
        4 * M ^ 2 * (2 * M * R * q) ^ 2 ≤
      (10 * (M + 1) ^ 2 * (1 + q) * R) ^ 2 := by
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem division_zero_correction {r b M : ℝ} (hr : 0 < r) (hb : 0 < b)
    (a A H : Fn) (ha : StripFunction r a) (hh : StripFunction r H) (hA : StripFunction r A)
    (he : ∀ z ∈ strip r, GoodValue b M (a z))
    {R : ℝ} (hR : 0 < R) (h1 : rowBound 2 A r R) (h2 : rowBound 2 H r R) :
    ∃ (B : Fn) (C : ℂ), StripFunction r B ∧ MeanZero B ∧
      (∀ z ∈ strip r, A z + a z * B z = H z + C) ∧
      rowBound 2 B r ((10 * (M+1)^2 * (1+b⁻¹)) * R) := by
  have hM : 0 ≤ M :=
    (norm_nonneg _).trans (he _ (zmd_axis_mem hr 0)).2.1
  have hne : ∀ z ∈ strip r, a z ≠ 0 := by
    intro z hz hzero
    have hp := (he z hz).1
    rw [hzero, Complex.zero_re] at hp
    exact (not_le_of_gt hb) hp
  have hOne : StripFunction r (1 : Fn) :=
    zmd_const (1 : ℂ) (by simp)
  have hi : StripFunction r ((1 : Fn) / a) := zmd_div hOne ha hne
  have hn : StripFunction r ((H - A) / a) :=
    zmd_div (zmd_sub hh hA) ha hne
  have hden_re : b ≤ (Phase.phaseMean ((1 : Fn) / a)).re := by
    apply zmd_mean_re_lower hr hi
    intro x
    change b ≤ (1 / a (x : ℂ)).re
    rw [one_div]
    exact (he _ (zmd_axis_mem hr x)).2.2.1
  have hden : b ≤ ‖Phase.phaseMean ((1 : Fn) / a)‖ :=
    hden_re.trans (Complex.re_le_norm _)
  have hden_ne : Phase.phaseMean ((1 : Fn) / a) ≠ 0 :=
    norm_pos_iff.mp (hb.trans_le hden)
  have hcReal : conj (Phase.divisionConstant a A H) =
      Phase.divisionConstant a A H := by
    unfold Phase.divisionConstant
    rw [map_div₀, map_neg, zmd_mean_conj hr hn, zmd_mean_conj hr hi]
  have hnum : ‖Phase.phaseMean ((H - A) / a)‖ ≤ 2 * M * R :=
    zmd_numerator hr hM hR hh hA hn he h1 h2
  have hcBound : ‖Phase.divisionConstant a A H‖ ≤ 2 * M * R * b⁻¹ := by
    rw [Phase.divisionConstant, norm_div, norm_neg]
    apply (div_le_iff₀ (hb.trans_le hden)).mpr
    calc
      ‖Phase.phaseMean ((H - A) / a)‖ ≤ 2 * M * R := hnum
      _ = 2 * M * R * b⁻¹ * b := by
        rw [mul_assoc (2 * M * R) b⁻¹ b, inv_mul_cancel₀ hb.ne', mul_one]
      _ ≤ 2 * M * R * b⁻¹ * ‖Phase.phaseMean ((1 : Fn) / a)‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)
  have hB : StripFunction r (Phase.divisionTarget a A H) := by
    exact zmd_div
      (zmd_add (zmd_sub hh hA)
        (zmd_const (Phase.divisionConstant a A H) hcReal)) ha hne
  refine ⟨Phase.divisionTarget a A H, Phase.divisionConstant a A H,
    hB, ?_, ?_, ?_⟩
  · have hz := Phase.divisionTarget_mean_zero a A H
      (zmd_trace hr hn) (zmd_trace hr hi) hden_ne
    unfold Phase.phaseMean at hz
    have hp : (period : ℂ) ≠ 0 := by
      exact_mod_cast zmd_period_pos.ne'
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp)
  · intro z hz
    exact Phase.quotient_balance a A H (Phase.divisionConstant a A H)
      z (hne z hz)
  · intro v hv
    refine le_trans ?_ (zmd_final_bound hM hR (inv_nonneg.mpr hb.le))
    refine zmd_majorize hh hA h2 h1 hv
      ((zmd_row_cont hB hv).norm.pow 2) (by positivity) ?_
    intro x
    exact zmd_quotient_square hM hcBound
      (he _ (zmd_row_mem hv x)).2.2.2
      (H ((x : ℂ) + (v : ℂ) * Complex.I))
      (A ((x : ℂ) + (v : ℂ) * Complex.I))

end TwistBand
