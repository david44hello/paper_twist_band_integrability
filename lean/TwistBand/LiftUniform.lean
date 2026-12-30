-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.LargeStrip
public import TwistBand.PolynomialGrowth
public import TwistBand.SmoothShift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Kernel Row

private lemma lift_uniform_speed {u : ℝ → ℝ} (hb : BoundedSlopes u) :
    ∃ L : ℝ, boundedSpeed u L := by
  obtain ⟨m, L, hm, hL, h⟩ := hb
  have hordered : ∀ x y : ℝ, x ≤ y → |u y - u x| ≤ L * |y - x| := by
    intro x y hxy
    have hd := sub_nonneg.mpr hxy
    obtain ⟨h₁, h₂⟩ := h x y hxy
    have hu : 0 ≤ u y - u x := (mul_nonneg hm.le hd).trans h₁
    rw [abs_of_nonneg hu, abs_of_nonneg hd]
    exact h₂
  refine ⟨L, hL, ?_⟩
  intro x y
  rcases le_total y x with hyx | hxy
  · exact hordered y x hyx
  · rw [abs_sub_comm (u x) (u y), abs_sub_comm x y]
    exact hordered x y hxy

private lemma lift_uniform_deriv {u : ℝ → ℝ} {L : ℝ}
    (hl : boundedSpeed u L) (hd : Differentiable ℝ u) (x : ℝ) :
    ‖deriv u x‖ ≤ L := by
  have hlip (y : ℝ) : ‖u y - u x‖ ≤ L * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using hl.2 y x
  first
  | exact norm_deriv_le_of_lip' hl.1.le (Eventually.of_forall hlip)
  | have ht := hasDerivAt_iff_tendsto_slope.mp (hd x).hasDerivAt
    apply le_of_tendsto ht.norm
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ x := hy
    rw [slope_def_field, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).2 (hlip y)

private lemma lift_uniform_estimates {K u : ℝ → ℝ} {V : ℝ → ℂ → ℂ}
    (hk : Moments K) (hu : PositiveSpeed u) (hb : BoundedSlopes u)
    (hv : FilterLift K u V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ z : ℂ, ‖deriv (V s) z‖ ≤ C * Real.exp (|z.im| / s)) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ z ∈ strip r,
        ‖V s z - Complex.ofReal (u z.re)‖ ≤
          C * (s + r * Real.exp (r / s))) := by
  obtain ⟨L, hl⟩ := lift_uniform_speed hb
  have hd : Differentiable ℝ u := hu.1.differentiable one_ne_zero
  have hc : Continuous u := hu.1.continuous
  let C : ℝ := max (1 + L) (L * mass1 K)
  have h₁ : 1 + L ≤ C := le_max_left _ _
  have h₂ : L * mass1 K ≤ C := le_max_right _ _
  have hC : 0 < C := (add_pos one_pos hl.1).trans_le h₁
  refine ⟨C, hC, ?_⟩
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hpos, hv.derivative 1 one_pos] with s hs herr
  obtain ⟨ha, _, _, _, hr, _, ht⟩ := cutoff_lift_laws (hv.cutoff s hs)
  have hreal : ∀ x : ℝ, ‖V s x - Complex.ofReal (u x)‖ ≤ C * s := by
    intro x
    rw [hr x, hv.axis s hs, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hshift := (smooth_shift hk hc hl x (hd x)).2.1 s
    rw [abs_of_pos hs] at hshift
    calc
      |smooth K u s x - u x| ≤ L * s * mass1 K := hshift
      _ = (L * mass1 K) * s := by ring
      _ ≤ C * s := mul_le_mul_of_nonneg_right h₂ hs.le
  have haxis : ∀ x : ℝ, ‖deriv (V s) (x : ℂ)‖ ≤ C := by
    intro x
    have hx : (x : ℂ) ∈ strip s := by
      change |(x : ℂ).im| ≤ s
      simpa only [Complex.ofReal_im, abs_zero] using hs.le
    have he := herr (x : ℂ) hx
    rw [Complex.ofReal_re] at he
    have hdu : ‖Complex.ofReal (deriv u x)‖ ≤ L := by
      rw [Complex.norm_real]
      exact lift_uniform_deriv hl hd x
    calc
      ‖deriv (V s) (x : ℂ)‖ ≤
          ‖deriv (V s) (x : ℂ) - Complex.ofReal (deriv u x)‖ +
            ‖Complex.ofReal (deriv u x)‖ := by
              simpa only [sub_add_cancel] using
                norm_add_le
                  (deriv (V s) (x : ℂ) - Complex.ofReal (deriv u x))
                  (Complex.ofReal (deriv u x))
      _ ≤ 1 + L := add_le_add he hdu
      _ ≤ C := h₁
  have hg := trig_growth hs hC.le ht haxis
  exact ⟨hg, lift_displacement hs hC.le ha hreal hg⟩

theorem filter_wide_bounds {K u : ℝ → ℝ} {V : ℝ → ℂ → ℂ}
    (hk : Moments K) (hu : PositiveSpeed u) (hb : BoundedSlopes u) (hv : FilterLift K u V) :
    nearAxes V u width ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ z ∈ strip s, ‖V s z - Complex.ofReal (u z.re)‖ ≤ M*s) ∧
      (∀ z ∈ strip (width s), ‖deriv (V s) z‖ ≤ M / Real.sqrt s) := by
  obtain ⟨C, hC, hest⟩ := lift_uniform_estimates hk hu hb hv
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨hwide, hlim⟩ := wide_strip_limits
  constructor
  · intro ε hε
    have hlim' :
        Tendsto (fun s : ℝ => C * (s + width s * Real.exp (width s / s)))
          (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul C
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        C * (s + width s * Real.exp (width s / s)) < ε :=
      hlim'.eventually (gt_mem_nhds hε)
    filter_upwards [hpos, hwide, hest, hsmall] with s hs hw he hεs
    intro z hz
    have hwpos : 0 ≤ width s := (hs.trans hw.1).le
    exact (he.2 (width s) hwpos z hz).trans hεs.le
  · let M : ℝ := C * (1 + Real.exp 1)
    have hCM : C ≤ M := by
      exact le_mul_of_one_le_right hC.le
        (le_add_of_nonneg_right (Real.exp_pos 1).le)
    have hM : 0 < M := hC.trans_le hCM
    refine ⟨M, hM, ?_⟩
    filter_upwards [hpos, hwide, hest] with s hs hw he
    constructor
    · intro z hz
      calc
        ‖V s z - Complex.ofReal (u z.re)‖ ≤
            C * (s + s * Real.exp (s / s)) := he.2 s hs.le z hz
        _ = M * s := by
          rw [div_self hs.ne']
          dsimp [M]
          ring
    · intro z hz
      have him : |z.im| ≤ width s := hz
      have hexp : Real.exp (|z.im| / s) ≤ (Real.sqrt s)⁻¹ :=
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right him hs.le)).trans hw.2
      calc
        ‖deriv (V s) z‖ ≤ C * Real.exp (|z.im| / s) := he.1 z
        _ ≤ M * (Real.sqrt s)⁻¹ :=
          mul_le_mul hCM hexp (Real.exp_pos _).le hM.le
        _ = M / Real.sqrt s := (div_eq_mul_inv _ _).symm

end TwistBand
