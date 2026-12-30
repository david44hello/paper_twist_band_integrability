-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem good_value_perturb {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (x : ℝ) (hx : x ∈ Icc m M)
    (z : ℂ) (hz : ‖z - (x : ℂ)‖ ≤ m/2) :
    GoodValue (min (m/2) ((m/2)/(2*M)^2)) (max (2*M) (2/m)) z := by
  have hre : m / 2 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - (x : ℂ))).trans hz
    rw [Complex.sub_re, Complex.ofReal_re] at h
    linarith [(abs_le.mp h).1, hx.1]
  have hlo : m / 2 ≤ ‖z‖ :=
    hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hhi : ‖z‖ ≤ 2 * M := by
    calc
      ‖z‖ = ‖z - (x : ℂ) + (x : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * M := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le hx.1)]
        linarith [hx.2]
  have hn : 0 < ‖z‖ := (half_pos hm).trans_le hlo
  refine ⟨(min_le_left _ _).trans hre, hhi.trans (le_max_left _ _),
    (min_le_right _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
  · rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    calc
      m / 2 / (2 * M) ^ 2 ≤ m / 2 / ‖z‖ ^ 2 :=
        div_le_div_of_nonneg_left (half_pos hm).le (pow_pos hn 2)
          (pow_le_pow_left₀ hn.le hhi 2)
      _ ≤ z.re / ‖z‖ ^ 2 :=
        div_le_div_of_nonneg_right hre (sq_nonneg _)
  · rw [norm_inv, ← one_div, div_le_div_iff₀ hn hm]
    linarith

theorem uniform_good_perturb {x : ℝ → ℝ} (hc : Continuous x) (hp : Function.Periodic x period)
    (hx : ∀ y, 0 < x y) {f : ℝ → ℂ → ℂ}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ strip s,
        ‖f s z - Complex.ofReal (x z.re)‖ ≤ ε) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ strip s, GoodValue b M (f s z) := by
  have hper : 0 < period := by
    unfold period
    positivity
  have hne : (Icc (0 : ℝ) period).Nonempty := ⟨0, le_rfl, hper.le⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨c, hcmem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  have hbound (y : ℝ) : x y ∈ Icc (x a) (x c) := by
    let n : ℤ := ⌊y / period⌋
    have h₁ : (n : ℝ) * period ≤ y :=
      (le_div_iff₀ hper).mp (Int.floor_le (y / period))
    have h₂ : y < ((n : ℝ) + 1) * period :=
      (div_lt_iff₀ hper).mp (Int.lt_floor_add_one (y / period))
    have hy : y - n • period ∈ Icc (0 : ℝ) period := by
      rw [zsmul_eq_mul]
      constructor <;> linarith
    have heq : x y = x (y - n • period) := by
      simpa only [sub_add_cancel] using (hp.zsmul n) (y - n • period)
    rw [heq]
    exact ⟨hmin hy, hmax hy⟩
  have hm : 0 < x a := hx a
  have hM : x a ≤ x c := hmin hcmem
  have htwo : 0 < 2 * x c := mul_pos (by norm_num) (hx c)
  refine ⟨min (x a / 2) ((x a / 2) / (2 * x c) ^ 2),
    max (2 * x c) (2 / x a),
    lt_min (half_pos hm) (div_pos (half_pos hm) (pow_pos htwo 2)),
    htwo.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [he (x a / 2) (half_pos hm)] with s hs
  intro z hz
  exact good_value_perturb hm hM (x z.re) (hbound z.re) (f s z) (hs z hz)

end TwistBand
