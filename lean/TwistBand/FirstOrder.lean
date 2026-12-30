-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem secant_rem_bound {x z h C M : ℝ} {p q : Plane}
    (hC : 0 < C) (hM : 0 < M) (hh : |h| ≤ 1)
    (hx : |x| ≤ M * |h|) (hz : |z| ≤ M * |h|)
    (hq : ‖q‖ ≤ C)
    (hp : ‖p - x^2 • q‖ ≤ C * (|x|^3 + |x*z| + z^2)) :
    ‖p‖ ≤ C * (M^3 + 3*M^2) * h^2 := by
  have hx2 : x^2 ≤ M^2 * h^2 := by
    simpa only [mul_pow, sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have hz2 : z^2 ≤ M^2 * h^2 := by
    simpa only [mul_pow, sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg z) hz 2)
  have hxM : |x| ≤ M :=
    hx.trans (mul_le_of_le_one_right hM.le hh)
  have hx3 : |x|^3 ≤ M^3 * h^2 := by
    calc
      |x|^3 = x^2 * |x| := by rw [pow_succ _ 2, sq_abs]
      _ ≤ (M^2 * h^2) * M :=
        mul_le_mul hx2 hxM (abs_nonneg x) (by positivity)
      _ = M^3 * h^2 := by ring
  have hxz : |x*z| ≤ M^2 * h^2 := by
    rw [abs_mul]
    calc
      |x| * |z| ≤ (M * |h|) * (M * |h|) :=
        mul_le_mul hx hz (abs_nonneg z) (by positivity)
      _ = M^2 * h^2 := by rw [← sq, mul_pow, sq_abs]
  have hterm : ‖x^2 • q‖ ≤ M^2 * h^2 * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul hx2 hq (norm_nonneg q) (by positivity)
  calc
    ‖p‖ = ‖(p - x^2 • q) + x^2 • q‖ := by rw [sub_add_cancel]
    _ ≤ ‖p - x^2 • q‖ + ‖x^2 • q‖ := norm_add_le _ _
    _ ≤ C * (|x|^3 + |x*z| + z^2) + M^2 * h^2 * C :=
      add_le_add hp hterm
    _ ≤ C * (M^3 * h^2 + M^2 * h^2 + M^2 * h^2) + M^2 * h^2 * C :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hx3 hxz) hz2) hC.le) le_rfl
    _ = C * (M^3 + 3*M^2) * h^2 := by ring

theorem first_order_of_quadratic {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (hq : quadratic F γ V α) (hb : boundedSecants γ V (twistB F γ V α))
    (ha : advances F γ V α) : firstOrder (u V) (v γ V) (twistB F γ V α) α := by
  obtain ⟨C, r, B, hC, hr, hB⟩ := hq
  obtain ⟨m, M, _, hM, _, hs⟩ := hb
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨C * (M^3 + 3*M^2), min 1 (r / (2*M)), by positivity, ?_, ?_⟩
  · exact lt_min zero_lt_one (div_pos hr (by positivity))
  intro h _ hh y
  obtain ⟨_, hu, hv, _⟩ := hs h y
  have hh1 : |h| ≤ 1 := hh.trans (min_le_left _ _)
  have hhr : |h| ≤ r / (2*M) := hh.trans (min_le_right _ _)
  have hsmall : |u V h y| + |v γ V h y| ≤ r := by
    calc
      |u V h y| + |v γ V h y| ≤ M * |h| + M * |h| := add_le_add hu hv
      _ = |h| * (2*M) := by ring
      _ ≤ r := (le_div_iff₀ (by positivity : 0 < 2*M)).mp hhr
  have hrem := secant_rem_bound hC hMp hh1 hu hv (hB y).1
    ((hB y).2 (u V h y) (v γ V h y) hsmall)
  rw [Motion.rem, ha h y] at hrem
  change max ‖u V h (y+α) - (u V h y + twistB F γ V α y * v γ V h y)‖
    ‖v γ V h (y+α) - v γ V h y‖ ≤ C * (M^3 + 3*M^2) * h^2 at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hrem
  refine ⟨hrem.2, ?_⟩
  rw [show u V h (y+α) - u V h y - twistB F γ V α y * v γ V h y =
    u V h (y+α) - (u V h y + twistB F γ V α y * v γ V h y) by ring]
  exact hrem.1

end TwistBand
