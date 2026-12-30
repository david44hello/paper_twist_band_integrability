-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Taylor
public import TwistBand.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem moving_frame_eq (γ V : ℝ → ℝ) (y x z : ℝ) :
    frame γ V y x z = x • frame γ V y 1 0 + z • frame γ V y 0 1 := by
  apply Prod.ext
  · change speed V y * x = x * (speed V y * 1) + z * (speed V y * 0)
    ring
  · change speed V y * slope γ V y * x + z / speed V y =
      x * (speed V y * slope γ V y * 1 + 0 / speed V y) +
      z * (speed V y * slope γ V y * 0 + 1 / speed V y)
    simp only [div_eq_mul_inv]
    ring

private theorem moving_inv_sub (γ V : ℝ → ℝ) (y : ℝ) (a b c : Plane) (t : ℝ) :
    Motion.inv γ V y (a - b - t • c) =
      Motion.inv γ V y a - Motion.inv γ V y b - t • Motion.inv γ V y c := by
  apply Prod.ext
  · change (a.1 - b.1 - t * c.1) / speed V y =
      a.1 / speed V y - b.1 / speed V y - t * (c.1 / speed V y)
    simp only [div_eq_mul_inv]
    ring
  · change speed V y *
        ((a.2 - b.2 - t * c.2) - slope γ V y * (a.1 - b.1 - t * c.1)) =
      speed V y * (a.2 - slope γ V y * a.1) -
        speed V y * (b.2 - slope γ V y * b.1) -
        t * (speed V y * (c.2 - slope γ V y * c.1))
    ring

private theorem moving_smul_bound {p : Plane} {K : ℝ} (t : ℝ) (hp : ‖p‖ ≤ K) :
    ‖t • p‖ ≤ |t| * K := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

private theorem moving_bilinear_bound
    {H : Plane →L[ℝ] Plane →L[ℝ] Plane} {e n : Plane} {C A : ℝ}
    (hC : 0 < C) (hH : ‖H‖ ≤ C) (he : ‖e‖ ≤ A) (hn : ‖n‖ ≤ A) :
    ‖H e n‖ ≤ C * A^2 := by
  have hA : 0 ≤ A := (norm_nonneg e).trans he
  calc
    ‖H e n‖ ≤ ‖H e‖ * ‖n‖ := (H e).le_opNorm n
    _ ≤ (‖H‖ * ‖e‖) * ‖n‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm e) (norm_nonneg n)
    _ ≤ (C * A) * A :=
      mul_le_mul (mul_le_mul hH he (norm_nonneg _) hC.le) hn
        (norm_nonneg _) (mul_nonneg hC.le hA)
    _ = C * A^2 := by ring

private theorem moving_quadratic_bound
    (H : Plane →L[ℝ] Plane →L[ℝ] Plane) (e n : Plane) (x z K : ℝ)
    (hen : ‖H e n‖ ≤ K) (hne : ‖H n e‖ ≤ K) (hnn : ‖H n n‖ ≤ K) :
    ‖H (x • e + z • n) (x • e + z • n) - x^2 • H e e‖ ≤
      K * (2 * |x*z| + z^2) := by
  have hsplit (p : Plane) :
      H (x • e + z • n) p = x • H e p + z • H n p := by
    rw [map_add, map_smul, map_smul] <;> rfl
  have heq :
      H (x • e + z • n) (x • e + z • n) - x^2 • H e e =
        ((x*z) • H e n + (z*x) • H n e) + z^2 • H n n := by
    rw [hsplit]
    simp only [map_add, map_smul, smul_add, smul_smul, pow_two]
    abel
  rw [heq]
  calc
    _ ≤ ‖(x*z) • H e n + (z*x) • H n e‖ + ‖z^2 • H n n‖ :=
      norm_add_le _ _
    _ ≤ (|x*z| * K + |z*x| * K) + |z^2| * K :=
      add_le_add
        ((norm_add_le _ _).trans
          (add_le_add (moving_smul_bound (x*z) hen) (moving_smul_bound (z*x) hne)))
        (moving_smul_bound (z^2) hnn)
    _ = K * (2 * |x*z| + z^2) := by
      rw [mul_comm z x, abs_of_nonneg (sq_nonneg z)]
      ring

private theorem moving_cubic_bound (x z : ℝ) (hs : |x| + |z| ≤ 1) :
    (|x| + |z|)^3 ≤ 3 * (|x|^3 + |x*z| + z^2) := by
  have hz : |z| ≤ 1 := (le_add_of_nonneg_left (abs_nonneg x)).trans hs
  rw [abs_mul, ← sq_abs z]
  calc
    (|x| + |z|)^3 =
        |x|^3 + 3 * (|x| * |z|) * (|x| + |z|) + |z|^2 * |z| := by ring
    _ ≤ |x|^3 + 3 * (|x| * |z|) * 1 + |z|^2 * 1 :=
      add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
        (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
    _ ≤ 3 * (|x|^3 + |x| * |z| + |z|^2) := by
      linarith only [pow_nonneg (abs_nonneg x) 3, sq_nonneg |z|]

private theorem moving_error_bound
    {H : Plane →L[ℝ] Plane →L[ℝ] Plane} {e n w q : Plane} {C A x z : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hH : ‖H‖ ≤ C)
    (he : ‖e‖ ≤ A) (hn : ‖n‖ ≤ A)
    (hw : w = x • e + z • n) (hw' : ‖w‖ ≤ A * (|x| + |z|))
    (hs : |x| + |z| ≤ 1) (hq : ‖q - H w w‖ ≤ C * ‖w‖^3) :
    ‖q - x^2 • H e e‖ ≤
      (3 * (C * A^3) + 2 * (C * A^2)) * (|x|^3 + |x*z| + z^2) := by
  have hcubic :
      ‖q - H w w‖ ≤ 3 * (C * A^3) * (|x|^3 + |x*z| + z^2) := by
    calc
      ‖q - H w w‖ ≤ C * ‖w‖^3 := hq
      _ ≤ C * (A * (|x| + |z|))^3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg w) hw' 3) hC.le
      _ = C * A^3 * (|x| + |z|)^3 := by ring
      _ ≤ C * A^3 * (3 * (|x|^3 + |x*z| + z^2)) :=
        mul_le_mul_of_nonneg_left (moving_cubic_bound x z hs) (by positivity)
      _ = 3 * (C * A^3) * (|x|^3 + |x*z| + z^2) := by ring
  have hquad :
      ‖H w w - x^2 • H e e‖ ≤ 2 * (C * A^2) * (|x|^3 + |x*z| + z^2) := by
    rw [hw]
    calc
      _ ≤ C * A^2 * (2 * |x*z| + z^2) :=
        moving_quadratic_bound H e n x z (C * A^2)
          (moving_bilinear_bound hC hH he hn)
          (moving_bilinear_bound hC hH hn he)
          (moving_bilinear_bound hC hH hn hn)
      _ ≤ C * A^2 * (2 * (|x|^3 + |x*z| + z^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [pow_nonneg (abs_nonneg x) 3, sq_nonneg z]
      _ = 2 * (C * A^2) * (|x|^3 + |x*z| + z^2) := by ring
  calc
    ‖q - x^2 • H e e‖ =
        ‖(q - H w w) + (H w w - x^2 • H e e)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖q - H w w‖ + ‖H w w - x^2 • H e e‖ := norm_add_le _ _
    _ ≤ 3 * (C * A^3) * (|x|^3 + |x*z| + z^2) +
        2 * (C * A^2) * (|x|^3 + |x*z| + z^2) :=
      add_le_add hcubic hquad
    _ = _ := by ring

theorem moving_taylor {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ} {U : Set Plane}
    (hl : linearShear F γ V α) (hb : frameBounds γ V)
    (ht : uniformTaylor F U (point γ V '' Icc (0:ℝ) period)) :
    compactQuad F U γ V α := by
  obtain ⟨A, hA, hB⟩ := hb
  obtain ⟨C, r, hC, hr, hT⟩ := ht
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let D := 3 * (C * A^3) + 2 * (C * A^2)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hD' : C * A^2 ≤ D := by
    have h₂ : 0 ≤ C * A^2 := by positivity
    have h₃ : 0 ≤ C * A^3 := by positivity
    dsimp [D]
    linarith only [h₂, h₃]
  refine ⟨A * D, min 1 (r / A), mul_pos hA0 hD,
    lt_min zero_lt_one (div_pos hr hA0), ?_⟩
  intro y hy
  obtain ⟨hH, hTaylor⟩ := hT (point γ V y) ⟨y, hy, rfl⟩
  obtain ⟨he, hn, _⟩ := hB y
  have hinv := (hB (y + α)).2.2
  constructor
  · unfold quadTerm
    refine (hinv _).trans (mul_le_mul_of_nonneg_left ?_ hA0.le)
    exact (moving_bilinear_bound hC hH he he).trans hD'
  · intro x z hxz
    have hs : |x| + |z| ≤ 1 := hxz.trans (min_le_left _ _)
    have hframe := moving_frame_eq γ V y x z
    have hw : ‖frame γ V y x z‖ ≤ A * (|x| + |z|) := by
      rw [hframe]
      calc
        _ ≤ ‖x • frame γ V y 1 0‖ + ‖z • frame γ V y 0 1‖ :=
          norm_add_le _ _
        _ ≤ |x| * A + |z| * A :=
          add_le_add (moving_smul_bound x he) (moving_smul_bound z hn)
        _ = A * (|x| + |z|) := by ring
    have hwr : ‖frame γ V y x z‖ ≤ r := by
      apply hw.trans
      rw [mul_comm A]
      exact (le_div_iff₀ hA0).mp (hxz.trans (min_le_right _ _))
    obtain ⟨hu, hrem⟩ := hTaylor (frame γ V y x z) hwr
    refine ⟨hu, ?_⟩
    have hbound := moving_error_bound hC hA0 hH he hn hframe hw hs hrem
    unfold rem step quadTerm
    rw [← hl y x z, ← moving_inv_sub]
    rw [mul_assoc A D]
    exact (hinv _).trans (mul_le_mul_of_nonneg_left hbound hA0.le)

end TwistBand
