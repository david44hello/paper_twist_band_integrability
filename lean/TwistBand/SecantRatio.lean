-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.SecantRatio

-- Throughout, h is the positive magnitude of the secant increment.
-- The horizontal component u may have either sign.
-- This file has not been run through Lean, as requested.

theorem absSubBound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le a (-b))

theorem coefficientBound {a u h M : ℝ}
    (ha : |a| ≤ M) (hu : |u| ≤ M * h) :
    |a * u| ≤ M ^ 2 * h := by
  rw [abs_mul, sq, mul_assoc]
  exact mul_le_mul ha hu (abs_nonneg u) ((abs_nonneg a).trans ha)

-- The exact reciprocal-square expansion and uniform bounds for both
-- rational factors on the interval [-1/2, 1/2].
theorem inverseSquareExpansion {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 / (1 + x) ^ 2 =
      1 - 2 * x + x ^ 2 * ((3 + 2 * x) / (1 + x) ^ 2) ∧
    |1 / (1 + x) ^ 2| ≤ 4 ∧
    |(3 + 2 * x) / (1 + x) ^ 2| ≤ 16 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hp : 0 < 1 + x := by
    linarith only [hl]
  have hs : 0 < (1 + x) ^ 2 := pow_pos hp 2
  have hd : (1 : ℝ) / 4 ≤ (1 + x) ^ 2 := by
    nlinarith only [hl, sq_nonneg (x + 1 / 2)]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hp.ne'] <;> ring
  · rw [abs_div, abs_one, abs_of_pos hs, div_le_iff₀ hs]
    linarith only [hd]
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    constructor <;> linarith only [hl, hu, hd]

-- Dividing the vertical Taylor remainder by u² costs two powers of h.
theorem verticalError {u r₂ h D m M : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hM : 0 ≤ M)
    (huL : m * h ≤ |u|)
    (hr₂ : |r₂| ≤ M * h ^ 3 * (1 + |D|)) :
    |r₂ / u ^ 2| ≤ (M / m ^ 2) * (h * (1 + |D|)) := by
  have hu0 : 0 < |u| := (mul_pos hm hh).trans_le huL
  have hu2 : (m * h) ^ 2 ≤ |u| ^ 2 := by
    simpa only [sq] using
      (mul_le_mul huL huL (mul_pos hm hh).le hu0.le)
  rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hu0 2)]
  calc
    |r₂| ≤ M * h ^ 3 * (1 + |D|) := hr₂
    _ = (M / m ^ 2) * (h * (1 + |D|)) * (m * h) ^ 2 := by
      field_simp [hm.ne'] <;> ring
    _ ≤ (M / m ^ 2) * (h * (1 + |D|)) * |u| ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)

-- Isolate the leading horizontal displacement b*u*D.
-- For h ≤ 1 the Taylor bound supplies the factor h² multiplying |D|.
-- For h ≥ 1 the direct bound on |du/u| suffices.
theorem horizontalError {u du b d h D r₁ m M : ℝ}
    (hm : 0 < m) (hh : 0 < h)
    (hdu : du = u ^ 2 * (b * D + d) + r₁)
    (huL : m * h ≤ |u|) (huU : |u| ≤ M * h)
    (hx : |du / u| ≤ 1 / 2)
    (hr₁ : |r₁| ≤ M * h ^ 3 * (1 + |D|))
    (hb : |b| ≤ M) (hd : |d| ≤ M) :
    |du / u - b * u * D| ≤
      (1 + M ^ 2 + M / m) * (h + h * min h 1 * |D|) := by
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  have hMm : 0 ≤ M / m := by positivity
  have hu0 : 0 < |u| := (mul_pos hm hh).trans_le huL
  have hu : u ≠ 0 := abs_pos.mp hu0
  rcases le_total h 1 with h1 | h1
  · rw [min_eq_left h1]
    have hr : |r₁ / u| ≤ M / m * h ^ 2 * (1 + |D|) := by
      rw [abs_div, div_le_iff₀ hu0]
      calc
        |r₁| ≤ M * h ^ 3 * (1 + |D|) := hr₁
        _ = M / m * h ^ 2 * (1 + |D|) * (m * h) := by
          field_simp [hm.ne'] <;> ring
        _ ≤ M / m * h ^ 2 * (1 + |D|) * |u| :=
          mul_le_mul_of_nonneg_left huL (by positivity)
    have he : du / u - b * u * D = d * u + r₁ / u := by
      rw [hdu]
      field_simp [hu] <;> ring
    have hh2 : h ^ 2 ≤ h := by
      simpa only [sq, mul_one] using
        (mul_le_mul_of_nonneg_left h1 hh.le)
    rw [he]
    calc
      |d * u + r₁ / u| ≤ |d * u| + |r₁ / u| := abs_add_le _ _
      _ ≤ M ^ 2 * h + M / m * h ^ 2 * (1 + |D|) :=
        add_le_add (coefficientBound hd huU) hr
      _ = M ^ 2 * h + M / m * (h ^ 2 + h * h * |D|) := by
        ring
      _ ≤ M ^ 2 * (h + h * h * |D|) +
          M / m * (h + h * h * |D|) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) (sq_nonneg M))
          (mul_le_mul_of_nonneg_left (add_le_add hh2 le_rfl) hMm)
      _ = (M ^ 2 + M / m) * (h + h * h * |D|) := by
        ring
      _ ≤ (1 + M ^ 2 + M / m) * (h + h * h * |D|) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hMm]) (by positivity)
  · rw [min_eq_right h1, mul_one]
    have hx' : |du / u| ≤ h :=
      hx.trans (by linarith only [h1])
    have hb' : |b * u * D| ≤ M ^ 2 * h * |D| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (coefficientBound hb huU) (abs_nonneg D)
    calc
      |du / u - b * u * D| ≤ |du / u| + |b * u * D| :=
        absSubBound _ _
      _ ≤ h + M ^ 2 * h * |D| := add_le_add hx' hb'
      _ = 1 * h + M ^ 2 * (h * |D|) := by ring
      _ ≤ (1 + M ^ 2 + M / m) * h +
          (1 + M ^ 2 + M / m) * (h * |D|) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (by linarith only [sq_nonneg M, hMm]) hh.le)
          (mul_le_mul_of_nonneg_right
            (by linarith only [hMm]) (by positivity))
      _ = (1 + M ^ 2 + M / m) * (h + h * |D|) := by ring

-- The two weights needed for the linear terms in the expansion.
-- The first estimate also derives the auxiliary bound on |du/u|.
theorem weightedHorizontal {x A h D M K : ℝ}
    (hh : 0 < h) (hK : 0 ≤ K)
    (hA : |A| ≤ M ^ 2 * h)
    (hE : |x - A * D| ≤ K * (h + h * min h 1 * |D|)) :
    |x| ≤ (M ^ 2 + K) * (h * (1 + |D|)) ∧
    |(x - A * D) * D| ≤
      K * (h * (1 + |D|) + h * Real.sqrt h * D ^ 2) := by
  have hEt (t : ℝ) (ht : min h 1 ≤ t) :
      |x - A * D| ≤ K * (h + h * t * |D|) := by
    refine hE.trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine add_le_add le_rfl ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hh.le) (abs_nonneg D)
  constructor
  · have he1 : |x - A * D| ≤ K * (h + h * |D|) := by
      simpa only [mul_one] using hEt 1 (min_le_right h 1)
    have hAD : |A * D| ≤ M ^ 2 * h * |D| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hA (abs_nonneg D)
    calc
      |x| = |A * D + (x - A * D)| := by
        rw [show A * D + (x - A * D) = x by ring]
      _ ≤ |A * D| + |x - A * D| := abs_add_le _ _
      _ ≤ M ^ 2 * h * |D| + K * (h + h * |D|) :=
        add_le_add hAD he1
      _ ≤ M ^ 2 * h * |D| + K * (h + h * |D|) + M ^ 2 * h :=
        le_add_of_nonneg_right (by positivity)
      _ = (M ^ 2 + K) * (h * (1 + |D|)) := by ring
  · have hmin : min h 1 ≤ Real.sqrt h := by
      have hs : min h 1 * min h 1 ≤ h * 1 :=
        mul_le_mul (min_le_left h 1) (min_le_right h 1)
          (le_min hh.le zero_le_one) hh.le
      by_contra hn
      have hlt : Real.sqrt h < min h 1 := lt_of_not_ge hn
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg h) hlt
      nlinarith only [hs, hsq, Real.sq_sqrt hh.le]
    rw [abs_mul]
    calc
      |x - A * D| * |D| ≤
          K * (h + h * Real.sqrt h * |D|) * |D| :=
        mul_le_mul_of_nonneg_right
          (hEt (Real.sqrt h) hmin) (abs_nonneg D)
      _ = K * (h * |D| + h * Real.sqrt h * D ^ 2) := by
        rw [← sq_abs D]
        ring
      _ ≤ K * (h * (1 + |D|) + h * Real.sqrt h * D ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left zero_le_one) hh.le

-- The four summands respectively bound the vertical remainder,
-- the quadratic reciprocal-square remainder, the linear c term,
-- and the error in replacing x by b*u*D.
def secantRatioConstant (m M : ℝ) : ℝ :=
  4 * (M / m ^ 2) +
  16 * M ^ 2 * (1 + M) +
  2 * M * (1 + 2 * M ^ 2 + M / m) +
  2 * (1 + M ^ 2 + M / m)

theorem secantRatioConstant_pos {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) :
    0 < secantRatioConstant m M := by
  unfold secantRatioConstant
  positivity

-- Exact algebra after normalizing by u².
-- Here x = du/u, A = b*u, and R = r₂/u².
theorem normalizedIdentity {x A R c D : ℝ}
    (hx : |x| ≤ 1 / 2) :
    (D + c + R) * (1 / (1 + x) ^ 2) - D - c + 2 * A * D ^ 2 =
      R * (1 / (1 + x) ^ 2) +
      (D + c) * x ^ 2 * ((3 + 2 * x) / (1 + x) ^ 2) -
      2 * c * x - 2 * ((x - A * D) * D) := by
  have hid := (inverseSquareExpansion hx).1
  rw [hid]
  ring

set_option maxHeartbeats 600000 in
theorem normalizedSecantBound {x A R c h D m M : ℝ}
    (hm : 0 < m) (hh : 0 < h)
    (hc : |c| ≤ M)
    (hA : |A| ≤ M ^ 2 * h)
    (hx : |x| ≤ 1 / 2)
    (hxs : |x| ≤ M * Real.sqrt h)
    (hE : |x - A * D| ≤
      (1 + M ^ 2 + M / m) * (h + h * min h 1 * |D|))
    (hR : |R| ≤ (M / m ^ 2) * (h * (1 + |D|))) :
    |(D + c + R) * (1 / (1 + x) ^ 2) - D - c + 2 * A * D ^ 2| ≤
      secantRatioConstant m M *
        (h * (1 + |D|) + h * Real.sqrt h * D ^ 2) := by
  let K : ℝ := 1 + M ^ 2 + M / m
  let W : ℝ := h * (1 + |D|) + h * Real.sqrt h * D ^ 2
  let q : ℝ := 1 / (1 + x) ^ 2
  let z : ℝ := (3 + 2 * x) / (1 + x) ^ 2
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hq : |q| ≤ 4 := (inverseSquareExpansion hx).2.1
  have hz : |z| ≤ 16 := (inverseSquareExpansion hx).2.2
  have hbase : h * (1 + |D|) ≤ W := by
    dsimp only [W]
    exact le_add_of_nonneg_right (by positivity)
  have hbase' : h + h * |D| ≤ W := by
    simpa only [mul_add, mul_one] using hbase
  have hw₀ : h ≤ W :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ h * |D|)).trans hbase'
  have hw₁ : h * |D| ≤ W :=
    (le_add_of_nonneg_left hh.le).trans hbase'
  have hW : 0 ≤ W := hh.le.trans hw₀
  change |x - A * D| ≤ K * (h + h * min h 1 * |D|) at hE
  obtain ⟨hx₁, hxD⟩ := weightedHorizontal hh hK hA hE
  have hxW : |x| ≤ (M ^ 2 + K) * W :=
    hx₁.trans (mul_le_mul_of_nonneg_left hbase (by positivity))
  have hx₂ : |x| ^ 2 ≤ M ^ 2 * h := by
    calc
      |x| ^ 2 ≤ (M * Real.sqrt h) ^ 2 := by
        simpa only [sq] using
          (mul_le_mul hxs hxs (abs_nonneg x) (by positivity))
      _ = M ^ 2 * h := by
        rw [mul_pow, Real.sq_sqrt hh.le]
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  -- The vertical remainder.
  have hvert : |R * q| ≤ 4 * (M / m ^ 2) * W := by
    have hrW : |R| ≤ (M / m ^ 2) * W :=
      hR.trans (mul_le_mul_of_nonneg_left hbase (by positivity))
    rw [abs_mul]
    calc
      |R| * |q| ≤ (M / m ^ 2) * W * 4 :=
        mul_le_mul hrW hq (abs_nonneg q) (by positivity)
      _ = 4 * (M / m ^ 2) * W := by ring
  -- Squaring the square-root bound on x controls this entire term.
  have hquad : |(D + c) * x ^ 2 * z| ≤
      16 * M ^ 2 * (1 + M) * W := by
    have hsum : |D + c| ≤ |D| + M :=
      (abs_add_le D c).trans (add_le_add le_rfl hc)
    have hprod : |D + c| * |x| ^ 2 ≤ (|D| + M) * (M ^ 2 * h) :=
      mul_le_mul hsum hx₂ (sq_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_pow]
    calc
      |D + c| * |x| ^ 2 * |z| ≤ (|D| + M) * (M ^ 2 * h) * 16 :=
        mul_le_mul hprod hz (abs_nonneg z) (by positivity)
      _ = 16 * M ^ 2 * (h * |D| + M * h) := by ring
      _ ≤ 16 * M ^ 2 * (W + M * W) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hw₁ (mul_le_mul_of_nonneg_left hw₀ hM))
          (by positivity)
      _ = 16 * M ^ 2 * (1 + M) * W := by ring
  -- The linear contribution involving c.
  have hlin : |2 * c * x| ≤ 2 * M * (M ^ 2 + K) * W := by
    rw [abs_mul, abs_mul, htwo]
    calc
      2 * |c| * |x| ≤ 2 * M * ((M ^ 2 + K) * W) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hc (by norm_num))
          hxW (abs_nonneg x) (by positivity)
      _ = 2 * M * (M ^ 2 + K) * W := by ring
  -- The remaining linear contribution after extracting -2*A*D².
  have herr : |2 * ((x - A * D) * D)| ≤ 2 * K * W := by
    rw [abs_mul, htwo, mul_assoc 2 K W]
    exact mul_le_mul_of_nonneg_left hxD (by norm_num)
  rw [normalizedIdentity hx]
  change |R * q + (D + c) * x ^ 2 * z -
    2 * c * x - 2 * ((x - A * D) * D)| ≤ secantRatioConstant m M * W
  calc
    |R * q + (D + c) * x ^ 2 * z -
        2 * c * x - 2 * ((x - A * D) * D)| ≤
        |R * q| + |(D + c) * x ^ 2 * z| +
          |2 * c * x| + |2 * ((x - A * D) * D)| := by
      refine (absSubBound _ _).trans (add_le_add ?_ le_rfl)
      refine (absSubBound _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    _ ≤ 4 * (M / m ^ 2) * W +
        16 * M ^ 2 * (1 + M) * W +
        2 * M * (M ^ 2 + K) * W +
        2 * K * W :=
      add_le_add (add_le_add (add_le_add hvert hquad) hlin) herr
    _ = secantRatioConstant m M * W := by
      dsimp only [secantRatioConstant, K]
      ring

-- Section 2, equation (secants), with an explicit uniform constant.
-- Neither an additional upper bound on h nor an independent bound on
-- |du/u| by a multiple of h*(1+|D|) is required.
theorem secantRatio {u v du dv b c d h D r₁ r₂ m M : ℝ}
    (hm : 0 < m) (hh : 0 < h)
    (hD : D = v / u ^ 2)
    (hdu : du = u ^ 2 * (b * D + d) + r₁)
    (hdv : dv = c * u ^ 2 + r₂)
    (huL : m * h ≤ |u|) (huU : |u| ≤ M * h)
    (hx : |du / u| ≤ 1 / 2)
    (hxs : |du / u| ≤ M * Real.sqrt h)
    (hr₁ : |r₁| ≤ M * h ^ 3 * (1 + |D|))
    (hr₂ : |r₂| ≤ M * h ^ 3 * (1 + |D|))
    (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |(v + dv) / (u + du) ^ 2 - D - c + 2 * b * u * D ^ 2| ≤
      secantRatioConstant m M *
        (h * (1 + |D|) + h ^ ((3 : ℝ) / 2) * D ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hu0 : 0 < |u| := (mul_pos hm hh).trans_le huL
  have hu : u ≠ 0 := abs_pos.mp hu0
  have hA : |b * u| ≤ M ^ 2 * h := coefficientBound hb huU
  have hE := horizontalError hm hh hdu huL huU hx hr₁ hb hd
  have hR := verticalError hm hh hM huL hr₂
  have hscale : u + du = u * (1 + du / u) := by
    field_simp [hu] <;> ring
  have htop : (v + dv) / u ^ 2 = D + c + r₂ / u ^ 2 := by
    rw [hdv, hD]
    field_simp [hu] <;> ring
  have hratio : (v + dv) / (u + du) ^ 2 =
      (D + c + r₂ / u ^ 2) * (1 / (1 + du / u) ^ 2) := by
    rw [hscale, mul_pow, ← htop, div_mul_div_comm, mul_one]
  have hpow : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hh, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hratio, hpow, mul_assoc 2 b u]
  exact normalizedSecantBound hm hh hc hA hx hxs hE hR

end TwistBand.SecantRatio