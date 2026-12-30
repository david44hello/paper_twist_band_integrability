-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.SecantRatio

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private lemma riccati_components {p : Plane} {R : ℝ} (hp : ‖p‖ ≤ R) :
    |p.1| ≤ R ∧ |p.2| ≤ R := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hp

private lemma riccati_remainder {x z t C M : ℝ}
    (hC : 0 < C) (hM : 0 < M) (ht : 0 < t) (hx : x ≠ 0)
    (hu : |x| ≤ M * t) (hv : |z| ≤ M * t) :
    C * (|x| ^ 3 + |x * z| + z ^ 2) ≤
      (2 * C * M ^ 3) * t ^ 3 * (1 + |z / x ^ 2|) := by
  have hz : |z| = |z / x ^ 2| * |x| ^ 2 := by
    rw [← abs_pow, ← abs_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
  have hz' : |z| ≤ |z / x ^ 2| * (M * t) ^ 2 := by
    exact hz.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hu 2) (abs_nonneg _))
  have hprod (a : ℝ) (ha : |a| ≤ M * t) :
      |a * z| ≤ M * t * (|z / x ^ 2| * (M * t) ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul ha hz' (abs_nonneg z) (by positivity)
  have hzz := hprod z hv
  rw [← pow_two z, abs_of_nonneg (sq_nonneg z)] at hzz
  have hcube := pow_le_pow_left₀ (abs_nonneg x) hu 3
  calc
    _ ≤ C * ((M * t) ^ 3 + M * t * (|z / x ^ 2| * (M * t) ^ 2) +
          M * t * (|z / x ^ 2| * (M * t) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hcube (hprod x hu)) hzz) hC.le
    _ = C * (M * t) ^ 3 * (1 + 2 * |z / x ^ 2|) := by ring
    _ ≤ C * (M * t) ^ 3 * (2 * (1 + |z / x ^ 2|)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * C * M ^ 3) * t ^ 3 * (1 + |z / x ^ 2|) := by ring

private lemma riccati_rpow {t : ℝ} (ht : 0 < t) :
    t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma riccati_step {x z X Z b t m L : ℝ} {p : Plane}
    (hm : 0 < m) (ht : 0 < t)
    (huL : m * t ≤ |x|) (huU : |x| ≤ L * t)
    (hx : |(X - x) / x| ≤ 1 / 2)
    (hxs : |(X - x) / x| ≤ L * Real.sqrt t)
    (hb : |b| ≤ L) (hp : ‖p‖ ≤ L)
    (hr : ‖(X, Z) - (x + b * z, z) - x ^ 2 • p‖ ≤
      L * t ^ 3 * (1 + |z / x ^ 2|)) :
    |Z / X ^ 2 - z / x ^ 2 - p.2 + 2 * b * x * (z / x ^ 2) ^ 2| ≤
      SecantRatio.secantRatioConstant m L *
        (t * (1 + |z / x ^ 2|) + t * Real.sqrt t * (z / x ^ 2) ^ 2) := by
  have hx0 : x ≠ 0 := abs_pos.mp ((mul_pos hm ht).trans_le huL)
  have hzx : z / x ^ 2 * x ^ 2 = z :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hx0)
  have hdu : X - x = x ^ 2 * (b * (z / x ^ 2) + p.1) +
      (X - (x + b * z) - x ^ 2 * p.1) := by
    rw [mul_add, mul_left_comm (x ^ 2) b,
      mul_comm (x ^ 2) (z / x ^ 2), hzx]
    ring
  have hdv : Z - z = p.2 * x ^ 2 + (Z - z - x ^ 2 * p.2) := by
    ring
  obtain ⟨hd, hc⟩ := riccati_components hp
  obtain ⟨hr₁, hr₂⟩ := riccati_components hr
  change |X - (x + b * z) - x ^ 2 * p.1| ≤
    L * t ^ 3 * (1 + |z / x ^ 2|) at hr₁
  change |Z - z - x ^ 2 * p.2| ≤
    L * t ^ 3 * (1 + |z / x ^ 2|) at hr₂
  have hs := SecantRatio.secantRatio
    (u := x) (v := z) (du := X - x) (dv := Z - z)
    (b := b) (c := p.2) (d := p.1) (h := t) (D := z / x ^ 2)
    (m := m) (M := L)
    hm ht rfl hdu hdv huL huU hx hxs hr₁ hr₂ hb hc hd
  rw [show z + (Z - z) = Z by ring,
      show x + (X - x) = X by ring, riccati_rpow ht] at hs
  exact hs

theorem quadratic_to_riccati {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (hq : quadratic F γ V α) (hb : boundedSecants γ V (twistB F γ V α))
    (ha : advances F γ V α) (hx : gain (u V) α) :
    riccati γ V (twistB F γ V α) α := by
  obtain ⟨C, r, B, hC, hr, hTaylor⟩ := hq
  obtain ⟨m, M, hm, hM1, hbnd, huv⟩ := hb
  obtain ⟨K, s, hK, hs, hgain⟩ := hx
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let L := M + C + K + 2 * C * M ^ 3
  have hE : 0 ≤ 2 * C * M ^ 3 := by positivity
  have hML : M ≤ L := by
    dsimp [L]
    linarith only [hC, hK, hE]
  have hCL : C ≤ L := by
    dsimp [L]
    linarith only [hM, hK, hE]
  have hKL : K ≤ L := by
    dsimp [L]
    linarith only [hM, hC, hE]
  have hEL : 2 * C * M ^ 3 ≤ L := by
    dsimp [L]
    linarith only [hM, hC, hK]
  have hL : 0 ≤ L := hM.le.trans hML
  have h2M : 0 < 2 * M := by positivity
  refine ⟨SecantRatio.secantRatioConstant m L, min s (r / (2 * M)),
    fun y => (B y).2, SecantRatio.secantRatioConstant_pos hm hL,
    lt_min hs (div_pos hr h2M), ?_⟩
  intro h hh hsmall y
  obtain ⟨hhs, hhr⟩ := le_min_iff.mp hsmall
  have hr' := (le_div_iff₀ h2M).mp hhr
  obtain ⟨huL, huU, hv, _⟩ := huv h y
  have hsmall' : |u V h y| + |v γ V h y| ≤ r := by
    linarith only [huU, hv, hr']
  obtain ⟨hBp, hrem⟩ := hTaylor y
  have herr := hrem (u V h y) (v γ V h y) hsmall'
  unfold rem at herr
  rw [ha h y] at herr
  have hu0 : u V h y ≠ 0 :=
    abs_pos.mp ((mul_pos hm hh).trans_le huL)
  have hscaled := herr.trans (riccati_remainder hC hM hh hu0 huU hv)
  obtain ⟨hhalf, hroot⟩ := hgain h hh hhs y
  have hby : |twistB F γ V α y| ≤ L := by
    rw [abs_of_pos (hm.trans_le (hbnd y).1)]
    exact (hbnd y).2.1.trans hML
  unfold ratio
  refine riccati_step
    (x := u V h y) (z := v γ V h y)
    (X := u V h (y + α)) (Z := v γ V h (y + α))
    (b := twistB F γ V α y) (p := B y)
    (t := |h|) (m := m) (L := L)
    hm hh huL (huU.trans (mul_le_mul_of_nonneg_right hML hh.le))
    hhalf (hroot.trans (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _)))
    hby (hBp.trans hCL) ?_
  exact hscaled.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hEL (by positivity)) (by positivity))

end TwistBand
