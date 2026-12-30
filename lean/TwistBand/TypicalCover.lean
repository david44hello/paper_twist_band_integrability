-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Typical

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Typical
variable {Q n : ℕ} {c : ℝ}
theorem bad_size (hn : 0 < n) (hQ : 0 < Q) (hc : 0 < c) (hc1 : c ≤ 1) :
    volume (bad n Q c) ≤ ENNReal.ofReal (4*bound n Q c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from hn)
  have hQ1 : (1 : ℝ) ≤ Q := by
    exact_mod_cast (show 1 ≤ Q from hQ)
  have hp : 1 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hp0 : 0 ≤ period := by linarith
  have hb : 0 < bound n Q c := by
    unfold bound
    positivity
  have hb1 : bound n Q c ≤ 1 := by
    have hd : 0 ≤ (n : ℝ) / Q := by positivity
    have hs : (1 : ℝ) ≤ (1 + (n : ℝ) / Q)^2 := by
      nlinarith [sq_nonneg ((n : ℝ) / Q)]
    have hden : 0 < (Q : ℝ) * (1 + (n : ℝ) / Q)^2 := by
      positivity
    unfold bound
    rw [div_le_iff₀ hden, one_mul]
    apply hc1.trans
    simpa only [one_mul] using
      mul_le_mul hQ1 hs zero_le_one hQ'.le
  let S : Finset ℤ := Finset.Icc 0 (n : ℤ)
  let J : ℤ → Set ℝ := fun z =>
    Ioo (((z : ℝ) * period - bound n Q c) / n)
        (((z : ℝ) * period + bound n Q c) / n)
  have hcard : S.card = n + 1 := by
    dsimp only [S]
    rw [Int.card_Icc] <;> omega
  have hcover : bad n Q c ⊆ ⋃ z ∈ S, J z := by
    rintro α ⟨⟨ha0, hap⟩, z, hz⟩
    change |(n : ℝ) * α - (z : ℝ) * period| < bound n Q c at hz
    obtain ⟨hl, hu⟩ := abs_lt.mp hz
    have hz0 : 0 ≤ z := by
      by_contra h
      have hneg : (z : ℝ) ≤ -1 := by
        exact_mod_cast (show z ≤ -1 by omega)
      have hzp := mul_le_mul_of_nonneg_right hneg hp0
      have hna := mul_nonneg hn'.le ha0
      linarith only [hu, hb1, hp, hzp, hna]
    have hzn : z ≤ (n : ℤ) := by
      by_contra h
      have hbig : (n : ℝ) + 1 ≤ (z : ℝ) := by
        exact_mod_cast (show (n : ℤ) + 1 ≤ z by omega)
      have hzp := mul_le_mul_of_nonneg_right hbig hp0
      have hna := mul_lt_mul_of_pos_left hap hn'
      linarith only [hl, hb1, hp, hzp, hna]
    have hmem : z ∈ S := Finset.mem_Icc.mpr ⟨hz0, hzn⟩
    refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    dsimp only [J]
    rw [Set.mem_Ioo, div_lt_iff₀ hn', lt_div_iff₀ hn']
    constructor <;> linarith only [hl, hu]
  have hlen (z : ℤ) :
      volume (J z) = ENNReal.ofReal (2 * bound n Q c / n) := by
    dsimp only [J]
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc
    volume (bad n Q c) ≤ volume (⋃ z ∈ S, J z) :=
      measure_mono hcover
    _ ≤ ∑ z ∈ S, volume (J z) := by
      apply measure_biUnion_finset_le
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (2 * bound n Q c / n)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))]
      simp only [hlen, Finset.sum_const, hcard, nsmul_eq_mul,
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (4 * bound n Q c) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, div_le_iff₀ hn']
      nlinarith [mul_le_mul_of_nonneg_right hn1 hb.le]

end Typical

end TwistBand
