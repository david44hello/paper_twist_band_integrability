-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Words

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
namespace CF

theorem eval_separation (v : Columns) (hdet : unitDet v) (hq : 0 < v.q)
    (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |eval v s - eval v t| ≤ ((v.q : ℝ)^2)⁻¹ := by
  unfold unitDet at hdet
  have hdet' : |(v.p : ℝ) * v.prevQ - (v.prevP : ℝ) * v.q| = 1 := by
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_one] using congrArg (fun z : ℤ => (z : ℝ)) hdet
  have hq' : 0 < (v.q : ℝ) := by exact_mod_cast hq
  have hqs : (v.q : ℝ) ≤ (v.q : ℝ) + s * v.prevQ :=
    le_add_of_nonneg_right (mul_nonneg hs.1 (Nat.cast_nonneg _))
  have hqt : (v.q : ℝ) ≤ (v.q : ℝ) + t * v.prevQ :=
    le_add_of_nonneg_right (mul_nonneg ht.1 (Nat.cast_nonneg _))
  have hqs' : 0 < (v.q : ℝ) + s * v.prevQ := hq'.trans_le hqs
  have hqt' : 0 < (v.q : ℝ) + t * v.prevQ := hq'.trans_le hqt
  have hden : (v.q : ℝ)^2 ≤
      ((v.q : ℝ) + s * v.prevQ) * ((v.q : ℝ) + t * v.prevQ) := by
    rw [sq]
    exact mul_le_mul hqs hqt hq'.le hqs'.le
  have hst : |t - s| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · linarith [ht.1, hs.2]
    · linarith [hs.1, ht.2]
  have hdiff : eval v s - eval v t =
      ((t - s) * ((v.p : ℝ) * v.prevQ - (v.prevP : ℝ) * v.q)) /
        (((v.q : ℝ) + s * v.prevQ) * ((v.q : ℝ) + t * v.prevQ)) := by
    unfold eval
    apply (eq_div_iff (mul_pos hqs' hqt').ne').2
    rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hqs'.ne',
      mul_comm ((v.q : ℝ) + s * v.prevQ) ((v.q : ℝ) + t * v.prevQ),
      ← mul_assoc, div_mul_cancel₀ _ hqt'.ne']
    ring
  rw [hdiff, abs_div, abs_mul, hdet', mul_one,
    abs_of_pos (mul_pos hqs' hqt'), ← one_div,
    div_le_div_iff₀ (mul_pos hqs' hqt') (pow_pos hq' 2), one_mul]
  exact (mul_le_of_le_one_left (sq_nonneg _) hst).trans hden

theorem cylinder_bound (j : ℕ) (d : Fin j → ℕ) (hdet : unitDet (prefixCols j d))
    (hq : 0 < wordDen j d) :
    Bornology.IsBounded (cyl j d) ∧ Metric.diam (cyl j d) ≤ ((wordDen j d : ℝ)^2)⁻¹ ∧
    ∀ x ∈ cyl j d, |x - (prefixCols j d).p / (wordDen j d : ℝ)| ≤ 1 / (wordDen j d : ℝ)^2 := by
  have hdist : ∀ x ∈ cyl j d, ∀ y ∈ cyl j d,
      dist x y ≤ ((wordDen j d : ℝ)^2)⁻¹ := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.dist_eq]
    exact eval_separation (prefixCols j d) hdet hq s t hs ht
  refine ⟨Metric.isBounded_iff.mpr ⟨_, hdist⟩,
    Metric.diam_le_of_forall_dist_le (by positivity) hdist, ?_⟩
  intro x hx
  have hz : eval (prefixCols j d) 0 ∈ cyl j d :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  simpa only [Real.dist_eq, eval, zero_mul, add_zero, wordDen, one_div] using
    hdist x hx _ hz

end CF

end TwistBand
