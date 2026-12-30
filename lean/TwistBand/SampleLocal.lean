-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss
theorem local_bound {r d : ℝ} {p : ℕ} (hp : p=1 ∨ p=2) (hd : 0 < d)
    {f : Fn} (ha : AnalyticOnNhd ℂ f (strip (r+d))) {y z : ℂ} (hy : y ∈ strip r)
    (hz : ‖z-y‖ ≤ d/2) :
    ‖f z‖^p ≤ 10*(‖f y‖^p + ‖envelopeC f d y‖^p) := by
  have h := circle_pointwise (f := f) (r := r) hd ha y hy
  have hz' : z ∈ Metric.closedBall y (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz
  have hy' : y ∈ Metric.closedBall y (d/2) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have hdiff : ‖f z - f y‖ ≤ 2 * ‖envelopeC f d y‖ := by
    calc
      ‖f z - f y‖ ≤ (4/d * envelope f d y) * ‖z-y‖ :=
        h.2.2 z hz' y hy'
      _ ≤ (4/d * envelope f d y) * (d/2) :=
        mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity) h.1)
      _ = 2 * envelope f d y := by
        field_simp <;> ring
      _ ≤ 2 * ‖envelopeC f d y‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm (envelopeC f d y))
          (by norm_num)
  have hnorm : ‖f z‖ ≤ 2 * ‖envelopeC f d y‖ + ‖f y‖ := by
    calc
      ‖f z‖ = ‖f z - f y + f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - f y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ 2 * ‖envelopeC f d y‖ + ‖f y‖ := add_le_add hdiff le_rfl
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm p).trans ?_
  rcases hp with rfl | rfl
  · simp only [pow_one]
    linarith only [norm_nonneg (f y), norm_nonneg (envelopeC f d y)]
  · nlinarith only [sq_nonneg (‖f y‖ - 2 * ‖envelopeC f d y‖),
      sq_nonneg ‖f y‖, sq_nonneg ‖envelopeC f d y‖]

end Sample

end TwistBand
