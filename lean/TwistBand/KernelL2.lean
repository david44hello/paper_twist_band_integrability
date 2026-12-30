-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private lemma square_le_of_abs_le {x b : ℝ} (h : |x| ≤ b) :
    x ^ 2 ≤ b ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

private lemma row_sq_eq_restrict (u : ℝ → ℝ) :
    Row.sq u = ∫ y, (u y) ^ 2 ∂(volume.restrict (Icc 0 period)) := by
  have hperiod : (0 : ℝ) ≤ period := by
    unfold period
    positivity
  rw [Row.sq, intervalIntegral.integral_of_le hperiod,
    ← integral_Icc_eq_integral_Ioc]

theorem integrated_commutator {f : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {α C : ℝ} (hc : 0 < C)
    (hV : ∀ s : ℝ, 0 < s → ContDiff ℝ 1 (V s)) (hf : ContDiff ℝ 1 f)
    (M : ℝ → ℝ) (hm : MemLp M 2 (volume.restrict (Icc 0 period)))
    (he : ∀ᵐ y ∂(volume.restrict (Icc 0 period)),
      Tendsto (fun s => WeightedEuler.δ f (V s) α y / s^2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → |WeightedEuler.δ f (V s) α y| ≤ M y * C * s^2 ∧
       |deriv (WeightedEuler.δ f (V s) α) y| ≤ M y * C * s) :
    realSuccessor f V α := by
  let μ : Measure ℝ := volume.restrict (Icc 0 period)
  let E : ℝ → ℝ → ℝ := fun s => WeightedEuler.δ f (V s) α
  have hE : ∀ s : ℝ, 0 < s → ContDiff ℝ 1 (E s) := by
    intro s hs
    have hshift : ContDiff ℝ 1 (fun y : ℝ => y + α) :=
      contDiff_id.add contDiff_const
    exact ((hV s hs).comp hshift).sub (hf.comp (hV s hs))
  have hm2 : MeasureTheory.Integrable (fun y => M y ^ 2) μ := by
    exact hm.integrable_sq
  have hmajor : MeasureTheory.Integrable (fun y => (M y * C) ^ 2) μ := by
    simpa only [mul_pow] using hm2.mul_const (C ^ 2)
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  constructor
  · have hlim :
        Tendsto (fun s : ℝ => ∫ y, (E s y / s ^ 2) ^ 2 ∂μ)
          (𝓝[>] 0) (𝓝 (∫ _y : ℝ, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (M y * C) ^ 2) ?_ ?_ hmajor ?_
      · filter_upwards [hspos] with s hs
        exact (((hE s hs).continuous.div_const (s ^ 2)).pow 2).aestronglyMeasurable
      · filter_upwards [hspos] with s hs
        filter_upwards [he] with y hy
        have hdiv : |E s y / s ^ 2| ≤ M y * C := by
          rw [abs_div, abs_of_pos (pow_pos hs 2)]
          exact (div_le_iff₀ (pow_pos hs 2)).2 (hy.2 s hs).1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact square_le_of_abs_le hdiv
      · filter_upwards [he] with y hy
        simpa only [E, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hy.1.pow 2
    simp only [integral_zero, div_pow, ← pow_mul,
      show (2 : ℕ) * 2 = 4 by rfl] at hlim
    simpa only [E, μ, row_sq_eq_restrict, div_eq_mul_inv,
      integral_mul_const] using hlim
  · let B : ℝ := ∫ y, (M y * C) ^ 2 ∂μ
    refine ⟨max B C, hc.trans_le (le_max_right B C), ?_⟩
    filter_upwards [hspos] with s hs
    have hd : Continuous (deriv (E s)) :=
      (hE s hs).continuous_deriv le_rfl
    have hint : MeasureTheory.Integrable
        (fun y => (deriv (E s) y) ^ 2) μ :=
      (hd.pow 2).integrableOn_Icc
    rw [row_sq_eq_restrict]
    change (∫ y, (deriv (E s) y) ^ 2 ∂μ) ≤ max B C * s ^ 2
    calc
      (∫ y, (deriv (E s) y) ^ 2 ∂μ)
          ≤ ∫ y, (M y * C) ^ 2 * s ^ 2 ∂μ := by
            apply integral_mono_ae hint (hmajor.mul_const (s ^ 2))
            filter_upwards [he] with y hy
            have h := square_le_of_abs_le (hy.2 s hs).2
            rw [mul_pow] at h
            exact h
      _ = B * s ^ 2 := by
        rw [integral_mul_const]
      _ ≤ max B C * s ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left B C) (sq_nonneg s)

end TwistBand
