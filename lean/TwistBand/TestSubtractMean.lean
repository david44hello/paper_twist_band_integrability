-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma center_coeff_const (c : ℂ) (n : ℤ) :
    coefficient (fun _ : ℝ => c) n = if n = 0 then c else 0 := by
  have ha : n ∉ ({0} : Finset ℤ) → (if n = 0 then c else 0) = 0 := by
    intro hn
    exact if_neg (by simpa only [Finset.mem_singleton] using hn)
  simpa [wave] using
    (coefficient_wave_sum ({0} : Finset ℤ)
      (fun k => if k = 0 then c else 0) 0 n ha)

private lemma center_coeff_sub {f : ℝ → ℂ} (hf : Continuous f)
    (c : ℂ) (n : ℤ) :
    coefficient (fun y => f y - c) n =
      coefficient f n - (if n = 0 then c else 0) := by
  have hw : Continuous (fun y : ℝ => wave (-(n : ℝ)) y) := by
    unfold wave
    fun_prop
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hi : IntervalIntegrable
      (fun y : ℝ => f y * wave (-(n : ℝ)) y) volume 0 period :=
    (hf.mul hw).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun y : ℝ => c * wave (-(n : ℝ)) y) volume 0 period :=
    (hc.mul hw).intervalIntegrable _ _
  rw [← center_coeff_const c n]
  unfold coefficient
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hi hj, sub_div]

private lemma center_coeff_row {r v : ℝ} {G : Fn} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ G (strip r)) (hp : Function.Periodic G (period:ℂ))
    (hv : |v| ≤ r) (n : ℤ) :
    coefficient (row (zeroMeanPart G) v) n =
      if n = 0 then 0 else coefficient (row G v) n := by
  change coefficient (fun y : ℝ => row G v y - coefficient (row G 0) 0) n = _
  rw [center_coeff_sub (continuous_row_parseval ha hv)]
  by_cases hn : n = 0
  · subst n
    have he : coefficient (row G v) 0 = coefficient (row G 0) 0 := by
      simpa using (coefficient_shift_complex hr (f := G) ⟨ha, hp⟩ v hv 0)
    simp [he]
  · simp [hn]

private lemma center_mean_zero {r : ℝ} {G : Fn} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ G (strip r)) (hp : Function.Periodic G (period:ℂ)) :
    MeanZero (zeroMeanPart G) := by
  have h0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have hm : coefficient (row (zeroMeanPart G) 0) 0 = 0 := by
    exact (center_coeff_row hr ha hp h0 0).trans (if_pos rfl)
  have hper : (period : ℂ) ≠ 0 := by
    exact_mod_cast (show period ≠ 0 by unfold period; positivity)
  unfold coefficient at hm
  simpa [MeanZero, row, wave] using (div_eq_iff hper).mp hm

private lemma center_power_le {r v : ℝ} {G : Fn} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ G (strip r)) (hp : Function.Periodic G (period:ℂ))
    (hv : |v| ≤ r) :
    rowPower 2 (zeroMeanPart G) v ≤ rowPower 2 G v := by
  have hza : AnalyticOnNhd ℂ (zeroMeanPart G) (strip r) := by
    intro z hz
    have hc : AnalyticAt ℂ (fun _ : ℂ => coefficient (row G 0) 0) z :=
      analyticAt_const
    exact (ha z hz).sub hc
  refine hasSum_le ?_ (complex_parseval hza hv) (complex_parseval ha hv)
  intro n
  rw [center_coeff_row hr ha hp hv n]
  by_cases hn : n = 0
  · rw [if_pos hn]
    simpa using (sq_nonneg ‖coefficient (row G v) n‖)
  · simp [hn]

theorem strip_center {r : ℝ} {G : Fn} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ G (strip r)) (hp : Function.Periodic G (period:ℂ))
    {x : ℝ} (hx : 0 ≤ x) (h : rowBound 2 G r x) :
    MeanZero (zeroMeanPart G) ∧ rowBound 2 (zeroMeanPart G) r (2*x) ∧
    ∀ n : ℤ, n ≠ 0 → coefficient (row (zeroMeanPart G) 0) n = coefficient (row G 0) n := by
  refine ⟨center_mean_zero hr ha hp, ?_, ?_⟩
  · intro v hv
    calc
      rowPower 2 (zeroMeanPart G) v ≤ rowPower 2 G v :=
        center_power_le hr ha hp hv
      _ ≤ x^2 := h v hv
      _ ≤ (2*x)^2 := by nlinarith [mul_nonneg hx hx]
  · intro n hn
    have h0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
    rw [center_coeff_row hr ha hp h0 n, if_neg hn]

end Testing

end TwistBand
