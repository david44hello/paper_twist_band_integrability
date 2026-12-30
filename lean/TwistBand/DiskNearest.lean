-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem pole_free {Q : ℕ} {α d η : ℝ} {n : ℤ} {t : ℂ}
    (hq : 0 < Q) (hn : Q ≤ 4*n.natAbs) (hη : 0 < η)
    (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2) (hp : ¬pole α d n) :
    η / (4*Q:ℝ) ≤ |phase t.re n| := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hq
  have hnR : (Q : ℝ) ≤ 4 * |(n : ℝ)| := by
    rcases le_total 0 n with h | h
    · have hn' : (Q : ℤ) ≤ 4 * n := by omega
      have h' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg h']
      exact_mod_cast hn'
    · have hn' : (Q : ℤ) ≤ 4 * (-n) := by omega
      have h' : (n : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonpos h']
      exact_mod_cast hn'
  have hn0 : (n : ℝ) ≠ 0 := by
    apply abs_pos.mp
    linarith only [hQ, hnR]
  have htR : |t.re - α| ≤ d - η / (Q : ℝ)^2 := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (t - (α : ℂ))).trans ht
  let i : ℤ := round ((n : ℝ) * t.re / period)
  have hdist : η / (Q : ℝ)^2 ≤ |t.re - center n i| := by
    by_contra! h
    apply hp
    refine ⟨i, ?_⟩
    calc
      |center n i - α| ≤ |center n i - t.re| + |t.re - α| :=
        abs_sub_le _ _ _
      _ ≤ d := by
        rw [abs_sub_comm (center n i) t.re]
        linarith only [h, htR]
  have hphase : phase t.re n = (n : ℝ) * (t.re - center n i) := by
    change (n : ℝ) * t.re - (i : ℝ) * period =
      (n : ℝ) * (t.re - center n i)
    rw [mul_sub, mul_comm (n : ℝ) (center n i), center,
      div_mul_cancel₀ _ hn0]
  rw [hphase, abs_mul]
  calc
    η / (4*Q : ℝ) = ((Q : ℝ) / 4) * (η / (Q : ℝ)^2) := by
      field_simp <;> ring
    _ ≤ |(n : ℝ)| * |t.re - center n i| :=
      mul_le_mul (by linarith only [hnR]) hdist (by positivity) (abs_nonneg _)

end Disk

end TwistBand
