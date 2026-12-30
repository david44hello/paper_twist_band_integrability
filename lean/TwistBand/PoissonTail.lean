-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PoissonRemainder
public import TwistBand.PoissonTriangle
public import TwistBand.PoissonMass

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division

/-- A periodized cutoff with exponential accuracy in both row norms.
Two frequency-translated Poisson kernels give the two tails. Subtracting
the central kernel removes their overlap without a frequency-count loss. -/
theorem tail {r d B : ℝ} {F : Fn} {p : ℕ} (hp : p = 1 ∨ p = 2)
    (hd : 0 < d) (hB : 0 ≤ B) (ha : AnalyticOnNhd ℂ F (strip (r+d)))
    (hper : Function.Periodic F (period:ℂ)) (hb : rowBound p F (r+d) B) (N : ℕ) :
    rowBound p (F-project d N F) r (3 * Real.exp (-d*N) * B) := by
  intro v hv
  change power p (fun x => row F v x - row (project d N F) v x) ≤ _
  rw [remainder_eq hd hv ha hper N]
  obtain ⟨hl,hu,hm⟩ := rows_three hd hv
  have h2 : 0 < 2*d := by positivity
  have hK := mass_one (kernel_positive hd) (kernel_normalized hd)
  have hK2 := (mass_one (kernel_positive h2) (kernel_normalized h2) 0).2
  have hc (y : ℝ) (hy : |y| ≤ r+d) {g : ℝ → ℂ} (hg : Continuous g)
      (hi : (∫ y in (0:ℝ)..period, ‖g y‖) = period) :
      Continuous (conv g (row F y)) ∧ power p (conv g (row F y)) ≤ B^p := by
    have hc := continuous_row_parseval ha hy
    have hp' := row_per hper y
    exact ⟨(conv_laws hc hp' hg).1,(contraction hc hp' hg hi hp).trans (hb y hy)⟩
  obtain ⟨hc1,hb1⟩ := hc _ hl (mod_continuous hd N) (hK N).1
  obtain ⟨hc2,hb2⟩ := hc _ hu (mod_continuous hd (-(N:ℤ))) (hK (-(N:ℤ))).1
  obtain ⟨hc3,hb3⟩ := hc _ hm (kernel_continuous h2) hK2
  unfold remainder
  apply three_terms hp hc1 hc2 hc3 hb1 hb2 hb3 hB
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]

end Poisson

end TwistBand
