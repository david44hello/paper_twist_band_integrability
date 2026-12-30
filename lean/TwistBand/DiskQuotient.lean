-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GridSum
public import TwistBand.GridDist
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem quotient_bound {α d η b : ℝ} {K Q : ℕ} {n i : ℤ} {B H : ℂ → ℂ}
    (hq : 0 < Q) (hk : K ≤ Q) (hd : d ≤ width Q)
    (hη : 0 < η) (hb : 0 ≤ b) (hr : retained K Q n)
    (hm : Q ≤ 4*n.natAbs) (hc : |center n i-α| ≤ d)
    (hval : H (center n i) = deriv B (center n i) / (Complex.I*n))
    (heq : ∀ t : ℂ, t ≠ (center n i:ℂ) → H t = (B t-B (center n i)) / delta n t)
    (hder : ‖deriv B (center n i)‖ ≤ b/(η/(Q:ℝ)^2))
    (hs : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d →
      ‖B t - B (center n i)‖ ≤ b/(η/(Q:ℝ)^2)*‖t-(center n i:ℂ)‖) :
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ‖H t‖ ≤ 64*Q/η*b := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq
  have hscale : (Q : ℝ) ≤ 4 * |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hm
  have hn : 0 < |(n : ℝ)| := by
    linarith only [hQ, hscale]
  let L := b / (η / (Q : ℝ)^2)
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  intro t ht
  have hmain : |(n : ℝ)| * ‖H t‖ ≤ 16 * L := by
    by_cases he : t = (center n i : ℂ)
    · have hnorm : ‖(n : ℂ)‖ = |(n : ℝ)| := by
        have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
        simpa only [hcast, Real.norm_eq_abs] using (Complex.norm_real (n : ℝ))
      rw [he, hval, norm_div, norm_mul, Complex.norm_I, one_mul, hnorm,
        mul_comm |(n : ℝ)|, div_mul_cancel₀ _ hn.ne']
      calc
        _ ≤ L := hder
        _ ≤ 16 * L := by linarith only [hL]
    · have hnear := near_delta hq hk hd hr hc ht
      have hdist : 0 < ‖t - (center n i : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hδ : 0 < ‖delta n t‖ := by
        linarith only [hnear, mul_pos hn hdist]
      rw [heq t he, norm_div, ← mul_div_assoc, div_le_iff₀ hδ]
      calc
        _ ≤ |(n : ℝ)| * (L * ‖t - (center n i : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (hs t ht) hn.le
        _ = L * (|(n : ℝ)| * ‖t - (center n i : ℂ)‖) := by ring
        _ ≤ L * (16 * ‖delta n t‖) :=
          mul_le_mul_of_nonneg_left hnear hL
        _ = 16 * L * ‖delta n t‖ := by ring
  apply le_of_mul_le_mul_left _ hQ
  calc
    _ ≤ 4 * |(n : ℝ)| * ‖H t‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = 4 * (|(n : ℝ)| * ‖H t‖) := mul_assoc _ _ _
    _ ≤ 4 * (16 * L) :=
      mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = (Q : ℝ) * (64 * Q / η * b) := by
      dsimp [L]
      field_simp <;> ring

end Disk

end TwistBand
