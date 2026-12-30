-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskBlocks
public import TwistBand.DiskChord
public import TwistBand.DiskCount
public import TwistBand.DiskExhaust
public import TwistBand.DiskNearest
public import TwistBand.DiskPack
public import TwistBand.DiskPole
public import TwistBand.DiskRational
public import TwistBand.DiskRemove
public import TwistBand.DiskSeparation

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem all_free {Q : ℕ} {α d η : ℝ} {n : ℤ} {t : ℂ}
    (h : Scale α Q) (hd : d ≤ width Q) (hn : n ≠ 0)
    (hη : 0 < η) (he : η ≤ 1)
    (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2) (hp : ¬pole α d n) :
    η / (4*Q:ℝ) ≤ |phase t.re n| := by
  rcases le_total (4 * n.natAbs) Q with hs | hl
  · have hq : 0 < (Q : ℝ) := by exact_mod_cast h.pos
    have hx : |t.re - α| ≤ width Q := by
      calc
        |t.re - α| = |(t - (α : ℂ)).re| := by
          rw [Complex.sub_re, Complex.ofReal_re]
        _ ≤ ‖t - (α : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ d - η / (Q : ℝ)^2 := ht
        _ ≤ d := sub_le_self _ (by positivity)
        _ ≤ width Q := hd
    calc
      η / (4*Q:ℝ) ≤ 1 / (Q:ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hq]
        linarith only [mul_le_mul_of_nonneg_right he hq.le, hq]
      _ ≤ |phase t.re n| :=
        separated h hx hn hs (round ((n : ℝ) * t.re / period))
  · exact pole_free h.pos hl hη ht hp

end Disk

end TwistBand
