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
theorem pole_large {Q : ℕ} {n i : ℤ} {α d : ℝ}
    (h : Scale α Q) (hd : d ≤ width Q) (hn : n ≠ 0) (hc : |center n i - α| ≤ d) :
    Q ≤ 4*n.natAbs := by
  by_contra hsmall
  have hs : 4*n.natAbs ≤ Q := (lt_of_not_ge hsmall).le
  have hsep := separated h (hc.trans hd) hn hs i
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have heq : (n : ℝ) * center n i = (i : ℝ) * period := by
    rw [center, mul_comm (n : ℝ), div_mul_cancel₀ _ hn']
  rw [heq, sub_self, abs_zero] at hsep
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast h.pos
  exact (not_le_of_gt (div_pos zero_lt_one hQ)) hsep

end Disk

end TwistBand
