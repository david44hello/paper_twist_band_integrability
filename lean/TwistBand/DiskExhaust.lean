-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem delta_zero_iff {n : ℤ} (hn : n ≠ 0) (t : ℂ) :
    delta n t = 0 ↔ ∃ i : ℤ, t = (center n i : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [delta, wave, sub_eq_zero, Complex.exp_eq_one_iff]
  apply exists_congr
  intro i
  unfold center period
  push_cast
  rw [eq_div_iff hn']
  constructor
  · intro h
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h
  · intro h
    linear_combination Complex.I * h

end Disk

end TwistBand
