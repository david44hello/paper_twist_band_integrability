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
theorem rational_phase_ne {x : ℝ} {n : ℤ} (hn : delta n x ≠ 0) :
    phase x n ≠ 0 := by
  intro h
  let k : ℤ := round ((n : ℝ) * x / period)
  unfold phase at h
  have hx : (n : ℝ) * x = (k : ℝ) * period := sub_eq_zero.mp h
  apply hn
  unfold delta wave
  apply sub_eq_zero.mpr
  refine Eq.trans ?_ (Complex.exp_int_mul_two_pi_mul_I k)
  apply congrArg Complex.exp
  rw [mul_assoc, ← Complex.ofReal_mul, hx]
  unfold period
  push_cast
  ring

end Disk

end TwistBand
