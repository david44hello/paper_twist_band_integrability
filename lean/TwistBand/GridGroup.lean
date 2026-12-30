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
theorem separated_in_cluster {α x : ℝ} {Q : ℕ} (h : Scale α Q)
    (hx : |x-α| ≤ width Q) {K : ℕ} (J : Finset ℤ)
    (hr : ∀ n ∈ J, retained K Q n)
    (hc : ∀ i ∈ J, ∀ j ∈ J, cluster Q i = cluster Q j) :
    ∀ n ∈ J, ∀ m ∈ J, n ≠ m → 1/(Q:ℝ) ≤ |phase x n-phase x m| := by
  intro n hn m hm hnm
  have hs := (blocks h.pos J hr).2 n hn m hm (hc n hn m hm)
  let i : ℤ := round ((n : ℝ) * x / period)
  let j : ℤ := round ((m : ℝ) * x / period)
  have heq : phase x n - phase x m =
      ((n - m : ℤ) : ℝ) * x - ((i - j : ℤ) : ℝ) * period := by
    simp only [phase, i, j, Int.cast_sub]
    ring
  rw [heq]
  exact separated h hx (sub_ne_zero.mpr hnm) hs (i - j)

end Disk

end TwistBand
