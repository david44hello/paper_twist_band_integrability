-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartChanges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem input (h : Data p Ω r a s e M k) (y : ℂ) (hy : y ∈ strip r) : p.InputAt y := by
  change |y.im| ≤ r at hy
  have hy6 : y ∈ strip (r+6*a) := by
    change |y.im| ≤ r+6*a
    linarith only [hy, h.ha]
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  have hm : y - p.t ∈ strip (r+6*a) := by
    change |(y - p.t).im| ≤ r+6*a
    rw [Complex.sub_im]
    obtain ⟨htl, htu⟩ := abs_le.mp h.shift
    apply abs_le.mpr
    constructor <;> linarith only [hyl, hyu, htl, htu, h.ha]
  have hw : |(p.w y).im| ≤ a/16 :=
    (Complex.abs_im_le_norm (p.w y)).trans ((h.w.2 y hy6).trans h.tiny)
  have hg : |(p.g y).im| ≤ r+4*a := by
    change |(y + p.w y).im| ≤ r+4*a
    rw [Complex.add_im]
    obtain ⟨hwl, hwu⟩ := abs_le.mp hw
    apply abs_le.mpr
    constructor <;> linarith only [hyl, hyu, hwl, hwu, h.ha]
  have hg8 : p.g y ∈ strip (r+8*a) := by
    change |(p.g y).im| ≤ r+8*a
    linarith only [hg, h.ha]
  exact ⟨(h.w.1 y hy6).differentiableAt,
    (h.w.1 (y - p.t) hm).differentiableAt,
    (h.v (p.g y) hg8).differentiableAt,
    h.pair (p.g y) hg⟩

end Slab

end TwistBand
