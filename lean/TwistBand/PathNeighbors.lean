-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathReturn
public import TwistBand.PathOrbit
public import TwistBand.PathBound
public import TwistBand.PathIterate
public import TwistBand.PathOffsetDelta
public import TwistBand.PathPeriodicD

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem adjacencies {W : ℂ → Vec} (h : Paths p Ω r u W)
    (hf : ∀ y ∈ openStrip r, ∀ j ≤ p.q, p.nodes y (W y) j =
      p.V ((y+j*(p.t:ℂ))+correction p W (y+j*(p.t:ℂ))))
    (hy : y ∈ openStrip r) :
    let V := fun z => p.V (z+correction p W z)
    (V y,V (y+p.t)) ∈ Ω ∧ (V (y-p.t),V y) ∈ Ω := by
  have edge (z : ℂ) (hz : z ∈ openStrip r) :
      (p.V (z + correction p W z),
       p.V ((z+p.t) + correction p W (z+p.t))) ∈ Ω := by
    have ha := (h.good z hz).2.2.1 0 h.hq
    change (p.nodes z (W z) 0, p.nodes z (W z) 1) ∈ Ω at ha
    rw [hf z hz 0 (Nat.zero_le _), hf z hz 1 h.hq] at ha
    simpa only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] using ha
  have hy' : y - p.t ∈ openStrip r := by
    simpa [openStrip] using hy
  have hb := edge (y - p.t) hy'
  rw [sub_add_cancel] at hb
  exact ⟨edge y hy, hb⟩

end Node

end TwistBand
