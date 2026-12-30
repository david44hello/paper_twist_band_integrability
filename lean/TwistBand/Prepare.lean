-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Division

/-- A single fixed-frequency step with four relative width losses. -/
structure Prepared (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (α r s η M k e : ℝ) (V A R w : Fn) : Prop where
  hr : 0 < r
  hs : 0 < s
  hs1 : s ≤ 1
  he : 0 < e
  hk : 1 ≤ k
  hM : 1 ≤ M
  hη : 0 < η
  hη1 : η ≤ 1
  margin : 4*(η*s) ≤ M⁻¹
  small : k*e ≤ η/8
  hp : Pair L α (r+4*(η*s)) s e V A R
  hb : Bounds L Ω α (r+4*(η*s)) M V
  hw : Correction L α (r+2*(η*s)) s e k V A R w

def rowCost (M k η : ℝ) := 100*M^4*k^2/η^2

def stepCost (M k η : ℝ) := 10 * (rowCost M k η)^4

def disk (r d : ℝ) := strip (r+d)

end Fixed

end TwistBand
