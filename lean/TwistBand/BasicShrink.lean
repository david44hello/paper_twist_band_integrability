-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.FieldMeanR
public import TwistBand.FieldDifference
public import TwistBand.FieldSlope
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem raw_shape_shrink {α r d r' : ℝ} {V A : Trial} (hr : r' ≤ r)
    (h : Shape α r d V) (ha : Raw α r d A) :
    Shape α r' d V ∧ Raw α r' d A := by
  have hsub : closedBox α r' d ⊆ closedBox α r d := by
    intro z hz
    exact ⟨le_trans hz.1 hr, hz.2⟩
  constructor
  · exact {
      analytic := fun z hz => h.analytic z (hsub hz)
      degree := fun z hz => h.degree z (hsub hz)
      real := fun z hz => h.real z (hsub hz)
    }
  · exact {
      an := fun z hz => ha.an z (hsub hz)
      period_eq := fun z hz => ha.period_eq z (hsub hz)
      real := fun z hz => ha.real z (hsub hz)
    }

end Joint

end TwistBand
