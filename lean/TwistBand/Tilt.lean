-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectResidual
public import TwistBand.LocalField

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open scoped ComplexConjugate
open Joint Division Projected

def forward (W : Trial) : Trial := fun y t => W (y+t/2) t
def back (W : Trial) : Trial := fun y t => W (y-t/2) t
def skew (L : ComplexPlane → ℂ) (V : Trial) : Trial :=
  fun y t => coeff L (sectionAt V t) t (y-t/2)

end Tilt

end TwistBand
