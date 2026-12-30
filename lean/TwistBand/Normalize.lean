-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectSlice
public import TwistBand.ZeroMeanDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint

def adjust (a A H : Trial) : Trial :=
  fun y t => Phase.divisionTarget (sectionAt a t) (sectionAt A t) (sectionAt H t) y

def constant (a A H : Trial) (t : ℂ) :=
  Phase.divisionConstant (sectionAt a t) (sectionAt A t) (sectionAt H t)

def good (α r d M : ℝ) (a : Trial) : Prop :=
  ∀ z ∈ closedBox α r d, GoodValue M⁻¹ M (a z.1 z.2)

def weighted (a A H : Trial) := fun y t => (H y t - A y t) / a y t

def inverse (a : Trial) := fun y t => (a y t)⁻¹

end Normalize

end TwistBand
