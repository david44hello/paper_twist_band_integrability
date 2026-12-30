-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint

def velocity (W : Trial) (x t : ℂ) := deriv (W x) t

def eqn (L : ComplexPlane → ℂ) (W : Trial) (x t : ℂ) :=
  L₁ L (W x t) (W (x+t) t) + L₂ L (W (x-t) t) (W x t)

def E (L : ComplexPlane → ℂ) (W : Trial) (x t : ℂ) :=
  euler L (sectionAt W t) t x

/-- At a solution the differentiated weighted equation is a backward
difference for every choice of parameter derivative. -/
def J (L : ComplexPlane → ℂ) (W : Trial) (x t : ℂ) :=
  L₁₂ L (W x t) (W (x+t) t) *
    (Joint.slope W x t * (velocity W (x+t) t + Joint.slope W (x+t) t) -
      velocity W x t * Joint.slope W (x+t) t)

def diagonal (L : ComplexPlane → ℂ) (W : Trial) (x t : ℂ) :=
  deriv (fun z => L₁ L z (W (x+t) t)) (W x t) +
    deriv (fun z => L₂ L (W (x-t) t) z) (W x t)

def variation (L : ComplexPlane → ℂ) (W : Trial) (x t a b c : ℂ) :=
  a * diagonal L W x t + b * L₁₂ L (W x t) (W (x+t) t) +
    c * L₁₂ L (W (x-t) t) (W x t)

end Jet

end TwistBand
