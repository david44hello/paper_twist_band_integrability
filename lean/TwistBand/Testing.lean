-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.Definitions
public import TwistBand.JetFourier

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division

def m (n : ℤ) (t : ℂ) := 1 - wave n (-t)

/-- Data for the comparison of the first inverse with a locally corrected
flux. At a nonresonant frequency only the value identity is used. -/
structure Equations (t : ℂ) (n : ℤ) (I : ℂ) (H G X Y E : Fn) : Prop where
  hH : DifferentiableAt ℂ H t
  hG : DifferentiableAt ℂ G t
  hX : DifferentiableAt ℂ X t
  hY : DifferentiableAt ℂ Y t
  zero : E t = 0
  jet : m n t = 0 → HasDerivAt E 0 t
  localEq : ∀ᶠ z in 𝓝 t, m n z * (H z - G z) = m n z * X z + Y z + I - E z

def penalty (K Q : ℕ) (η : ℝ) : ℝ :=
  1000*((K:ℝ)+1)^2*(Q:ℝ)/η

end Testing

end TwistBand
