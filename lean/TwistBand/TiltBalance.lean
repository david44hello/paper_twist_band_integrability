-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltLocal
public import TwistBand.NormOutput

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division

def clip (r ν : ℝ) (W : Trial) : Trial :=
  fun y t => if |y.im| + ν * |t.im| ≤ r then W y t else 0

def originRatio (r : ℝ) (A H : Trial) : ℂ → ℂ :=
  Normalize.constant (cut r A) 0 H

def balanced (r : ℝ) (A H : Trial) : Trial :=
  fun y t => (H y t + originRatio r A H t) / A y t

structure Middle (α r d : ℝ) (A H B : Trial) (b : ℝ) : Prop where
  reg : Regular α r d (1/2) B
  period_eq : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → Function.Periodic (sectionAt B t) (period:ℂ)
  mean : Projected.vanishes B α d
  size : bounded α r d (1/2) B b
  eqn : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∃ k : ℂ, ∀ y : ℂ, (y,t) ∈ box α r d (1/2) →
    A y t * B y t = H y t + k

end Tilt

end TwistBand
