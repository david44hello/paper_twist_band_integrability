-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division
public import TwistBand.Phase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace RowLoss

open Division

/-- Local majorant on the circle of radius d around z. -/
def envelope (f : Fn) (d : ℝ) (z : ℂ) : ℝ :=
  (∫ θ in (0 : ℝ)..period, ‖f (z + (d : ℂ) * Complex.exp (θ * Complex.I))‖) / period

def envelopeC (f : Fn) (d : ℝ) (z : ℂ) := Complex.ofReal (envelope f d z)

def analytic (f : Fn) (r : ℝ) := AnalyticOnNhd ℂ f (strip r)

def moves (f : Fn) (r d : ℝ) := ∀ z ∈ strip r, ‖f z - z‖ ≤ d

def pointwise (f : Fn) (r d : ℝ) : Prop :=
  ∀ z ∈ strip r, 0 ≤ envelope f d z ∧
    ‖deriv f z‖ ≤ 4/d * envelope f d z ∧
    ∀ w ∈ Metric.closedBall z (d/2), ∀ v ∈ Metric.closedBall z (d/2),
      ‖f w - f v‖ ≤ (4/d * envelope f d z) * ‖w-v‖

def control (f : Fn) (r d : ℝ) (p : ℕ) (B : ℝ) : Prop :=
  rowBound p (envelopeC f d) r B ∧ pointwise f r d

end RowLoss

end TwistBand
