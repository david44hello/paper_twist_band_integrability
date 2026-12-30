-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

structure Raw (α r d : ℝ) (A : Trial) : Prop where
  an : AnalyticOnNhd ℂ (Function.uncurry A) (closedBox α r d)
  period_eq : ∀ z ∈ closedBox α r d, A (z.1+period) z.2 = A z.1 z.2
  real : ∀ z ∈ closedBox α r d, A (conj z.1) (conj z.2) = conj (A z.1 z.2)

def cut (r : ℝ) (A : Trial) : Trial :=
  fun y t => localize r (sectionAt A t) y

def defect (L : ComplexPlane → ℂ) (V A : Trial) : Trial :=
  fun y t => euler L (sectionAt V t) t y - backward (sectionAt A t) t y

def fits (Ω : Set ComplexPlane) (α r d : ℝ) (V : Trial) : Prop :=
  ∀ z ∈ closedBox α r d, (V z.1 z.2,V (z.1+z.2) z.2) ∈ Ω

end Joint

end TwistBand
