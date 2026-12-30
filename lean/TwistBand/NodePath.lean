-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodeArg
public import TwistBand.EulerStrip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain

def Problem.admissible (p : Problem) (Ω : Set ComplexPlane) (y : ℂ) (D : Vec) :=
  ∀ j < p.q, (p.nodes y D j,p.nodes y D (j+1)) ∈ Ω

def Problem.closes (p : Problem) (y : ℂ) (D : Vec) :=
  L₁ p.L (p.nodes y D p.q) (p.nodes y D 1 + p.q*(p.t:ℂ)) +
    L₂ p.L (p.nodes y D (p.q-1)) (p.nodes y D p.q) = 0

def Problem.real_nodes (p : Problem) (y : ℂ) (D : Vec) :=
  ∀ j ≤ p.q, ((p.nodes y D j).re : ℂ) = p.nodes y D j

def Problem.start_in (p : Problem) (γ : ℝ → ℝ → ℝ) (J : Set ℝ)
    (y : ℂ) (D : Vec) :=
  inBand γ J (p.nodes y D 0).re (L₁ p.L (p.nodes y D 0) (p.nodes y D 1)).re

structure Paths (p : Problem) (Ω : Set ComplexPlane) (r u : ℝ) (W : ℂ → Vec) : Prop where
  hr : 0 < r
  hq : 0 < p.q
  analytic : ∀ j, AnalyticOnNhd ℂ (fun y => W y j) (openStrip r)
  good : ∀ y ∈ openStrip r, fixed p.q (W y) ∧ size p.q (W y) u ∧
    p.admissible Ω y (W y) ∧ p.path y (W y)
  unique : ∀ y ∈ openStrip r, ∀ D, fixed p.q D → size p.q D u → p.path y D → D = W y

def correction (p : Problem) (W : ℂ → Vec) (y : ℂ) := -gauge p.q (W y)

end Node

end TwistBand
