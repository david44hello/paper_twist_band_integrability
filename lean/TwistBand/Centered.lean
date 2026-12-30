-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Node
public import TwistBand.ChainFixed

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain

def gauge (q : ℕ) (D : Vec) := total q (integrate D) / (q:ℂ)
def offset (q : ℕ) (D : Vec) (j : ℕ) := integrate D j - gauge q D

def rotate (q : ℕ) (D : Vec) (j : ℕ) :=
  if j < q then D ((j+1)%q) else 0

/-- Center the node corrections at the prescribed mean phase before
applying the Dirichlet inverse. A closed path can then be shifted by
one node with no further choice of parametrization. -/
def Problem.centered (p : Problem) (y : ℂ) (D : Vec) :=
  p.update (y - gauge p.q D) D

def Problem.nodes (p : Problem) (y : ℂ) (D : Vec) (j : ℕ) :=
  p.val (y - gauge p.q D) D j

def Problem.path (p : Problem) (y : ℂ) (D : Vec) : Prop :=
  ∀ j, 0 < j → j < p.q →
    L₁ p.L (p.nodes y D j) (p.nodes y D (j+1)) +
    L₂ p.L (p.nodes y D (j-1)) (p.nodes y D j) = 0

end Node

end TwistBand
