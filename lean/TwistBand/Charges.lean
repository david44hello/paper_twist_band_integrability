-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic
public import TwistBand.NodeSelect

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
namespace Charges

/-- Constants for a step, in units s=1/Q. Here l is the reciprocal mesh. -/
def node (M l : ℝ) := Node.node_constant M 2 (10000*l^3)
def localK (M l K : ℝ) := 100*(K+1)*node M l*l^3
def phaseCost (M l k : ℝ) := 100*M^4*k^2*l
def flux (M k : ℝ) := 2*(1+M*k)
def square (C : ℝ) := 2*C^2+C
def cubic (C : ℝ) := 3*C^4+C^3+3*C^2
def output (l K : ℝ) := (16*K+1)*(2*K+2)*(64*l)
def divisor (l K : ℝ) := 1000*(K+1)^2*l
def poles (K : ℝ) := (16*K+1)*(2*K+1)
def first (K b : ℝ) := 3+poles K*b
def normalized (M h : ℝ) := M*(2*(h+1))
def compared (M l K x b g : ℝ) :=
  M*(2*(2*(x+divisor l K*b)+3*(2*g)))
def second (K B z : ℝ) := 2*(3*B+poles K*z)
def globalK (h B i j : ℝ) := 1+h*B+i+j+2*(B+j)

def globalCost (M l K : ℝ) :=
  let k := localK M l K
  let C := phaseCost M l k
  let h := output l K
  let B := normalized M h
  let z := compared M l K (square C) (cubic C) (flux M k)
  globalK h B (first K (cubic C)) (second K B z)

/-- A majorant for the output constants and all smallness conditions. -/
def total (M l K : ℝ) :=
  let P := node M l
  let k := localK M l K
  let j := globalCost M l K
  let C := phaseCost M l j
  100*l^3+K+(P^2+32*P)*l^9+16*l*(k+j)+M*j+2*M*j*l+Phase.Step.loss C

end Charges
end Joint
end TwistBand
