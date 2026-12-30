-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Node

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Division Chain
namespace Problem
variable (p : Problem)

/-- Forward and backward remainders after displacing adjacent phases. -/
def fp (z h : ℂ) :=
  deriv p.V z * (L₁ p.L (p.V z) (p.V (z+p.t+h)) -
    L₁ p.L (p.V z) (p.V (z+p.t))) - p.a z*h

def fm (z h : ℂ) :=
  deriv p.V z * (L₂ p.L (p.V (z-p.t-h)) (p.V z) -
    L₂ p.L (p.V (z-p.t)) (p.V z)) + p.a (z-p.t)*h

def mismatch (f : Fn) (y : ℂ) (D : Vec) (j : ℕ) :=
  f (p.arg y D (j-1)) - f (p.arg y D j - p.t)

theorem force_identity {D : Vec} {y : ℂ} {j : ℕ} (hj : 0 < j)
    (hf : p.arg y D (j+1) = p.arg y D j + p.t + D j)
    (hb : p.arg y D j = p.arg y D (j-1) + p.t + D (j-1))
    (he : euler p.L p.V p.t (p.arg y D j) =
      backward p.A p.t (p.arg y D j) + p.R (p.arg y D j)) :
    p.force y D j = p.R (p.arg y D j) + p.mismatch p.A y D j +
      p.mismatch p.a y D j * D (j-1) +
      p.fp (p.arg y D j) (D j) + p.fm (p.arg y D j) (D (j-1)) := by
  have hh : p.arg y D j - (p.t:ℂ) - D (j-1) = p.arg y D (j-1) := by
    rw [hb]; ring
  unfold force
  rw [if_neg hj.ne']
  simp only [residual,used,val,fp,fm,mismatch,hf,hh]
  simp only [euler,backward] at he
  linear_combination he

end Problem
end Node

end TwistBand
