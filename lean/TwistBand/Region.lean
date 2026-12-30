-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Region

def bandSet (D : Set ℝ) (γ : ℝ → ℝ → ℝ) : Set Plane := leafMap γ '' cylinder D

def patch (u v : ℝ → ℝ) (a b : ℝ) : Set Plane :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ uIcc (u z.1) (v z.1)}

def width (u v : ℝ → ℝ) (x : ℝ) := |v x - u x|

def normLength (w : ℝ → ℝ) (x : ℝ) :=
  period * (∫ z in (0:ℝ)..x, w z) / (∫ z in (0:ℝ)..period, w z)

def area (w : ℝ → ℝ) (a b : ℝ) := ∫ z in a..b, w z

def lo (f g : ℝ → ℝ) (x : ℝ) := min (f x) (g x)
def hi (f g : ℝ → ℝ) (x : ℝ) := max (f x) (g x)

end Region
end TwistBand
