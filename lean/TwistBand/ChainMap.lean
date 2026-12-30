-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainInverse
public import TwistBand.DiskCauchy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain

/-- A fixed-endpoint solve, expressed in increments. The full map takes
the ball of radius 4r to the ball of radius r/2. -/
structure MapData (q : ℕ) (r : ℝ) (U : Set ℂ) (T : ℂ → Vec → Vec) : Prop where
  count : 0 < q
  radius : 0 < r
  op : IsOpen U
  maps : ∀ y ∈ U, ∀ D, fixed q D → size q D (4*r) →
    fixed q (T y D) ∧ size q (T y D) (r/2)
  an : ∀ x ∈ U, ∀ {z : ℂ} (Y : ℂ → ℂ) (D : ℂ → Vec),
    Y z = x → AnalyticAt ℂ Y z → fixed q (D z) → size q (D z) (4*r) →
    (∀ j, AnalyticAt ℂ (fun w => D w j) z) →
    ∀ j, AnalyticAt ℂ (fun w => T (Y w) (D w) j) z

def LipschitzHalf (q : ℕ) (r : ℝ) (U : Set ℂ) (T : ℂ → Vec → Vec) : Prop :=
  ∀ y ∈ U, ∀ D G, fixed q D → fixed q G → size q D r → size q G r →
    ∀ b : ℝ, 0 < b → b ≤ 2*r → size q (D-G) b → size q (T y D - T y G) (b/2)

def iterate (T : ℂ → Vec → Vec) (n : ℕ) (y : ℂ) := (T y)^[n] 0

def valid (q : ℕ) (r : ℝ) (U : Set ℂ) (D : ℂ → Vec) : Prop :=
  (∀ y ∈ U, fixed q (D y) ∧ size q (D y) r) ∧
  ∀ j, AnalyticOnNhd ℂ (fun y => D y j) U

def interp (D G : Vec) (z : ℂ) : Vec := G + z • (D-G)

def pair (q : ℕ) (D G : Vec) : ℂ :=
  ∑ j ∈ Finset.range q, star (D j) * G j

def length (q : ℕ) (D : Vec) := Real.sqrt ((∑ j ∈ Finset.range q, ‖D j‖^2)/(q:ℝ))

end Chain

end TwistBand
