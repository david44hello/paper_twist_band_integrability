-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division
open scoped ComplexConjugate

def step (L : ComplexPlane → ℂ) (V A R Z : Fn) (α : ℝ) (t : ℂ) : Phase.Step :=
  ⟨L,α,t,V,fun y => (t-α)*Z y,A,R⟩

def lift (V Z : Fn) (α : ℝ) : Trial :=
  fun y t => V (y+(t-α)*Z y)

def transport (L : ComplexPlane → ℂ) (V A Z : Fn) (α C : ℝ) : Trial :=
  fun y t =>
    let p := step L V A 0 Z α t
    deriv p.g y * p.J y - (t-α)*C

def cost (M B : ℝ) : ℝ := 1000*M^4*B^2

/-- The smoothing width S is chosen larger than the desired scale s.
The ratio s/S is fixed before going to the limit along the denominators. -/
structure Prepared (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane) (V A R Z : Fn)
    (α M B S e : ℝ) : Prop where
  hs : 0 < S
  hs1 : S ≤ 1
  he : 0 < e
  hm : 1 ≤ M
  hb : 1 ≤ B
  margin : S ≤ M⁻¹
  fit : B*e ≤ 1/64
  lift : Fixed.Pair L α S S (e^2) V A R
  bounds : Fixed.Bounds L Ω α S M V
  an : AnalyticOnNhd ℂ Z univ
  per : Function.Periodic Z (period:ℂ)
  real : ∀ z, Z (conj z) = conj (Z z)
  bounded : ∀ z ∈ strip 1, ‖Z z‖ ≤ B ∧ ‖deriv Z z‖ ≤ B

structure Moves (p : Phase.Step) (S e B : ℝ) : Prop where
  shift : ‖p.t-p.b‖ ≤ S^2*e/16
  w : ∀ y ∈ strip (S/2), ‖p.w y‖ ≤ B*S^2*e/16 ∧ ‖deriv p.w y‖ ≤ B*S^2*e/16
  diff : ∀ y ∈ strip (S/2), ‖p.D y‖ ≤ B*S^2*e ∧ ‖deriv p.D y‖ ≤ B*S^2*e
  g : ∀ y ∈ strip (S/2), p.g y ∈ strip (3*S/4)
  dg : ∀ y ∈ strip (S/2), ‖deriv p.g y‖ ≤ 2 ∧ ‖deriv p.g y-1‖ ≤ B*S^2*e
  back : ∀ y ∈ strip (S/4), y-p.t ∈ strip (S/2) ∧
    p.g (y-p.t) ∈ Metric.closedBall (y-p.b) (S/16) ∧
    p.g y - p.b ∈ Metric.closedBall (y-p.b) (S/16)
  input : ∀ y ∈ strip (S/4), p.InputAt y

end Origin

end TwistBand
