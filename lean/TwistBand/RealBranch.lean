-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Branch
open scoped ComplexConjugate

def embed (p : Plane) : ComplexPlane := (p.1,p.2)
def deck (p : Plane) : Plane := (p.1+period,p.2+period)
def shift (z : ComplexPlane) : ComplexPlane := (z.1+period,z.2+period)
def conjPair (z : ComplexPlane) : ComplexPlane := (conj z.1,conj z.2)
def toPair (F : Plane → Plane) (z : Plane) : Plane := (z.1,(F z).1)

structure RealData (F : Plane → Plane) (W A : Set Plane) (f : Plane → ℝ) : Prop where
  domain : IsOpen A
  periodicDomain : ∀ p, deck p ∈ A ↔ p ∈ A
  analytic : AnalyticOnNhd ℝ f A
  periodic : ∀ p ∈ A, f (deck p) = f p
  covers : ∀ z ∈ W, toPair F z ∈ A ∧ dx f (toPair F z) = z.2
  positive : ∀ p ∈ A, 0 < dp (dx f) p
  equations : ∀ p ∈ A, (p.1,dx f p) ∈ W ∧ F (p.1,dx f p) = (p.2,-dp f p)

structure Extension (A : Set Plane) (f : Plane → ℝ) (Ω : Set ComplexPlane)
    (L : ComplexPlane → ℂ) : Prop where
  op : IsOpen Ω
  real : ∀ p, embed p ∈ Ω ↔ p ∈ A
  agrees : ∀ p ∈ A, L (embed p) = (f p : ℂ)
  analytic : AnalyticOnNhd ℂ L Ω
  periodic : ∀ z ∈ Ω, shift z ∈ Ω ∧ (z.1-period,z.2-period) ∈ Ω ∧ L (shift z) = L z
  symmetric : ∀ z ∈ Ω, conjPair z ∈ Ω ∧ L (conjPair z) = conj (L z)

structure Patch (A : Set Plane) (f : Plane → ℝ) where
  x : Plane
  r : ℝ
  L : ComplexPlane → ℂ
  pos : 0 < r
  sub : Metric.ball x r ⊆ A
  an : AnalyticOnNhd ℂ L (Metric.ball (embed x) r)
  eq : ∀ p ∈ Metric.ball x r, L (embed p) = Complex.ofReal (f p)

def Patch.set {A : Set Plane} {f : Plane → ℝ} (P : Patch A f) :=
  Metric.ball (embed P.x) P.r

def extended (A : Set Plane) (f : Plane → ℝ) := ⋃ P : Patch A f, P.set

end Branch

end TwistBand
