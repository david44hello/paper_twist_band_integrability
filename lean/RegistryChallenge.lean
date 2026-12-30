-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set

namespace TwistBand

abbrev Plane := ℝ × ℝ

def period : ℝ := 2 * Real.pi

def Lift (V : ℝ → ℝ) : Prop := ∀ y, V (y + period) = V y + period

def BoundedSlopes (V : ℝ → ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀ x y : ℝ, x ≤ y → m * (y-x) ≤ V y - V x ∧ V y - V x ≤ M * (y-x)

def BaseConjugacy (f : ℝ → ℝ) (α : ℝ) (V : ℝ → ℝ) : Prop :=
  Lift V ∧ BoundedSlopes V ∧ Function.Surjective V ∧ ∀ y, f (V y) = V (y + α)

def successor (F : Plane → Plane) (γ : ℝ → ℝ) (x : ℝ) : ℝ := (F (x, γ x)).1

def InvariantGraph (F : Plane → Plane) (γ : ℝ → ℝ) : Prop :=
  Continuous γ ∧ Function.Periodic γ period ∧
  ∀ x, (F (x, γ x)).2 = γ (successor F γ x)

def Admissible (α : ℝ) : Prop :=
  ∃ c τ : ℝ, 0 < c ∧ 2 ≤ τ ∧ ∀ N : ℕ, ∃ Q : ℕ, N < Q ∧
    ∀ n : ℕ, 0 < n → ∀ z : ℤ,
      c / (Q * (1 + (n : ℝ) / Q) ^ τ) ≤ |(n : ℝ)*α - (z : ℝ)*period|

def W22 (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ AbsolutelyContinuousOnInterval (deriv u) 0 period ∧
    MemLp (deriv (deriv u)) 2 (volume.restrict (Icc 0 period))

def PositiveSpeed (u : ℝ → ℝ) : Prop := ContDiff ℝ 1 u ∧ ∀ y, 0 < deriv u y

def Regular (F : Plane → Plane) (γ V : ℝ → ℝ) : Prop :=
  W22 γ ∧ W22 (successor F γ) ∧ PositiveSpeed V

def IsVerticalTwist (F : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x p q : ℝ, (x,p) ∈ U → (x,q) ∈ U → p < q → (F (x,p)).1 < (F (x,q)).1

end TwistBand

namespace TwistBand

/-- The two partial derivatives in lifted canonical coordinates. -/
def dx (f : Plane → ℝ) (z : Plane) := deriv (fun x => f (x,z.2)) z.1
def dp (f : Plane → ℝ) (z : Plane) := deriv (fun p => f (z.1,p)) z.2

def jac (F : Plane → Plane) (z : Plane) : ℝ :=
  dx (Prod.fst ∘ F) z * dp (Prod.snd ∘ F) z -
  dp (Prod.fst ∘ F) z * dx (Prod.snd ∘ F) z

def graphIn (U : Set Plane) (γ : ℝ → ℝ) : Prop := ∀ x, (x,γ x) ∈ U

/-- Exactness is expressed by a periodic primitive of p dx - P dX. -/
def Exact (F : Plane → Plane) (U : Set Plane) : Prop :=
  ∃ S : Plane → ℝ, AnalyticOnNhd ℝ S U ∧ ∀ z ∈ U,
    S (z.1 + period, z.2) = S z ∧
    dx S z = z.2 - (F z).2 * dx (Prod.fst ∘ F) z ∧
    dp S z = -(F z).2 * dp (Prod.fst ∘ F) z

structure Twist (F : Plane → Plane) (U : Set Plane) : Prop where
  domain : IsOpen U
  periodic : ∀ z : Plane, (z.1 + period,z.2) ∈ U ↔ z ∈ U
  analytic : AnalyticOnNhd ℝ F U
  inverse : ∃ G : Plane → Plane, AnalyticOnNhd ℝ G (F '' U) ∧ LeftInvOn G F U
  equivariant : ∀ z ∈ U, F (z.1 + period,z.2) = ((F z).1 + period,(F z).2)
  area : ∀ z ∈ U, jac F z = 1
  exactness : Exact F U
  positive : ∀ z ∈ U, 0 < dp (Prod.fst ∘ F) z

def cylinder (D : Set ℝ) : Set Plane := {z | z.2 ∈ D}

def leafMap (γ : ℝ → ℝ → ℝ) (z : Plane) : Plane := (z.1,γ z.2 z.1)

structure Interval (D : Set ℝ) : Prop where
  op : IsOpen D
  connected : OrdConnected D
  nonempty : D.Nonempty

/-- The parameter c is an arbitrary continuous label, without any regularity in c. -/
structure Band (F : Plane → Plane) (U : Set Plane) (D : Set ℝ)
    (γ : ℝ → ℝ → ℝ) : Prop where
  interval : Interval D
  leaf : ∀ c ∈ D, InvariantGraph F (γ c)
  inside : ∀ c ∈ D, graphIn U (γ c)
  order : ∀ x, StrictMonoOn (fun c => γ c x) D
  joint : ContinuousOn (leafMap γ) (cylinder D)
  openBand : IsOpen (leafMap γ '' cylinder D)

def LocalBiLip (D : Set ℝ) (γ : ℝ → ℝ → ℝ) : Prop :=
  ∀ z ∈ cylinder D, ∃ r m M : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧
    ∀ u ∈ Metric.ball z r ∩ cylinder D, ∀ v ∈ Metric.ball z r ∩ cylinder D,
      m * dist u v ≤ dist (leafMap γ u) (leafMap γ v) ∧
      dist (leafMap γ u) (leafMap γ v) ≤ M * dist u v

def Thin (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∃ C : ℝ, Function.Injective a ∧ (∀ j, a j ∈ D ∧ a j ≠ c) ∧
    TendstoUniformly (fun j => γ (a j)) (γ c) atTop ∧ 0 < C ∧
    ∀ j x y, |γ (a j) x - γ c x| ≤ C * |γ (a j) y - γ c y|

def chartBase (Φ : Plane → Plane) (t y : ℝ) := (Φ (y,t)).1

/-- An analytic frequency parametrization of precisely the leaves indexed by D.
The first coordinate has degree one and is an analytic diffeomorphism on each leaf. -/
structure FrequencyChart (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ)
    (T : Set ℝ) (Φ : Plane → Plane) : Prop where
  interval : Interval T
  analytic : AnalyticOnNhd ℝ Φ (cylinder T)
  inverse : ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder T) ∧ LeftInvOn Ψ Φ (cylinder T)
  leaves : ∃ ρ : ℝ → ℝ, BijOn ρ T D ∧
    ∀ t ∈ T, ∀ y, (Φ (y,t)).2 = γ (ρ t) (chartBase Φ t y)
  degree : ∀ t ∈ T, Lift (chartBase Φ t)
  onto : ∀ t ∈ T, Function.Surjective (chartBase Φ t)
  speed : ∀ t ∈ T, ∀ y, 0 < deriv (chartBase Φ t) y
  dynamics : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t)

/-- The action I satisfies dI/dt = det DΦ, giving the canonical area form dy ∧ dI. -/
def Action (T : Set ℝ) (Φ : Plane → Plane) : Prop :=
  ∃ I ω : ℝ → ℝ, AnalyticOnNhd ℝ I T ∧ AnalyticOnNhd ℝ ω (I '' T) ∧
    LeftInvOn ω I T ∧ (∀ t ∈ T, 0 < deriv ω (I t)) ∧
    ∀ t ∈ T, 0 < deriv I t ∧ ∀ y : ℝ, deriv I t = jac Φ (y,t)

def Integrable (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) : Prop :=
  ∃ T Φ, FrequencyChart F D γ T Φ ∧ Action T Φ

def IntegrableNear (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ J ⊆ D, Interval J ∧ c ∈ J ∧ Integrable F J γ

def Rotational (F : Plane → Plane) (γ : ℝ → ℝ) : Prop :=
  ∃ α V, BaseConjugacy (successor F γ) α V

end TwistBand

namespace TwistBand

open scoped ComplexConjugate

abbrev ComplexPlane := ℂ × ℂ
abbrev Trial := ℂ → ℂ → ℂ

def strip (s : ℝ) := {y : ℂ | |y.im| ≤ s}
def openStrip (s : ℝ) := {y : ℂ | |y.im| < s}

def L₁ (L : ComplexPlane → ℂ) (x X : ℂ) := deriv (fun a => L (a,X)) x
def L₂ (L : ComplexPlane → ℂ) (x X : ℂ) := deriv (fun b => L (x,b)) X
def L₁₂ (L : ComplexPlane → ℂ) (x X : ℂ) := deriv (L₁ L x) X

/-- A holomorphic extension of the local generating function.
The real pairs generate actual trajectories, with the sign convention p=L₁, P=−L₂. -/
structure Generating (F : Plane → Plane) (U : Set Plane) (Ω : Set ComplexPlane)
    (L : ComplexPlane → ℂ) : Prop where
  op : IsOpen Ω
  holomorphic : AnalyticOnNhd ℂ L Ω
  periodic : ∀ z ∈ Ω, (z.1 + period,z.2 + period) ∈ Ω ∧
    (z.1 - period,z.2 - period) ∈ Ω ∧ L (z.1 + period,z.2 + period) = L z
  symmetric : ∀ z ∈ Ω, (conj z.1,conj z.2) ∈ Ω ∧ L (conj z.1,conj z.2) = conj (L z)
  real : ∀ x X : ℝ, ((x : ℂ),(X : ℂ)) ∈ Ω →
    0 < (L₁₂ L x X).re ∧ (x,(L₁ L x X).re) ∈ U ∧
    F (x,(L₁ L x X).re) = (X,-(L₂ L x X).re)

def GeneratesGraph (F : Plane → Plane) (γ : ℝ → ℝ) (Ω : Set ComplexPlane)
    (L : ComplexPlane → ℂ) : Prop :=
  ∀ x : ℝ, ((x : ℂ), (successor F γ x : ℂ)) ∈ Ω ∧
    L₁ L x (successor F γ x) = (γ x : ℂ)

def euler (L : ComplexPlane → ℂ) (V : ℂ → ℂ) (t y : ℂ) : ℂ :=
  deriv V y * (L₁ L (V y) (V (y+t)) + L₂ L (V (y-t)) (V y))

def coeff (L : ComplexPlane → ℂ) (V : ℂ → ℂ) (t y : ℂ) : ℂ :=
  deriv V y * deriv V (y+t) * L₁₂ L (V y) (V (y+t))

def backward (A : ℂ → ℂ) (t y : ℂ) := A y - A (y-t)

def GoodValue (b M : ℝ) (z : ℂ) : Prop :=
  b ≤ z.re ∧ ‖z‖ ≤ M ∧ b ≤ z⁻¹.re ∧ ‖z⁻¹‖ ≤ M

def rowPower (p : ℕ) (u : ℂ → ℂ) (v : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..period, ‖u (x + (v : ℂ) * Complex.I)‖ ^ p) / period

def MeanZero (u : ℂ → ℂ) := (∫ x in (0:ℝ)..period, u (x : ℂ)) = 0

def StripFunction (s : ℝ) (u : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ u (strip s) ∧ Function.Periodic u (period : ℂ) ∧
  ∀ y ∈ strip s, u (conj y) = conj (u y)

def CutoffLift (s : ℝ) (V : ℂ → ℂ) : Prop :=
  (∀ y : ℂ, V (conj y) = conj (V y)) ∧
  ∃ (S : Finset ℤ) (a : ℤ → ℂ), (∀ n ∈ S, |(n : ℝ)| * s ≤ 1) ∧
    ∀ y : ℂ, V y = y + ∑ n ∈ S, a n * Complex.exp (Complex.I * n * y)

/-- The three errors use the same arbitrary ε for small enough s.
Row powers are normalized integrals, so the bound on A is squared. -/
structure SmoothAt (L : ComplexPlane → ℂ) (V₀ : ℝ → ℝ) (α b M ε s : ℝ)
    (V A R : ℂ → ℂ) : Prop where
  cutoff : CutoffLift s V
  flux : StripFunction s A
  remainder : StripFunction s R
  means : MeanZero A ∧ MeanZero R
  identity : ∀ y ∈ strip s, euler L V α y = backward A α y + R y
  approx : ∀ y ∈ strip s,
    ‖V y - (V₀ y.re : ℂ)‖ ≤ M * s ∧ ‖deriv V y - Complex.ofReal (deriv V₀ y.re)‖ ≤ ε
  bounds : ∀ y ∈ strip s, GoodValue b M (deriv V y) ∧ GoodValue b M (coeff L V α y)
  errors : ∀ v : ℝ, |v| ≤ s →
    rowPower 2 A v ≤ (ε*s^2)^2 ∧ rowPower 1 R v ≤ ε*s^3

def Smoothing (L : ComplexPlane → ℂ) (V₀ : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ V A R, SmoothAt L V₀ α b M ε s V A R

def box (α r d : ℝ) : Set ComplexPlane :=
  {z | |z.1.im| < r ∧ ‖z.2 - (α : ℂ)‖ < d}

def inBand (γ : ℝ → ℝ → ℝ) (D : Set ℝ) (x p : ℝ) : Prop :=
  ∃ c ∈ D, γ c x = p

/-- The slightly wider strip makes both neighboring evaluations meaningful. -/
structure Approximate (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (γ : ℝ → ℝ → ℝ) (K : Set ℝ) (α c b M s : ℝ) (m : ℕ) (V : Trial) : Prop where
  analytic : AnalyticOnNhd ℂ (Function.uncurry V) (box α (c*s+c*s^2) (c*s^2))
  degree : ∀ z ∈ box α (c*s+c*s^2) (c*s^2), V (z.1 + period) z.2 = V z.1 z.2 + period
  real : ∀ z ∈ box α (c*s+c*s^2) (c*s^2), V (conj z.1) (conj z.2) = conj (V z.1 z.2)
  bounded : ∀ z ∈ box α (c*s) (c*s^2), ‖V z.1 z.2 - z.1‖ ≤ M ∧
    GoodValue b M (deriv (fun y => V y z.2) z.1) ∧
    GoodValue b M (coeff L (fun y => V y z.2) z.2 z.1)
  error : ∀ z ∈ box α (c*s) (c*s^2), ‖euler L (fun y => V y z.2) z.2 z.1‖ ≤ s^m
  pairs : ∀ z ∈ box α (c*s) (c*s^2),
    Metric.ball (V z.1 z.2,V (z.1+z.2) z.2) b ⊆ Ω ∧
    Metric.ball (V (z.1-z.2) z.2,V z.1 z.2) b ⊆ Ω
  states : ∀ y t : ℝ, |t-α| < c*s^2 →
    inBand γ K (V y t).re (L₁ L (V y t) (V (y+t : ℝ) t)).re

def Scaled (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (γ : ℝ → ℝ → ℝ) (D : Set ℝ) (α : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (c b M : ℝ) (K : Set ℝ), 0 < c ∧ 0 < b ∧ 0 < M ∧
    IsCompact K ∧ OrdConnected K ∧ K ⊆ D ∧ ∀ N : ℕ, ∃ j : ℕ,
    let Q := (Real.convergent (α / period) j).den
    N < Q ∧ ∃ V, Approximate L Ω γ K α c b M (1/Q) m V

end TwistBand

namespace TwistBand

open scoped ENNReal

/-- Theorem 1.1 in the lifted coordinates of Section 1. -/
def Theorem11 : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ),
    Twist F U → Band F U D γ → ∀ c ∈ D,
    ((∀ α V, Irrational (α / period) → BaseConjugacy (successor F (γ c)) α V →
      IntegrableNear F D γ c) ∧
      (IntegrableNear F D γ c → Rotational F (γ c)))

/-- Both the global and the local assertion of Corollary 1.2. -/
def Corollary12 : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ),
    Twist F U → Band F U D γ →
    (LocalBiLip D γ → Integrable F D γ) ∧
    ∀ c ∈ D, Thin D γ c → IntegrableNear F D γ c

/-- Theorem 1.3 includes the size of the exceptional set on the full real line. -/
def Theorem13 : Prop :=
  (∀ α, Admissible α → Irrational (α / period)) ∧
  dimH {α : ℝ | ¬ Admissible α} ≤ (1 / 2 : ℝ≥0∞) ∧
  ∀ (α : ℝ), Admissible α → ∀ (F : Plane → Plane) (U : Set Plane) (γ V : ℝ → ℝ),
    Twist F U → graphIn U γ → InvariantGraph F γ → BaseConjugacy (successor F γ) α V →
    AnalyticOnNhd ℝ γ univ ∧ AnalyticOnNhd ℝ V univ

/-- Lemma 2.1 only requires one invariant graph. -/
def Lemma21 : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (γ V : ℝ → ℝ) (α : ℝ),
    Twist F U → graphIn U γ → InvariantGraph F γ → Irrational (α / period) →
    BaseConjugacy (successor F γ) α V → Regular F γ V

/-- Lemma 3.1, for the local generating function and the original conjugacy. -/
def Lemma31 : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (γ V : ℝ → ℝ) (α : ℝ)
    (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
    Twist F U → graphIn U γ → InvariantGraph F γ → Irrational (α / period) →
    BaseConjugacy (successor F γ) α V → Generating F U Ω L → GeneratesGraph F γ Ω L →
    Smoothing L V α

/-- Proposition 4.1 uses the entire filled band and a single irrational leaf. -/
def Proposition41 : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (c : ℝ)
    (V : ℝ → ℝ) (α : ℝ) (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ),
    Twist F U → Band F U D γ → c ∈ D → Irrational (α / period) →
    BaseConjugacy (successor F (γ c)) α V → Generating F U Ω L →
    GeneratesGraph F (γ c) Ω L → Scaled L Ω γ D α

end TwistBand

namespace TwistBand

/-- A chart of the foliation, before checking the horizontal derivative. -/
structure LeafChart (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ)
    (T : Set ℝ) (Φ : Plane → Plane) : Prop where
  interval : Interval T
  analytic : AnalyticOnNhd ℝ Φ (cylinder T)
  inverse : ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder T) ∧ LeftInvOn Ψ Φ (cylinder T)
  leaves : ∃ ρ : ℝ → ℝ, BijOn ρ T D ∧
    ∀ t ∈ T, ∀ y, (Φ (y,t)).2 = γ (ρ t) (chartBase Φ t y)
  degree : ∀ t ∈ T, Lift (chartBase Φ t)
  onto : ∀ t ∈ T, Function.Surjective (chartBase Φ t)
  dynamics : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t)

/-- Chen, A local analytic integral at every rational leaf of a filled twist band,
Theorem. Only its case with a specified rational conjugacy is required. -/
def ChenRational : Prop :=
  ∀ (F : Plane → Plane) (U : Set Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ),
    Twist F U → Band F U D γ → ∀ c ∈ D, ∀ (α : ℝ) (V : ℝ → ℝ),
    ¬Irrational (α / period) → BaseConjugacy (successor F (γ c)) α V →
    ∃ J ⊆ D, Interval J ∧ c ∈ J ∧ ∃ T Φ, LeafChart F J γ T Φ

namespace Spectral

def wave (t : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * t * z)
def coefficient (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (∫ x in (0 : ℝ)..period, f x * wave (-(n : ℝ)) x) / (period : ℂ)

end Spectral

namespace Division
abbrev Fn := ℂ → ℂ

end Division

namespace Joint
open Division
def sectionAt (V : Trial) (t : ℂ) : Fn := fun z => V z t

end Joint

namespace Disk
def center (n i : ℤ) : ℝ := i*period/n

end Disk

namespace Projected
open Division Spectral Disk Joint

abbrev Modes := ℤ → ℂ → ℂ

def support (N : ℕ) := (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0

def coeffs (A : Trial) (n : ℤ) (t : ℂ) := coefficient (fun x => A x t) n

def weightAt (v : ℝ) (n : ℤ) : ℂ := Real.exp (-(n:ℝ)*v)

def atHeight (v : ℝ) (H : Modes) : Modes :=
  fun n t => H n t * weightAt v n

def vanishes (A : Trial) (α d : ℝ) : Prop :=
  ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → MeanZero (sectionAt A t)

def resonantBound (A : Trial) (α d r : ℝ) (N : ℕ) (c : ℝ) :=
  ∀ n ∈ support N, ∀ i : ℤ, |center n i-α| ≤ d →
    ∀ v : ℝ, |v| ≤ r → ‖atHeight v (coeffs A) n (center n i)‖ ≤ c

end Projected

namespace Tilt
open scoped ComplexConjugate
open Joint Division Projected

/-- A tilted strip reserves room for a shift of size ν times the step. -/
def box (α r d ν : ℝ) : Set ComplexPlane :=
  {z | |z.1.im| + ν*|z.2.im| ≤ r ∧ ‖z.2-(α:ℂ)‖ ≤ d}

structure Regular (α r d ν : ℝ) (W : Trial) : Prop where
  an : AnalyticOnNhd ℂ (Function.uncurry W) (box α r d ν)
  per : ∀ z ∈ box α r d ν, W (z.1+period) z.2 = W z.1 z.2
  real : ∀ z ∈ box α r d ν, W (conj z.1) (conj z.2) = conj (W z.1 z.2)

def bounded (α r d ν : ℝ) (W : Trial) (B : ℝ) :=
  ∀ z ∈ box α r d ν, ‖W z.1 z.2‖ ≤ B

def diff (W : Trial) : Trial := fun y t => W (y+t/2) t - W (y-t/2) t

def size (N : ℕ) (δ : ℝ) := 1+(N:ℝ)+δ⁻¹

/-- The estimate of Chen, "A local analytic integral at every rational
leaf of a filled twist band", (3)-(4). We use only the existence of a periodic
solution, with j = 0, a₀ = 10, b = 3, J = 11, restricted to the closed
strip at index 12. The center condition is stated on every horizontal
row, equivalently with the exponential weight at the outer row. -/
def division_estimate (p : ℕ) (σ : ℝ) : Prop :=
  ∀ (α r d δ ν : ℝ) (N : ℕ),
    r ≤ σ → 0 < d → d < r/4 → 0 < δ → δ < d/100 → 1 ≤ N →
    (ν = 1 ∨ ν = 1/2) → ∀ (W : Trial) (M η : ℝ),
    0 < M → 0 < η → Regular α r d ν W → vanishes W α d → bounded α r d ν W M →
    resonantBound W α (d-3*δ) (r-10*δ) N η →
    ∃ H : Trial, Regular α (r-12*δ) (d-12*δ) (ν-1/2) H ∧
      (∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ)) ∧
      bounded α (r-12*δ) (d-12*δ) (ν-1/2) H (size N δ ^ p * (M+η)) ∧
      bounded α (r-12*δ) (d-12*δ) ν (diff H - W)
        (size N δ ^ p * (η+M*Real.exp (-δ*N)))

def ChenDivision : Prop := ∃ (p : ℕ) (σ : ℝ), 0 < σ ∧ division_estimate p σ

end Tilt

end TwistBand

namespace TwistBand.Results

/-- Theorem 1.1. Both conclusions are stated given Chen's division
estimates. Let an analytic exact positive twist map on an open horizontally
periodic domain preserve an open filled band as in Band. On a specified
leaf, an increasing surjective degree-one bi-Lipschitz base conjugacy at a
step with irrational ratio to 2π gives a local analytic frequency chart
and action. Such coordinates give a base conjugacy on the specified leaf. -/
theorem chart (division : Tilt.ChenDivision) : Theorem11 := by sorry

/-- Corollary 1.2. Both assertions are given Chen's division estimates and
rational-leaf theorem. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve an open filled band as in Band. If
the joint leaf map is locally bi-Lipschitz, the band admits a global chart
and action. A leaf approached uniformly by distinct other band leaves whose
vertical gaps are uniformly comparable on each such leaf has a local chart
and action. -/
theorem band (division : Tilt.ChenDivision) (rational : ChenRational) : Corollary12 := by sorry

/-- Theorem 1.3. For fixed c > 0 and τ ≥ 2, the bound in Admissible at
arbitrarily large integer scales implies irrationality of the ratio to 2π.
The set of steps admitting no such constants has Hausdorff dimension at
most one half. Let an analytic exact positive twist map on an open horizontally
periodic domain preserve a continuous periodic graph in that domain. At an
admissible step, an increasing surjective degree-one bi-Lipschitz base
conjugacy and the graph are analytic. -/
theorem single : Theorem13 := by sorry

/-- Lemma 2.1. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve a continuous periodic graph in that
domain. Given an increasing surjective degree-one bi-Lipschitz base conjugacy
at a step with irrational ratio to 2π, the graph and its successor have
square-integrable second derivatives. The conjugacy has continuous positive
speed. -/
theorem regularity : Lemma21 := by sorry

/-- Lemma 3.1. Under the hypotheses of Lemma 2.1, suppose a holomorphic
generating function for the graph satisfies Generating and GeneratesGraph.
For each positive error parameter and all sufficiently small positive
widths s, there are real-symmetric cutoff lifts with the approximation and
coefficient bounds and a decomposition satisfying the two error bounds
on every row of height between −s and s. -/
theorem smoothing : Lemma31 := by sorry

/-- Proposition 4.1. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve an open filled band as in Band. On
a specified leaf assume an increasing surjective degree-one bi-Lipschitz
base conjugacy at a step with irrational ratio to 2π and a holomorphic
generating function satisfying Generating and GeneratesGraph. Every positive
integer order is attained at arbitrarily large convergent denominators, with
the scaled domains, residual and margins in Approximate. -/
theorem scaled : Proposition41 := by sorry

end TwistBand.Results
