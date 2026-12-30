-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Motion

def point (γ V : ℝ → ℝ) (y : ℝ) : Plane := (V y,γ (V y))
def speed (V : ℝ → ℝ) := deriv V
def slope (γ V : ℝ → ℝ) (y : ℝ) := deriv γ (V y)
def frame (γ V : ℝ → ℝ) (y u v : ℝ) : Plane :=
  (speed V y * u, speed V y * slope γ V y * u + v / speed V y)
def inv (γ V : ℝ → ℝ) (y : ℝ) (p : Plane) : Plane :=
  (p.1 / speed V y, speed V y * (p.2 - slope γ V y * p.1))
def step (F : Plane → Plane) (γ V : ℝ → ℝ) (α y u v : ℝ) : Plane :=
  inv γ V (y+α) (F (point γ V y + frame γ V y u v) - F (point γ V y))
def twistB (F : Plane → Plane) (γ V : ℝ → ℝ) (α y : ℝ) :=
  dp (Prod.fst ∘ F) (point γ V y) / (speed V y * speed V (y+α))

def u (V : ℝ → ℝ) (h y : ℝ) := (V (y+h) - V y) / speed V y
def v (γ V : ℝ → ℝ) (h y : ℝ) :=
  speed V y * (γ (V (y+h)) - γ (V y) - slope γ V y * (V (y+h) - V y))
def ratio (γ V : ℝ → ℝ) (h y : ℝ) := v γ V h y / (u V h y)^2

def rem (F : Plane → Plane) (γ V : ℝ → ℝ) (α y u v : ℝ) :=
  step F γ V α y u v - (u + twistB F γ V α y * v, v)

/-- Taylor estimate for the two coordinates, with the pure tangential quadratic term isolated. -/
def quadratic (F : Plane → Plane) (γ V : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ (C r : ℝ) (B : ℝ → Plane), 0 < C ∧ 0 < r ∧
    ∀ y : ℝ, ‖B y‖ ≤ C ∧ ∀ x z : ℝ, |x| + |z| ≤ r →
      ‖rem F γ V α y x z - x^2 • B y‖ ≤ C * (|x|^3 + |x*z| + z^2)

def boundedSecants (γ V b : ℝ → ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ 1 ≤ M ∧
    (∀ y, m ≤ b y ∧ b y ≤ M ∧ m ≤ speed V y ∧ speed V y ≤ M) ∧
    ∀ h y, m*|h| ≤ |u V h y| ∧ |u V h y| ≤ M*|h| ∧
      |v γ V h y| ≤ M*|h| ∧ 0 ≤ h * u V h y

def advances (F : Plane → Plane) (γ V : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ h y, step F γ V α y (u V h y) (v γ V h y) = (u V h (y+α), v γ V h (y+α))

def firstOrder (u v : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ h : ℝ, 0 < |h| → |h| ≤ r → ∀ y,
    |v h (y+α) - v h y| ≤ K*h^2 ∧
    |u h (y+α) - u h y - b y * v h y| ≤ K*h^2

def gain (u : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ h : ℝ, 0 < |h| → |h| ≤ r → ∀ y,
    |(u h (y+α)-u h y)/u h y| ≤ 1/2 ∧
    |(u h (y+α)-u h y)/u h y| ≤ K*Real.sqrt |h|

def riccati (γ V b : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ (K r : ℝ) (c : ℝ → ℝ), 0 < K ∧ 0 < r ∧ ∀ h : ℝ, 0 < |h| → |h| ≤ r →
    ∀ y, |ratio γ V h (y+α) - ratio γ V h y - c y + 2*b y*u V h y*(ratio γ V h y)^2| ≤
      K * (|h| * (1 + |ratio γ V h y|) + |h| * Real.sqrt |h| * (ratio γ V h y)^2)

end Motion

end TwistBand
