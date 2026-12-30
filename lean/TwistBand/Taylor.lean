-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Motion

def hessian (F : Plane → Plane) (p : Plane) : Plane →L[ℝ] Plane →L[ℝ] Plane :=
  (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) p

def uniformTaylor (F : Plane → Plane) (U K : Set Plane) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ p ∈ K,
    ‖hessian F p‖ ≤ C ∧ ∀ w : Plane, ‖w‖ ≤ r →
      p+w ∈ U ∧
      ‖F (p+w) - F p - fderiv ℝ F p w - hessian F p w w‖ ≤ C * ‖w‖^3

def linearShear (F : Plane → Plane) (γ V : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ y x z : ℝ, inv γ V (y+α) (fderiv ℝ F (point γ V y) (frame γ V y x z)) =
    (x + twistB F γ V α y * z,z)

def quadTerm (F : Plane → Plane) (γ V : ℝ → ℝ) (α y : ℝ) :=
  inv γ V (y+α) (hessian F (point γ V y) (frame γ V y 1 0) (frame γ V y 1 0))

def compactQuad (F : Plane → Plane) (U : Set Plane) (γ V : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y ∈ Icc (0 : ℝ) period,
    ‖quadTerm F γ V α y‖ ≤ C ∧ ∀ x z : ℝ, |x| + |z| ≤ r →
    point γ V y + frame γ V y x z ∈ U ∧
    ‖rem F γ V α y x z - x^2 • quadTerm F γ V α y‖ ≤ C * (|x|^3 + |x*z| + z^2)

def frameBounds (γ V : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ y, ‖frame γ V y 1 0‖ ≤ A ∧ ‖frame γ V y 0 1‖ ≤ A ∧
    ∀ w : Plane, ‖inv γ V y w‖ ≤ A * ‖w‖

end Motion

end TwistBand
