-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges
public import TwistBand.TiltSample

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
namespace Price
open Joint

def radius (P : ℝ) := (P⁻¹)^2
def disk (P : ℝ) := radius P ^2/64
def point (M P : ℝ) := Node.node_constant M 2 (10000*P^2)
def step (M P : ℝ) := 8*point M P
def phase (M P : ℝ) := 100*M^4*(step M P)^2
def second (M P : ℝ) := Charges.square (phase M P)*P^8
def third (M P : ℝ) := Charges.cubic (phase M P)*P^6
def flux (M P : ℝ) := Charges.flux M (step M P)*P^2

def one (p : ℕ) (M P : ℝ) := P^p*(1+third M P)
def mid (M h : ℝ) := (h+M^2*h)*M
def grid (P y : ℝ) := (2*P+1)*(8*P*y+128*P^4*y)
def compare (M P h : ℝ) :=
  M*(2*(2*(second M P+grid P (third M P+h))+3*(2*(2*(h+flux M P)))))

def two (p : ℕ) (M P : ℝ) :=
  let h := one p M P
  P^p*(mid M h + compare M P h)

def error (M P h u : ℝ) :=
  2*(h+2*M*u+P*u+4*(M*P)*u^2+8*(M^3*P)*u^2)

def total (p : ℕ) (M P : ℝ) :=
  let J := point M P
  let k := step M P
  let h := one p M P
  let u := two p M P
  1+(J^2+32*J+16*k)*P^6+2*P*u+2*M*P*u+error M P h u

/-- Polynomial growth with no free multiplicative constant, since P ≥ 2. -/
def controlled (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ P : ℝ, 2 ≤ P → 0 ≤ f P ∧ f P ≤ P^n

end Price
end Tilt

end TwistBand
