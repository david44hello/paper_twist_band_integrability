-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem local_shift (hP : 2 ≤ P) (he : 0 < e) (hM : 1 ≤ point M P)
    (hnum : (q:ℝ)*radius P ≤ 1) :
    let b := radius P
    let J := point M P
    let ε := e*P^6
    let v := b^2*(J*ε)
    let u := (q:ℝ)*v
    u ≤ step M P*b*ε ∧ 2*(v+u/b*disk P) ≤ step M P*b^2*ε := by
  intro b J ε v u
  have hP0 : 0 < P := by linarith only [hP]
  have hb : 0 < b := by
    change 0 < (P⁻¹)^2
    positivity
  have hJ : 0 < J := lt_of_lt_of_le zero_lt_one hM
  have hε : 0 < ε := by
    change 0 < e*P^6
    positivity
  have hv : 0 ≤ v := by
    change 0 ≤ b^2*(J*ε)
    positivity
  have hprod : 0 ≤ b*(J*ε) := by positivity
  have hqb : (q:ℝ)*b ≤ 1 := hnum
  have hu : u ≤ b*(J*ε) := by
    calc
      u = ((q:ℝ)*b)*(b*(J*ε)) := by
        dsimp only [u, v]
        ring
      _ ≤ 1*(b*(J*ε)) := mul_le_mul_of_nonneg_right hqb hprod
      _ = b*(J*ε) := one_mul _
  have hdiv : u/b ≤ J*ε := by
    apply (div_le_iff₀ hb).2
    rw [mul_comm (J*ε)]
    exact hu
  have hdisk : 0 ≤ disk P := by
    change 0 ≤ b^2/64
    positivity
  have hshift : u/b*disk P ≤ v/64 := by
    calc
      u/b*disk P ≤ J*ε*disk P :=
        mul_le_mul_of_nonneg_right hdiv hdisk
      _ = v/64 := by
        change J*ε*(b^2/64) = b^2*(J*ε)/64
        ring
  constructor
  · change u ≤ 8*J*b*ε
    linarith only [hu, hprod]
  · calc
      2*(v+u/b*disk P) ≤ 8*v := by
        linarith only [hv, hshift]
      _ = step M P*b^2*ε := by
        change 8*(b^2*(J*ε)) = 8*J*b^2*ε
        ring

end Tilt.Price

end TwistBand
