-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSample
public import TwistBand.TiltScalar
public import TwistBand.TiltMany

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Testing Disk Division Spectral
variable {q N : ℕ} {i : ℤ} {a r τ b x v : ℝ} {H X Y E : Trial}

theorem estimated_columns
    (hq : 0 < q) (hq' : q ≤ N) (hat : a = center q i) (hr : 0 < r)
    (ht : 0 < τ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hv : |v| ≤ r)
    (hX : Joint.Field a r τ X) (hY : Joint.Field a r τ Y)
    (hx0 : rowBound 2 (sectionAt X a) r x)
    (hy : ∀ t : ℂ, ‖t-(a:ℂ)‖ ≤ τ → rowBound 1 (sectionAt Y t) r b)
    (he : ∀ n : ℤ, Equations a n 0 (coeffs H n) (fun _ => 0) (coeffs X n) (coeffs Y n) (coeffs E n)) :
    ∃ z : ℤ → ℂ, (∑ n ∈ Projected.support N, ‖z n‖^2 ≤ x^2) ∧
      ∑ n ∈ Projected.support N,
        ‖coefficient (row (sectionAt H a) 0) n * weightAt v n - z n‖^2 ≤ (rowCharge N τ b)^2 := by
  have h0 : ‖(a:ℂ)-(a:ℂ)‖ ≤ τ := by simpa using ht.le
  refine ⟨fun n => atHeight v (coeffs X) n a,
    (coeff_bound_two hr hX h0 hv hx hx0).2 (Projected.support N),
    column_total (b:=8*N*b+b/(τ/2)) (by positivity) ?_⟩
  intro n hn
  have hne := (Finset.mem_erase.mp hn).1
  have hjet : Equations a n 0 (atHeight v (coeffs H) n) (fun _ => 0)
      (atHeight v (coeffs X) n) (atHeight v (coeffs Y) n) (atHeight v (coeffs E) n) := by
    have hs := height_eqns (he n) (weightAt v n)
    simp only [zero_mul] at hs
    exact hs
  have hy' := differentiated_bound (η:=τ/2) (Q:=1) (by decide) (by positivity) hr
    (by simpa using half_lt_self ht) hY hv hy n
  simp only [Nat.cast_one,one_pow,div_one] at hy'
  have hval := jet_value hat hq hne hb (by positivity : 0 ≤ b/(τ/2)) hjet
    (coeff_bound_one hr hY h0 hv (hy _ h0) n) hy'
  have hz : row (sectionAt H a) 0 = fun y : ℝ => H y a := by funext y; simp [row,sectionAt]
  simp only [hz]
  exact hval.trans (by gcongr)

end Tilt

end TwistBand
