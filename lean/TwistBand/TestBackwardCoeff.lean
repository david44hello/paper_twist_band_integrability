-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma test_coefficient_add {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coefficient (fun x => f x + g x) n =
      coefficient f n + coefficient g n := by
  have hw : Continuous (fun x : ℝ => wave (-(n : ℝ)) (x : ℂ)) := by
    unfold wave
    fun_prop
  have hfi : IntervalIntegrable
      (fun x : ℝ => f x * wave (-(n : ℝ)) x) volume 0 period :=
    (hf.mul hw).intervalIntegrable _ _
  have hgi : IntervalIntegrable
      (fun x : ℝ => g x * wave (-(n : ℝ)) x) volume 0 period :=
    (hg.mul hw).intervalIntegrable _ _
  unfold coefficient
  simp only [add_mul]
  rw [intervalIntegral.integral_add hfi hgi, add_div]

private lemma test_continuous_line {f : Fn} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (strip r))
    (u : ℝ → ℂ) (hu : Continuous u)
    (hm : ∀ x, u x ∈ strip r) :
    Continuous (fun x => f (u x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hf (u x) (hm x)).continuousAt.comp (hu.continuousAt (x := x))

theorem fourier_relation {G X R Y E : Trial} {r : ℝ}
    (ht : |t.im| ≤ r)
    (hg : AnalyticOnNhd ℂ (Joint.sectionAt G t) (strip r))
    (hp : Function.Periodic (Joint.sectionAt G t) (period:ℂ))
    (hx : AnalyticOnNhd ℂ (Joint.sectionAt X t) (strip r))
    (hxp : Function.Periodic (Joint.sectionAt X t) (period:ℂ))
    (hr : Continuous (fun y : ℝ => R y t)) (hy : Continuous (fun y : ℝ => Y y t))
    (he : ∀ y : ℝ, E y t = backward (Joint.sectionAt G t + Joint.sectionAt X t) t y + R y t + Y y t)
    (n : ℤ) :
    coeffs E n t = m n t * (coeffs G n t + coeffs X n t) + coeffs R n t + coeffs Y n t := by
  let F : Fn := Joint.sectionAt G t + Joint.sectionAt X t
  have hF : AnalyticOnNhd ℂ F (strip r) := by
    intro z hz
    exact (hg z hz).add (hx z hz)
  have hFp : Function.Periodic F (period : ℂ) := by
    intro z
    exact congrArg₂ (fun a b : ℂ => a + b) (hp z) (hxp z)
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ strip r := by
    intro y
    simpa [strip] using (abs_nonneg t.im).trans ht
  have hg0 : Continuous (fun y : ℝ => G y t) :=
    test_continuous_line hg Complex.ofReal Complex.continuous_ofReal hreal
  have hx0 : Continuous (fun y : ℝ => X y t) :=
    test_continuous_line hx Complex.ofReal Complex.continuous_ofReal hreal
  have hshift : Continuous (fun y : ℝ => F ((y : ℂ) - t)) := by
    apply test_continuous_line hF (fun y : ℝ => (y : ℂ) - t)
    · fun_prop
    · intro y
      simpa [strip] using ht
  have hb : Continuous (fun y : ℝ => backward F t y) :=
    (hg0.add hx0).sub hshift
  have hsum : coefficient (fun y : ℝ => F y) n =
      coeffs G n t + coeffs X n t := by
    unfold coeffs
    exact test_coefficient_add hg0 hx0 n
  have hback : coefficient (fun y : ℝ => backward F t y) n =
      m n t * (coeffs G n t + coeffs X n t) := by
    unfold m
    rw [Jet.backward_transform ht hF hFp, hsum]
  calc
    coeffs E n t =
        coefficient (fun y : ℝ => backward F t y + R y t + Y y t) n := by
      unfold coeffs
      exact congrArg (fun f : ℝ → ℂ => coefficient f n) (funext he)
    _ = coefficient (fun y : ℝ => backward F t y + R y t) n +
        coeffs Y n t :=
      test_coefficient_add (hb.add hr) hy n
    _ = coefficient (fun y : ℝ => backward F t y) n +
        coeffs R n t + coeffs Y n t :=
      congrArg (fun z : ℂ => z + coeffs Y n t)
        (test_coefficient_add hb hr n)
    _ = m n t * (coeffs G n t + coeffs X n t) +
        coeffs R n t + coeffs Y n t := by
      rw [hback]

end Testing

end TwistBand
