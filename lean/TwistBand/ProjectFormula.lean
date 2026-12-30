-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem division_formula (h : DivisionData A H I α d η K Q) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hm : MeanZero (sectionAt A t)) (w : ℝ) (y : ℂ) :
    out w (K*Q) H (y+t) t - out w (K*Q) H y t =
      Poisson.project w (K*Q) (sectionAt A t) y - values w (K*Q) I y := by
  have ht' : t ∈ Metric.closedBall (α : ℂ) d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ht
  have hrow : row (sectionAt A t) 0 = fun x : ℝ => A x t := by
    funext x
    simp [row, sectionAt]
  have hc (n : ℤ) : coefficient (row (sectionAt A t) 0) n = coeffs A n t := by
    rw [hrow]
    rfl
  have hz : coeffs A 0 t = 0 := by
    change (∫ x in (0 : ℝ)..period, A x t) = 0 at hm
    simp only [coeffs, coefficient, wave, Int.cast_zero, neg_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      hm, zero_div]
  have hp : Poisson.project w (K*Q) (sectionAt A t) y =
      ∑ n ∈ support (K*Q), factor w (K*Q) n * coeffs A n t * wave n y := by
    simp only [Poisson.project, hc, factor, support]
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro n hn hne
    have hn0 : n = 0 := by
      by_contra hne0
      exact hne (Finset.mem_erase.mpr ⟨hne0, hn⟩)
    subst n
    rw [hz, mul_zero, zero_mul]
  rw [hp]
  unfold out values polynomial
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hw : wave n (y+t) = wave n y * wave n t := by
    unfold wave
    rw [mul_add, Complex.exp_add]
  calc
    _ = factor w (K*Q) n * (Disk.delta n t * H n t) * wave n y := by
      rw [hw, Disk.delta]
      ring
    _ = _ := by
      rw [(h.modes n hn).eqn t ht']
      ring

end Projected

end TwistBand
