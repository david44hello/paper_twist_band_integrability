-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}

private theorem integrate_analytic {F : ℂ → Vec} {z : ℂ} (n : ℕ)
    (hf : ∀ i < n, AnalyticAt ℂ (fun y => F y i) z) :
    AnalyticAt ℂ (fun y => integrate (F y) n) z := by
  induction n with
  | zero =>
      simp only [integrate, Finset.range_zero, Finset.sum_empty]
      exact analyticAt_const
  | succ n ih =>
      simp only [integrate, Finset.sum_range_succ]
      exact (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))).add
        (hf n (Nat.lt_succ_self n))

private theorem primitive_analytic {B F : ℂ → Vec} {z : ℂ}
    (hbn : ∀ j < q, AnalyticAt ℂ (fun y => B y j) z)
    (hfn : ∀ j < q, AnalyticAt ℂ (fun y => F y j) z) :
    ∀ j < q, AnalyticAt ℂ (fun y => primitive (B y) (F y) j) z := by
  intro j hj
  have hi := integrate_analytic (F := F) (z := z) (j + 1)
    (fun i h => hfn i (lt_of_lt_of_le h (Nat.succ_le_of_lt hj)))
  exact hi.neg.sub (hbn j hj)

private theorem balance_analytic {a G : ℂ → Vec} {z : ℂ}
    (h0 : total q (fun j => (a z j)⁻¹) ≠ 0)
    (ha : ∀ j < q, a z j ≠ 0)
    (han : ∀ j < q, AnalyticAt ℂ (fun y => a y j) z)
    (hgn : ∀ j < q, AnalyticAt ℂ (fun y => G y j) z) :
    AnalyticAt ℂ (fun y => balance q (a y) (G y)) z := by
  have hnum := integrate_analytic
    (F := fun y j => G y j / a y j) (z := z) q
    (fun j hj => (hgn j hj).div (han j hj) (ha j hj))
  have hden := integrate_analytic
    (F := fun y j => (a y j)⁻¹) (z := z) q
    (fun j hj => (han j hj).inv (ha j hj))
  exact hnum.neg.div hden h0

theorem solve_analytic {a B F : ℂ → Vec} {z : ℂ}
    (h0 : total q (fun j => (a z j)⁻¹) ≠ 0) (ha : ∀ j < q, a z j ≠ 0)
    (han : ∀ j < q, AnalyticAt ℂ (fun y => a y j) z)
    (hbn : ∀ j < q, AnalyticAt ℂ (fun y => B y j) z)
    (hfn : ∀ j < q, AnalyticAt ℂ (fun y => F y j) z) :
    ∀ j, AnalyticAt ℂ (fun y => solve q (a y) (B y) (F y) j) z := by
  have hp := primitive_analytic (q := q) (B := B) (F := F) (z := z) hbn hfn
  have hb := balance_analytic (q := q) (a := a)
    (G := fun y => primitive (B y) (F y)) (z := z) h0 ha han hp
  intro j
  by_cases hj : j < q
  · simp only [solve, if_pos hj]
    exact ((hp j hj).add hb).div (han j hj) (ha j hj)
  · simp only [solve, if_neg hj]
    exact analyticAt_const

end Chain

end TwistBand
