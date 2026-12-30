-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem polynomial_mean (a : ℤ → ℂ) (N : ℕ) :
    MeanZero (polynomial N a) := by
  let c : ℤ → ℂ := fun n => if n = 0 then 0 else a n
  have hc : c 0 = 0 := by simp [c]
  have he : polynomial N c = polynomial N a := by
    funext z
    unfold polynomial
    refine Finset.sum_congr rfl ?_
    intro n hn
    unfold support at hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    simp only [c, if_neg hn0]
  rw [← he]
  have h := coefficient_wave_sum (support N) c 0 0 (fun _ => hc)
  rw [hc] at h
  unfold coefficient at h
  have hp : 0 < period := by
    unfold period
    positivity
  have hp' : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne'
  simpa [MeanZero, polynomial, wave] using (div_eq_iff hp').mp h

end Projected

end TwistBand
