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
theorem polynomial_diff {N : ℕ} {w v : ℝ} {H : Modes} {G : Fn}
    (hc : coefficient (row G 0) 0 = 0)
    (hi : ∀ a : ℤ → ℂ, ∀ z : ℂ, polynomial N a (-z) = polynomial N (fun n => a (-n)) z)
    (hw : 0 < w) (t : ℂ) :
    (Joint.sectionAt (reflection (out w N H)) t - Poisson.project w N G) =
      polynomial N (fun n => factor w N n * (H (-n) t - coefficient (row G 0) n)) := by
  have heven (n : ℤ) : factor w N (-n) = factor w N n := by
    unfold factor
    rw [(Poisson.truncation hw N n).2.2.1]
  funext z
  have hproj : Poisson.project w N G z =
      polynomial N (fun n => factor w N n * coefficient (row G 0) n) z := by
    unfold Poisson.project polynomial support factor
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro n hn hne
    have hn0 : n = 0 := by
      by_contra h
      exact hne (Finset.mem_erase.mpr ⟨h, hn⟩)
    subst n
    simp only [hc, mul_zero, zero_mul]
  change polynomial N (fun n => factor w N n * H n t) (-z) -
    Poisson.project w N G z = _
  rw [hi, hproj]
  unfold polynomial
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp only [heven, mul_sub, sub_mul]

end Testing

end TwistBand
