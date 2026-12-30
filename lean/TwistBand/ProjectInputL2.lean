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
theorem coeff_bound_two {D : ℝ} (hr : 0 < r) (ha : Joint.Field α r D A)
    (ht : ‖t-(α:ℂ)‖ ≤ D) (hv : |v| ≤ r) (hb : 0 ≤ b)
    (h : rowBound 2 (sectionAt A t) r b) :
    (∀ n, ‖atHeight v (coeffs A) n t‖ ≤ b) ∧
      ∀ J : Finset ℤ, ∑ n ∈ J, ‖atHeight v (coeffs A) n t‖^2 ≤ b^2 := by
  have han : AnalyticOnNhd ℂ (sectionAt A t) (strip r) := by
    intro z hz
    let slice : ℂ → ComplexPlane := fun w => (w, t)
    have hzt : AnalyticAt ℂ (Function.uncurry A) (slice z) :=
      ha.analytic (z, t) ⟨hz, ht⟩
    have hpair : AnalyticAt ℂ slice z := by
      unfold slice
      first
      | fun_prop
      | exact analyticAt_id.prodMk analyticAt_const
      | exact analyticAt_id.prod analyticAt_const
    change AnalyticAt ℂ (Function.uncurry A ∘ slice) z
    apply AnalyticAt.comp
    · exact hzt
    · exact hpair
  have hs : HasSum (fun n : ℤ => ‖atHeight v (coeffs A) n t‖ ^ 2)
      (rowPower 2 (sectionAt A t) v) := by
    simpa only [input_weight hr ha ht hv] using complex_parseval han hv
  have hfin (J : Finset ℤ) :
      ∑ n ∈ J, ‖atHeight v (coeffs A) n t‖ ^ 2 ≤ b ^ 2 := by
    apply le_trans _ (h v hv)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum J (fun n _ => sq_nonneg _)
  refine ⟨?_, hfin⟩
  intro n
  have hn := hfin {n}
  rw [Finset.sum_singleton] at hn
  exact (sq_le_sq₀ (norm_nonneg _) hb).mp hn

end Projected

end TwistBand
