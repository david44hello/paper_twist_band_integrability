-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GridSum
public import TwistBand.GridDist
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

theorem analytic_quotient {α d : ℝ} {K Q : ℕ} {n i : ℤ} {B : ℂ → ℂ}
    (hq : 0 < Q) (hk : K ≤ Q) (hd : d ≤ width Q) (hr : retained K Q n)
    (hc : |center n i-α| ≤ d) (ha : AnalyticOnNhd ℂ B (Metric.closedBall (α:ℂ) d)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.closedBall (α:ℂ) d) ∧
      H (center n i) = deriv B (center n i)/(Complex.I*n) ∧
      (∀ t : ℂ, t ≠ (center n i:ℂ) → H t = (B t-B (center n i))/delta n t) ∧
      (∀ t ∈ Metric.closedBall (α:ℂ) d, delta n t * H t = B t-B (center n i)) := by
  have hmem (j : ℤ) :
      (center n j : ℂ) ∈ Metric.closedBall (α : ℂ) d ↔
        |center n j - α| ≤ d := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hcenter := (hmem i).mpr hc
  obtain ⟨H, hH, hval, hformula⟩ :=
    remove_pole (i := i) B hr.1 (ha _ hcenter)
  have hne : ∀ t ∈ Metric.closedBall (α : ℂ) d,
      t ≠ (center n i : ℂ) → delta n t ≠ 0 := by
    intro t ht hti hz
    obtain ⟨j, rfl⟩ := (delta_zero_iff hr.1 t).mp hz
    have hj := (hmem j).mp ht
    have hji := (pole_control hq hk hd hr hc).2 j hj
    exact hti (by rw [hji])
  refine ⟨H, ?_, hval, hformula, ?_⟩
  · intro t ht
    by_cases heq : t = (center n i : ℂ)
    · subst t
      exact hH
    · have hdiff : Differentiable ℂ (delta n) := by
        unfold delta wave
        fun_prop
      have hdelta : AnalyticAt ℂ (delta n) t :=
        (hdiff.differentiableOn.analyticOnNhd isOpen_univ) t (Set.mem_univ t)
      have hnum : AnalyticAt ℂ (fun z => B z - B (center n i)) t :=
        (ha t ht).sub analyticAt_const
      have hquot : AnalyticAt ℂ
          (fun z => (B z - B (center n i)) / delta n z) t :=
        hnum.div hdelta (hne t ht heq)
      have havoid : ({(center n i : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 t :=
        isClosed_singleton.isOpen_compl.mem_nhds heq
      apply hquot.congr
      filter_upwards [havoid] with z hz
      exact (hformula z hz).symm
  · intro t ht
    by_cases heq : t = (center n i : ℂ)
    · subst t
      have hz : delta n (center n i) = 0 :=
        (delta_zero_iff hr.1 _).mpr ⟨i, rfl⟩
      rw [hz, zero_mul, sub_self]
    · rw [hformula t heq, mul_comm, div_mul_cancel₀ _ (hne t ht heq)]

end Disk

end TwistBand
