-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem regularize_all {α d η : ℝ} {K Q : ℕ} (h : Scale α Q) (hk : K ≤ Q)
    (hd : d ≤ width Q) (hη : 0 < η) (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    (B : ℤ → ℂ → ℂ) (ha : ∀ n ∈ J, AnalyticOnNhd ℂ (B n) (Metric.closedBall (α:ℂ) (d+η/(Q:ℝ)^2))) :
    ∃ H : ℤ → ℂ → ℂ, ∃ I : ℤ → ℂ, ∀ n ∈ J, Mode α d η Q n (B n) (H n) (I n) := by
  classical
  have hex : ∀ n ∈ J, ∃ H I, Mode α d η Q n (B n) H I := by
    intro n hn
    exact regularize h hk hd hη (hr n hn) (ha n hn)
  choose H I hmode using hex
  refine ⟨fun n => if hn : n ∈ J then H n hn else 0,
    fun n => if hn : n ∈ J then I n hn else 0, ?_⟩
  intro n hn
  simp only [dif_pos hn]
  exact hmode n hn

end Disk

end TwistBand
