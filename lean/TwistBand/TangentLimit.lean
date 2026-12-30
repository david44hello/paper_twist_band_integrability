-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tangents
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

private theorem orbit_quotient_mem {f : ℝ → ℝ} {m M : ℝ}
    (ho : orbitBounds f m M) (n : ℕ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    a⁻¹ * (f^[n] (x + a) - f^[n] x) ∈ Icc m M := by
  rw [mul_comm, ← div_eq_mul_inv]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨hlo, hhi⟩ := ho n (x + a) x (by linarith)
    constructor
    · apply (le_div_iff_of_neg hneg).2
      linarith
    · apply (div_le_iff_of_neg hneg).2
      linarith
  · obtain ⟨hlo, hhi⟩ := ho n x (x + a) (by linarith)
    rw [add_sub_cancel_left] at hlo hhi
    exact ⟨(le_div_iff₀ hpos).2 hlo, (div_le_iff₀ hpos).2 hhi⟩

private theorem secant_limit {F : Plane → Plane} {L : Plane →L[ℝ] Plane}
    {p v : Plane} {z : ℕ → Plane} {t : ℕ → ℝ}
    (hF : HasFDerivAt F L p)
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (hv : Tendsto (fun i => (t i)⁻¹ • (z i - p)) atTop (𝓝 v)) :
    Tendsto (fun i => (t i)⁻¹ • (F (z i) - F p)) atTop (𝓝 (L v)) := by
  have hne : ∀ᶠ i in atTop, t i ≠ 0 :=
    (tendsto_nhdsWithin_iff.mp ht).2
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    ht.mono_right nhdsWithin_le_nhds
  have hz : Tendsto z atTop (𝓝 p) := by
    have hz' : Tendsto (fun i => t i • ((t i)⁻¹ • (z i - p)) + p)
        atTop (𝓝 ((0 : ℝ) • v + p)) :=
      (ht0.smul hv).add tendsto_const_nhds
    rw [zero_smul, zero_add] at hz'
    apply hz'.congr'
    filter_upwards [hne] with i hi
    simp [smul_smul, hi]
  have hlin : Tendsto (fun i => L ((t i)⁻¹ • (z i - p)))
      atTop (𝓝 (L v)) :=
    (L.continuous.tendsto v).comp hv
  have herr : Tendsto
      (fun i => (t i)⁻¹ • (F (z i) - F p) - L ((t i)⁻¹ • (z i - p)))
      atTop (𝓝 (0 : Plane)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hB : 0 < ‖v‖ + 1 := by positivity
    have hsmall := (hasFDerivAt_iff_isLittleO.mp hF).def (div_pos hε hB)
    have hb : ∀ᶠ i in atTop, ‖(t i)⁻¹ • (z i - p)‖ < ‖v‖ + 1 :=
      hv.norm.eventually (Iio_mem_nhds (show ‖v‖ < ‖v‖ + 1 by linarith))
    filter_upwards [hz.eventually hsmall, hb] with i hi hbound
    rw [dist_zero_right, map_smul, ← smul_sub, norm_smul]
    calc
      _ ≤ ‖(t i)⁻¹‖ * (ε / (‖v‖ + 1) * ‖z i - p‖) :=
        mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = ε / (‖v‖ + 1) * ‖(t i)⁻¹ • (z i - p)‖ := by
        rw [norm_smul, mul_left_comm]
      _ < ε / (‖v‖ + 1) * (‖v‖ + 1) :=
        mul_lt_mul_of_pos_left hbound (div_pos hε hB)
      _ = ε := div_mul_cancel₀ _ hB.ne'
  simpa only [zero_add, sub_add_cancel] using herr.add hlin

theorem cluster_trapped {F : Plane → Plane} {γ : ℝ → ℝ} {U : Set Plane} {m M : ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (ho : orbitBounds (successor F γ) m M)
    (x r : ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] 0))
    (hs : Tendsto (fun i => slopes γ x (t i)) atTop (𝓝 r)) :
    trapped F γ m M x r := by
  have hne : ∀ᶠ i in atTop, t i ≠ 0 :=
    (tendsto_nhdsWithin_iff.mp ht).2
  have hgraph (y : ℝ) : F (onGraph γ y) = onGraph γ (successor F γ y) := by
    apply Prod.ext
    · rfl
    · exact hg.2.2 y
  have hsec (n : ℕ) : Tendsto
      (fun i => (t i)⁻¹ •
        (onGraph γ ((successor F γ)^[n] (x + t i)) -
          onGraph γ ((successor F γ)^[n] x)))
      atTop (𝓝 (linearized F γ x r n)) := by
    induction n with
    | zero =>
      have hbase : Tendsto (fun i => ((1 : ℝ), slopes γ x (t i)))
          atTop (𝓝 ((1 : ℝ), r)) :=
        tendsto_const_nhds.prodMk_nhds hs
      rw [linearized]
      apply hbase.congr'
      filter_upwards [hne] with i hi
      apply Prod.ext
      · change (1 : ℝ) = (t i)⁻¹ * (x + t i - x)
        rw [add_sub_cancel_left, inv_mul_cancel₀ hi]
      · change (γ (x + t i) - γ x) / t i =
          (t i)⁻¹ * (γ (x + t i) - γ x)
        rw [div_eq_mul_inv, mul_comm]
    | succ n ih =>
      have hd : DifferentiableAt ℝ F (onGraph γ ((successor F γ)^[n] x)) :=
        (h.analytic _ (hu ((successor F γ)^[n] x))).differentiableAt
      have hstep := secant_limit hd.hasFDerivAt ht ih
      simpa only [linearized, Function.iterate_succ_apply', hgraph] using hstep
  intro n
  have hfst := (continuous_fst.tendsto (linearized F γ x r n)).comp (hsec n)
  apply isClosed_Icc.mem_of_tendsto hfst
  filter_upwards [hne] with i hi
  exact orbit_quotient_mem ho n x hi

end TwistBand
