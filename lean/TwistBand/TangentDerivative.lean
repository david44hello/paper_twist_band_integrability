-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tangents
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

private theorem slopes_mem_Icc {γ : ℝ → ℝ} {K : ℝ} (hl : lip γ K)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    slopes γ x h ∈ Icc (-K) K := by
  rw [Set.mem_Icc, ← abs_le, slopes, abs_div,
    div_le_iff₀ (abs_pos.mpr hh)]
  simpa only [add_sub_cancel_left] using hl (x + h) x

private theorem slopes_cluster_of_frequently {γ : ℝ → ℝ} {K : ℝ}
    (hl : lip γ K) (x : ℝ) {Q : ℝ → Prop}
    (hq : ∃ᶠ h : ℝ in 𝓝[≠] 0, Q h) :
    ∃ r ∈ Icc (-K) K, ∃ t : ℕ → ℝ,
      Tendsto t atTop (𝓝[≠] 0) ∧
      Tendsto (fun i => slopes γ x (t i)) atTop (𝓝 r) ∧
      ∀ i, Q (t i) := by
  have hne : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 :=
    self_mem_nhdsWithin
  have hex : ∀ n : ℕ, ∃ h : ℝ,
      (Q h ∧ h ≠ 0) ∧ dist h 0 < 1 / ((n : ℝ) + 1) := by
    intro n
    have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        dist h 0 < 1 / ((n : ℝ) + 1) := by
      exact mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℝ)
          (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ((hq.and_eventually hne).and_eventually hsmall).exists
  choose t ht using hex
  have htend : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Metric.tendsto_nhds.mpr ?_, Eventually.of_forall fun n => (ht n).1.2⟩
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
    exact lt_trans (ht n).2 hn
  have hb : ∀ n : ℕ, slopes γ x (t n) ∈ Icc (-K) K :=
    fun n => slopes_mem_Icc hl x (ht n).1.2
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨r, hr, t ∘ φ, htend.comp hφ.tendsto_atTop, hlim,
    fun n => (ht (φ n)).1.1⟩

theorem unique_cluster_derivative {γ : ℝ → ℝ} {K : ℝ} (hl : lip γ K)
    (x : ℝ) (P : ℝ → Prop)
    (hc : ∀ r : ℝ, ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) →
      Tendsto (fun i => slopes γ x (t i)) atTop (𝓝 r) → P r)
    (hu : ∀ r s, P r → P s → r = s) :
    HasDerivAt γ (deriv γ x) x ∧ |deriv γ x| ≤ K ∧ P (deriv γ x) := by
  have htrue : ∃ᶠ _h : ℝ in 𝓝[≠] 0, True :=
    (Eventually.of_forall fun _ => trivial).frequently
  obtain ⟨r, hr, t, ht, htr, _⟩ :=
    slopes_cluster_of_frequently hl x htrue
  have hPr : P r := hc r t ht htr
  have hconv : Tendsto (fun h => slopes γ x h) (𝓝[≠] 0) (𝓝 r) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    by_contra hbad
    have hfreq : ∃ᶠ h : ℝ in 𝓝[≠] 0,
        ¬ dist (slopes γ x h) r < ε := by
      simpa only [Filter.Frequently, not_not] using hbad
    obtain ⟨s, _, u, hu0, hus, hfar⟩ :=
      slopes_cluster_of_frequently hl x hfreq
    have hsr : s = r := hu s r (hc s u hu0 hus) hPr
    subst s
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hus ε hε).exists
    exact hfar n hn
  have hd : HasDerivAt γ r x := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [slopes, slope_def_field, add_sub_cancel_left, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hconv
  rw [hd.deriv]
  exact ⟨hd, abs_le.mpr hr, hPr⟩

end TwistBand
