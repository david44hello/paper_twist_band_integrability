-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tangents
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

theorem tangent_closed {F : Plane → Plane} {γ : ℝ → ℝ} {U : Set Plane}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ) (m M : ℝ) :
    IsClosed {p : Plane | trapped F γ m M p.1 p.2} := by
  have hgraph : Continuous (onGraph γ) := continuous_id.prodMk hg.1
  have hF : Continuous (F ∘ onGraph γ) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (h.analytic (onGraph γ x) (hu x)).continuousAt.comp
      hgraph.continuousAt
  have hs : Continuous (successor F γ) := hF.fst
  have hd : Continuous ((fderiv ℝ F) ∘ onGraph γ) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (h.analytic (onGraph γ x) (hu x)).fderiv.continuousAt.comp
      hgraph.continuousAt
  have hl : ∀ n : ℕ, Continuous (fun p : Plane => linearized F γ p.1 p.2 n) := by
    intro n
    induction n with
    | zero =>
      simp only [linearized]
      exact continuous_const.prodMk continuous_snd
    | succ n ih =>
      have horb : Continuous (fun p : Plane => (successor F γ)^[n] p.1) :=
        (hs.iterate n).comp continuous_fst
      simp only [linearized]
      exact (hd.comp horb).clm_apply ih
  have heq : {p : Plane | trapped F γ m M p.1 p.2} =
      ⋂ n : ℕ, (fun p : Plane => (linearized F γ p.1 p.2 n).1) ⁻¹' Icc m M := by
    ext p
    simp only [mem_setOf_eq, trapped, mem_iInter, mem_preimage]
  rw [heq]
  exact isClosed_iInter fun n => isClosed_Icc.preimage (hl n).fst

theorem unique_trapped_continuous {F : Plane → Plane} {γ g : ℝ → ℝ} {m M K : ℝ}
    (hc : IsClosed {p : Plane | trapped F γ m M p.1 p.2})
    (hb : ∀ x, |g x| ≤ K) (ht : ∀ x, trapped F γ m M x (g x))
    (hu : ∀ x r s, trapped F γ m M x r → trapped F γ m M x s → r = s) :
    Continuous g := by
  rw [continuous_iff_isClosed]
  intro s hs
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨u, hmem, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  have hbounded : ∀ n : ℕ, (g ∘ u) n ∈ Icc (-K) K :=
    fun n => abs_le.mp (hb (u n))
  obtain ⟨r, _, φ, hφ, hr⟩ := isCompact_Icc.tendsto_subseq hbounded
  have hrs : r ∈ s :=
    hs.mem_of_tendsto hr (Eventually.of_forall fun n => hmem (φ n))
  have hpair : Tendsto (fun n => (u (φ n), g (u (φ n)))) atTop (𝓝 (a, r)) :=
    (hlim.comp hφ.tendsto_atTop).prodMk_nhds hr
  have htr : trapped F γ m M a r :=
    hc.mem_of_tendsto hpair (Eventually.of_forall fun n => ht (u (φ n)))
  change g a ∈ s
  rw [hu a (g a) r (ht a) htr]
  exact hrs

end TwistBand
