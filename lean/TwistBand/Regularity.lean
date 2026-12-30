-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Sobolev
public import TwistBand.TranslateFrames

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Motion

theorem graph_regularity_of_calculus
    (periodic : ∀ (α : ℝ), Irrational (α/period) → ∀ (φ : ℝ → ℝ),
      Continuous φ → Function.Periodic φ period →
      (∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |∑ j ∈ Finset.range n, φ (x+j*α)| ≤ C) →
      ∃ B : ℝ → ℝ, Continuous B ∧ Function.Periodic B period ∧ ∀ x, B (x+α) = B x - φ x)
    (estimate : ∀ {F : Plane → Plane} {U K : Set Plane}, IsOpen U → AnalyticOnNhd ℝ F U →
      IsCompact K → K ⊆ U → uniformTaylor F U K) : Lemma21 := by
  intro F U γ V α tw hu hg hi hv
  have hf := graph_successor_C1 tw hu hg hv
  have hl := (increasing_successor tw hu hg).2.1
  obtain ⟨hc,hper,hsum⟩ := log_deriv_data hf hl hv
  obtain ⟨B,hB,hbp,hb⟩ := periodic α hi _ hc hper hsum
  have hs := speed_of_transfer hv hi hf hB hbp hb
  have hpt : Continuous (point γ V) :=
    hs.1.continuous.prodMk (hg.1.comp hs.1.continuous)
  have ht : uniformTaylor F U (point γ V '' Icc 0 period) := by
    apply estimate tw.domain tw.analytic (isCompact_Icc.image hpt)
    rintro _ ⟨y,_,rfl⟩
    exact hu (V y)
  have hqc := compact_quadratic_of_taylor tw hu hg hv hs ht
  exact regular_of_quadratic tw hu hg hv hs (translate_quad tw hu hg hv.1 hqc)

end TwistBand
