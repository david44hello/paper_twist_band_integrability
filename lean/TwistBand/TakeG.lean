-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchAlgebra
public import TwistBand.Charges
public import TwistBand.SlabUpdate
public import TwistBand.MoveMultiply

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

private lemma takeG_strip (hr : r ≤ r') : strip r ⊆ strip r' := by
  intro z hz
  change |z.im| ≤ r at hz
  exact hz.trans hr

private lemma takeG_analytic {f : Fn}
    (hf : AnalyticOnNhd ℂ f (strip r')) (hr : r ≤ r') :
    AnalyticOnNhd ℂ f (strip r) := by
  exact hf.mono (takeG_strip hr)

private lemma takeG_rows {f : Fn}
    (hf : rowBound 2 f r' b) (hr : r ≤ r') (hb : b = u) :
    rowBound 2 f r u := by
  subst u
  intro y hy
  exact hf y (hy.trans hr)

private lemma takeG_sup {f : Fn}
    (hf : supBound f r' M) (hr : r ≤ r') :
    supBound f r M := by
  intro y hy
  exact hf y (takeG_strip hr hy)

private lemma takeG_bound {p : Phase.Step}
    (h : Slab.Data p Ω r a s e M k) :
    0 < r ∧ 0 ≤ Charges.flux M k*s^2*e ∧
      rowBound 2 (p.A + p.a * p.D) r (Charges.flux M k*s^2*e) := by
  cases h
  try casesm* _ ∧ _
  have hr : 0 < r := by linarith
  have hM : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hk : 0 ≤ k := by linarith
  have he : 0 ≤ e := by linarith
  refine ⟨hr, ?_, ?_⟩
  · unfold Charges.flux
    positivity
  · rw [show Charges.flux M k*s^2*e =
        2*(s^2*e + M*(k*s^2*e)) by
          unfold Charges.flux
          ring]
    refine row_flux (f := p.A) (g := p.a) (h := p.D)
      (b := s^2*e) (u := k*s^2*e)
      hr hM (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
    · apply takeG_analytic
      · assumption
      · linarith
    · apply takeG_analytic
      · assumption
      · linarith
    · apply takeG_analytic
      · assumption
      · linarith
    · apply takeG_rows
      · assumption
      · linarith
      · ring
    · apply takeG_sup
      · assumption
      · linarith
    · apply takeG_rows
      · assumption
      · linarith
      · ring

theorem sample_G (h : Slab.Data (phaseAt L V A R w t) Ω r a s e M k)
    (hr : r < r') :
    rowBound 2 (sectionAt (cut r' (fluxAt L V A w)) t) r (Charges.flux M k*s^2*e) := by
  obtain ⟨hr0, hb, hrows⟩ := takeG_bound h
  rw [(phase_excess L V A R w t).2] at hrows
  refine transfer_rows (g := sectionAt (fluxAt L V A w) t)
    ?_ hb le_rfl hrows
  intro y hy
  have hy' : y ∈ strip r' := takeG_strip hr.le hy
  have hr' : 0 < r' := hr0.trans hr
  change |y.im| ≤ r at hy
  have hylt : |y.im| < r' := lt_of_le_of_lt hy hr
  apply localize_eq <;> first | assumption | linarith

end Joint

end TwistBand
