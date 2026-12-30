-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem phase_from_length (f H : ℝ → ℝ) (hH : BoundedSlopes H) (hl : Lift H)
    (hm : ∀ x y : ℝ, x ≤ y → H (f y) - H (f x) = H y - H x) :
    ∃ α V, BaseConjugacy f α V := by
  obtain ⟨e, he, _, hbs, hls⟩ := slope_lift_homeomorph hH hl
  subst H
  have hshift (x : ℝ) : e (f x) = e x + (e (f 0) - e 0) := by
    rcases le_total 0 x with hx | hx
    · linarith only [hm 0 x hx]
    · linarith only [hm x 0 hx]
  refine ⟨e (f 0) - e 0, e.symm, hls, hbs, e.symm.surjective, ?_⟩
  intro y
  apply e.injective
  rw [hshift]
  simp only [e.apply_symm_apply]

private theorem tendsto_of_interval_ultrafilter (u : Ultrafilter ℕ)
    (v : ℕ → ℝ) (a b : ℝ) (hv : ∀ j, v j ∈ Icc a b) :
    ∃ z : ℝ, Tendsto v (u : Filter ℕ) (𝓝 z) := by
  have hc : IsCompact (Icc a b) := isCompact_Icc
  have hmem : Icc a b ∈ Filter.map v (u : Filter ℕ) := by
    change ∀ᶠ j in (u : Filter ℕ), v j ∈ Icc a b
    exact Eventually.of_forall hv
  rw [isCompact_iff_ultrafilter_le_nhds] at hc
  obtain ⟨z, _, hz⟩ := @hc (Ultrafilter.map v u) (by
    first
    | exact hmem
    | exact le_principal_iff.mpr hmem)
  exact ⟨z, hz⟩

theorem rotation_of_thin_limits (f : ℝ → ℝ) (H : ℕ → ℝ → ℝ) (m M : ℝ)
    (hm : 0 < m) (hM : 0 < M)
    (hn : ∀ j, H j 0 = 0) (hl : ∀ j, Lift (H j))
    (hb : ∀ j x y, x ≤ y → m * (y-x) ≤ H j y - H j x ∧ H j y - H j x ≤ M * (y-x))
    (he : ∀ x y, x ≤ y → Tendsto
      (fun j => H j (f y) - H j (f x) - (H j y - H j x)) atTop (𝓝 0)) :
    ∃ α V, BaseConjugacy f α V := by
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := by
    apply Ultrafilter.of_le
  have hex (x : ℝ) :
      ∃ z : ℝ, Tendsto (fun j => H j x) (u : Filter ℕ) (𝓝 z) := by
    rcases le_total 0 x with hx | hx
    · refine tendsto_of_interval_ultrafilter u (fun j => H j x)
        (m * x) (M * x) ?_
      intro j
      simpa only [mem_Icc, hn j, sub_zero] using hb j 0 x hx
    · refine tendsto_of_interval_ultrafilter u (fun j => H j x)
        (M * x) (m * x) ?_
      intro j
      obtain ⟨h₁, h₂⟩ := hb j x 0 hx
      rw [hn j] at h₁ h₂
      constructor <;> linarith only [h₁, h₂]
  choose G hG using hex
  apply phase_from_length f G
  · refine ⟨m, M, hm, hM, ?_⟩
    intro x y hxy
    have hd := (hG y).sub (hG x)
    constructor
    · exact ge_of_tendsto hd
        (Eventually.of_forall fun j => (hb j x y hxy).1)
    · exact le_of_tendsto hd
        (Eventually.of_forall fun j => (hb j x y hxy).2)
  · intro x
    have hadd : Tendsto (fun j => H j x + period) (u : Filter ℕ)
        (𝓝 (G x + period)) :=
      (hG x).add tendsto_const_nhds
    apply tendsto_nhds_unique (hG (x + period))
    exact hadd.congr' (Eventually.of_forall fun j => (hl j x).symm)
  · intro x y hxy
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique
      (((hG (f y)).sub (hG (f x))).sub ((hG y).sub (hG x)))
      ((he x y hxy).mono_left hu)

end TwistBand
