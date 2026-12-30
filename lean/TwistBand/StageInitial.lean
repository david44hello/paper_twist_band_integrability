-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Loop
public import TwistBand.CutoffLiftLaws
public import TwistBand.TwoDivisions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
theorem choose_initial {L : ComplexPlane → ℂ} {u : ℝ → ℝ} {α δ M C eps0 : ℝ} {B : ℕ}
    (h : Smoothing L u α) (hd : 0 < δ) (hm : 1 ≤ M) (he : 0 < eps0)
    (hscale : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ InversionScale α s C B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ M⁻¹ ∧ s ≤ 1 ∧ InversionScale α s C B ∧
      ∃ V X Y, Fixed.Pair L α s s eps0 V X Y ∧ Fixed.near u s (δ/2) V := by
  obtain ⟨b, K, _, hK, hsmooth⟩ := h
  let ε := min eps0 (δ / 2)
  have hd2 : 0 < δ / 2 := half_pos hd
  have hε : 0 < ε := lt_min he hd2
  have hε0 : ε ≤ eps0 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := min_le_right _ _
  have hev : {s : ℝ | ∃ V X Y, SmoothAt L u α b K ε s V X Y} ∈
      𝓝[>] (0 : ℝ) := hsmooth ε hε
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  obtain ⟨s, hs, hsmall, hinv⟩ :=
    hscale (min r (min M⁻¹ (min 1 ((δ / 2) / K))))
      (lt_min hr (lt_min (inv_pos.mpr hM) (lt_min zero_lt_one (div_pos hd2 hK))))
  simp only [lt_min_iff] at hsmall
  obtain ⟨hsr, hsM, hs1, hsK⟩ := hsmall
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs] using hsr
  obtain ⟨V, X, Y, hS⟩ := hrsub ⟨hsball, hs⟩
  have hKs : K * s ≤ δ / 2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hK).mp hsK).le
  have hlaws := cutoff_lift_laws hS.cutoff
  have hlift : Fixed.LiftOn s V :=
    ⟨fun z _ => hlaws.1 z (Set.mem_univ z),
      hlaws.2.1, fun z _ => hS.cutoff.1 z⟩
  refine ⟨s, hs, hsM.le, hs1.le, hinv, V, X, Y, ?_, ?_⟩
  · refine ⟨hlift, hS.flux, hS.remainder, hS.means.2, hS.identity, ?_, ?_⟩
    · intro v hv
      refine (hS.errors v hv).1.trans ?_
      rw [mul_comm ε (s ^ 2)]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg s) hε.le)
        (mul_le_mul_of_nonneg_left hε0 (sq_nonneg s)) 2
    · intro v hv
      rw [pow_one]
      refine (hS.errors v hv).2.trans ?_
      rw [mul_comm ε (s ^ 3)]
      exact mul_le_mul_of_nonneg_left hε0 (pow_nonneg hs.le 3)
  · intro z hz
    obtain ⟨hval, hder⟩ := hS.approx z hz
    exact ⟨hval.trans hKs, hder.trans hεδ⟩

end TwistBand
