-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartMoves
public import TwistBand.StartChanges
public import TwistBand.StageInitial

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma eventually_tiny (f : ℝ → ℝ) (hf : Continuous f)
    (hz : f 0 = 0) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ b := by
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hz] at ht
  have h : ∀ᶠ y in 𝓝 (0 : ℝ), y < b := Iio_mem_nhds hb
  exact (ht.eventually h).mono fun _ hx => hx.le

theorem choose_error (hM : 1 ≤ M) (hB : 1 ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ B*e ≤ 1/64 ∧
      (1+(2*(cost M B)^2+cost M B)) * e ≤ ε/2 ∧
      (1+(3*(cost M B)^4+(cost M B)^3+3*(cost M B)^2))*Real.sqrt e ≤ ε := by
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  have h₁ := eventually_tiny (fun e : ℝ => B*e)
    (continuous_const.mul continuous_id) (by simp)
    (show (0 : ℝ) < 1/64 by norm_num)
  have h₂ := eventually_tiny
    (fun e : ℝ => (1+(2*(cost M B)^2+cost M B)) * e)
    (continuous_const.mul continuous_id) (by simp)
    (show 0 < ε/2 by positivity)
  have h₃ := eventually_tiny
    (fun e : ℝ =>
      (1+(3*(cost M B)^4+(cost M B)^3+3*(cost M B)^2))*Real.sqrt e)
    (continuous_const.mul Real.continuous_sqrt) (by simp) he
  exact (hpos.and (h₁.and (h₂.and h₃))).exists

end Origin

end TwistBand
