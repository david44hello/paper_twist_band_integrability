-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders
public import TwistBand.JointClose
public import TwistBand.JointRestrict

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma run_inner_zero (x : ℝ) :
    Joint.inner x 0 = x / 64 := by
  unfold Joint.inner
  rw [pow_zero]
  ring

private lemma run_inner_floor {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x / 128 ≤ Joint.inner x j := by
  unfold Joint.inner
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [mul_add, mul_one]
  exact le_add_of_nonneg_right (by positivity)

private lemma run_inner_step {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    Joint.inner x (j+1) ≤ Joint.inner x j := by
  unfold Joint.inner
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hx
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem interior_run {u : ℝ → ℝ} {α s δ : ℝ} {L : ComplexPlane → ℂ} {B : ℕ}
    (hs : 0 < s) (hm : 4*s ≤ δ)
    (h0 : ∃ V, Shape α (s/64) (s^2/64) V ∧ close u α (s/64) (s^2/64) (δ/2) V ∧
      small L α (s/64) (s^2/64) (goal s B 0) V)
    (step : ∀ j : ℕ, ∀ V, Shape α (inner s j) (inner (s^2) j) V →
       close u α (inner s j) (inner (s^2) j) δ V →
       small L α (inner s j) (inner (s^2) j) (goal s B j) V →
       ∃ W, Shape α (inner s (j+1)) (inner (s^2) (j+1)) W ∧
        change α (inner s (j+1)) (inner (s^2) (j+1)) (s*(1/2:ℝ)^j) V W ∧
        small L α (inner s (j+1)) (inner (s^2) (j+1)) (goal s B (j+1)) W) :
    ∃ V : ℕ → Trial, ∀ j : ℕ,
      Shape α (s/128) (s^2/128) (V j) ∧ close u α (s/128) (s^2/128) δ (V j) ∧
      small L α (s/128) (s^2/128) (goal s B j) (V j) ∧
      change α (s/128) (s^2/128) (s*(1/2:ℝ)^j) (V j) (V (j+1)) := by
  classical
  let allowance (j : ℕ) : ℝ := δ - 2*s*(1/2:ℝ)^j
  have hallow (j : ℕ) : allowance j ≤ δ := by
    dsimp only [allowance]
    exact sub_le_self _ (by positivity)
  have hbase : δ/2 ≤ allowance 0 := by
    simp only [allowance, pow_zero, mul_one]
    linarith only [hm]
  have hadd (j : ℕ) :
      allowance j + s*(1/2:ℝ)^j = allowance (j+1) := by
    dsimp only [allowance]
    rw [pow_succ]
    ring
  let State (j : ℕ) := {V : Trial //
    Shape α (Joint.inner s j) (Joint.inner (s^2) j) V ∧
    close u α (Joint.inner s j) (Joint.inner (s^2) j) (allowance j) V ∧
    small L α (Joint.inner s j) (Joint.inner (s^2) j) (goal s B j) V}
  obtain ⟨V₀, hv₀, hc₀, he₀⟩ := h0
  let initial : State 0 := ⟨V₀, by
    rw [run_inner_zero s, run_inner_zero (s^2)]
    exact Joint.shrink le_rfl le_rfl hbase le_rfl hv₀ hc₀ he₀⟩
  have next_exists (j : ℕ) (v : State j) :
      ∃ w : State (j+1),
        change α (Joint.inner s (j+1)) (Joint.inner (s^2) (j+1))
          (s*(1/2:ℝ)^j) v.val w.val := by
    have hc := (Joint.shrink le_rfl le_rfl (hallow j) le_rfl
      v.property.1 v.property.2.1 v.property.2.2).2.1
    obtain ⟨W, hW, hchange, hsmall⟩ :=
      step j v.val v.property.1 hc v.property.2.2
    have hcW := Joint.under_change (run_inner_step hs.le j)
      (run_inner_step (sq_nonneg s) j) v.property.2.1 hchange
    rw [hadd j] at hcW
    exact ⟨⟨W, hW, hcW, hsmall⟩, hchange⟩
  let advance (j : ℕ) (v : State j) : State (j+1) :=
    Classical.choose (next_exists j v)
  let run : ∀ j : ℕ, State j :=
    Nat.rec (motive := State) initial advance
  refine ⟨fun j => (run j).val, ?_⟩
  intro j
  have h := Joint.shrink (run_inner_floor hs.le j)
    (run_inner_floor (sq_nonneg s) j) (hallow j) le_rfl
    (run j).property.1 (run j).property.2.1 (run j).property.2.2
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  have hchange :
      change α (Joint.inner s (j+1)) (Joint.inner (s^2) (j+1))
        (s*(1/2:ℝ)^j) (run j).val (run (j+1)).val :=
    Classical.choose_spec (next_exists j (run j))
  intro z hz
  exact hchange z
    ⟨hz.1.trans (run_inner_floor hs.le (j+1)),
     hz.2.trans (run_inner_floor (sq_nonneg s) (j+1))⟩

end Joint

end TwistBand
