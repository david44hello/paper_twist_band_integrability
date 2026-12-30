-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Loop
public import TwistBand.NearGrowth
public import TwistBand.FixedSeries
public import TwistBand.UniformRemainder
public import TwistBand.LimitPassing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
theorem fixed_sequence {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane} {α M s D A δ eps0 : ℝ}
    {u : ℝ → ℝ} {V₀ X₀ Y₀ : Fn}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 1 ≤ D) (ha : 1 ≤ A)
    (he : 0 < eps0) (hsmall : StepSchedule.Smallness D A eps0 1) (ht : 2*(D*eps0) < δ/2)
    (hstable : stable L Ω α u M δ) (hstep : stepRule L Ω α M s D A)
    (hpair : Fixed.Pair L α s s eps0 V₀ X₀ Y₀) (hnear : Fixed.near u s (δ/2) V₀) :
    ∃ V X Y : ℕ → Fn, V 0 = V₀ ∧
      (∀ j, Fixed.Pair L α (radius s j) s (StepSchedule.envelope A eps0 j) (V j) (X j) (Y j)) ∧
      (∀ j, Changes (radius s (j+1)) s (StepSchedule.envelope A eps0 j) (D*A^j) (V j) (V (j+1))) := by
  classical
  have hD : 0 ≤ D := le_trans zero_le_one hd
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one ha
  let b (j : ℕ) : ℝ :=
    δ / 2 + 2 * (D * eps0) - 2 * StepSchedule.budget D eps0 j
  have hb0 : b 0 = δ / 2 := by
    dsimp only [b]
    rw [StepSchedule.budget_zero]
    ring
  have hb (j : ℕ) : b j < δ := by
    dsimp only [b]
    linarith only [ht, StepSchedule.budget_nonneg hD he.le j]
  have hbsucc (j : ℕ) :
      b j + D * A ^ j * StepSchedule.envelope A eps0 j = b (j + 1) := by
    rw [StepSchedule.weighted_envelope D A eps0 hA j]
    dsimp only [b]
    rw [StepSchedule.budget_succ]
    ring
  have hr0 : radius s 0 = s := by
    unfold Fixed.radius
    rw [pow_zero]
    ring
  have hr (j : ℕ) : radius s (j + 1) ≤ radius s j := by
    have heq : radius s (j + 1) =
        radius s j - s / 4 * (1 / 2 : ℝ) ^ j := by
      unfold Fixed.radius
      rw [pow_succ]
      ring
    rw [heq]
    exact sub_le_self _ (by positivity)
  let State (j : ℕ) :=
    {p : Fn × Fn × Fn //
      Fixed.Pair L α (radius s j) s (StepSchedule.envelope A eps0 j)
        p.1 p.2.1 p.2.2 ∧
      Fixed.near u (radius s j) (b j) p.1}
  have hinit :
      Fixed.Pair L α (radius s 0) s (StepSchedule.envelope A eps0 0) V₀ X₀ Y₀ ∧
      Fixed.near u (radius s 0) (b 0) V₀ := by
    rw [hr0, StepSchedule.envelope_zero, hb0]
    exact ⟨hpair, hnear⟩
  let start : State 0 := ⟨(V₀, X₀, Y₀), hinit⟩
  have hnext : ∀ (j : ℕ) (p : State j), ∃ q : State (j + 1),
      Changes (radius s (j + 1)) s (StepSchedule.envelope A eps0 j)
        (D * A ^ j) p.val.1 q.val.1 := by
    intro j p
    have hej : 0 < StepSchedule.envelope A eps0 j := by
      unfold StepSchedule.envelope
      positivity
    have hk : 0 ≤ D * A ^ j :=
      mul_nonneg hD (pow_nonneg hA.le j)
    have hctrl := hsmall.control (j := j) (e := StepSchedule.envelope A eps0 j)
      hej.le le_rfl
    have hv : Fixed.near u (radius s j) δ p.val.1 := by
      intro z hz
      obtain ⟨hval, hslope⟩ := p.property.2 z hz
      exact ⟨hval.trans (hb j).le, hslope.trans (hb j).le⟩
    obtain ⟨W, X', Y', hp, hc⟩ :=
      hstep j p.val.1 p.val.2.1 p.val.2.2 (StepSchedule.envelope A eps0 j)
        hej hctrl.2.1.le p.property.1 (hstable _ _ hv)
    have hp' := pair_enlarge hp le_rfl hs
      (mul_nonneg hk (sq_nonneg _)) hctrl.2.2
    have hn' := advance_radius (hr j) hs1 hk hej.le p.property.2 hc
    rw [hbsucc j] at hn'
    exact ⟨⟨(W, X', Y'), ⟨hp', hn'⟩⟩, hc⟩
  let seq : (j : ℕ) → State j :=
    Nat.rec (motive := State) start
      (fun j p => Classical.choose (hnext j p))
  refine ⟨fun j => (seq j).val.1, fun j => (seq j).val.2.1,
    fun j => (seq j).val.2.2, rfl, ?_, ?_⟩
  · intro j
    exact (seq j).property.1
  · intro j
    exact Classical.choose_spec (hnext j (seq j))

end TwistBand
