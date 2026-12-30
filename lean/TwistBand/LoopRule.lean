-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Loop
public import TwistBand.NearGrowth
public import TwistBand.IterationBudgets

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division

private lemma loop_radius_add (s : ℝ) (j : ℕ) :
    Fixed.radius s (j+1) + 4*(lossAt j*s) = Fixed.radius s j := by
  unfold Fixed.radius lossAt
  rw [pow_succ]
  ring

private lemma loop_loss_bounds (j : ℕ) :
    0 < lossAt j ∧ lossAt j ≤ 1/16 := by
  unfold lossAt
  constructor
  · positivity
  · have hp : (1/2:ℝ)^j ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [hp]

private lemma loop_budget_small {k η E e : ℝ}
    (hη : 0 < η) (he : 0 < e)
    (hb : 8*k/η ≤ E) (hsmall : E*e ≤ 1) :
    k*e ≤ η/8 := by
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hb) he.le
  have h₂ := mul_le_mul_of_nonneg_right hsmall hη.le
  linarith only [h₁, h₂]

private lemma loop_changes_mono {r s e k K : ℝ} {V W : Fn}
    (hs : 0 < s) (he : 0 < e) (hk : k ≤ K)
    (h : Changes r s e k V W) :
    Changes r s e K V W := by
  constructor
  · intro z hz
    exact (h.value z hz).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk hs.le) he.le)
  · intro z hz
    exact (h.slope z hz).trans (mul_le_mul_of_nonneg_right hk he.le)

theorem convert_step {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) (B : ℕ) :
    ∃ D A : ℝ, 1 ≤ D ∧ 1 ≤ A ∧ ∀ (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
      (α s : ℝ), 0 < s → s ≤ M⁻¹ → basicStep L Ω α M s C B → stepRule L Ω α M s D A := by
  obtain ⟨D, A, hD, hA, hbudget⟩ := geometric_budgets hM hC B
  refine ⟨D, A, hD, hA, ?_⟩
  intro L Ω α s hs hsM hstep
  intro j V X Y e he hsmall hp hb
  let η := lossAt j
  let k := factor M * (C*(η⁻¹)^B)^2
  have hbj : 1 ≤ k ∧ 8*k/η ≤ D*A^j ∧
      4*M*k/η ≤ D*A^j ∧ stepCost M k η ≤ D*A^j :=
    hbudget j
  obtain ⟨hk, h8, hchange, hcost⟩ := hbj
  have hη : 0 < η := (loop_loss_bounds j).1
  have hη16 : η ≤ 1/16 := (loop_loss_bounds j).2
  have hη1 : η ≤ 1 := by
    linarith only [hη16]
  have hr : 0 < Fixed.radius s (j+1) := by
    unfold Fixed.radius
    positivity
  have hmargin : 4*(η*s) ≤ M⁻¹ := by
    apply le_trans _ hsM
    have h := mul_le_mul_of_nonneg_right hη16 hs.le
    linarith only [h, hs]
  have hke : k*e ≤ η/8 :=
    loop_budget_small hη he h8 hsmall
  have hrad : Fixed.radius s (j+1) + 4*(η*s) = Fixed.radius s j :=
    loop_radius_add s j
  rw [← hrad] at hp hb
  obtain ⟨W, X', Y', hp', hc'⟩ :=
    hstep (Fixed.radius s (j+1)) η e hr hη hη1 hmargin he hk hke
      V X Y hp hb
  refine ⟨W, X', Y', ?_, ?_⟩
  · have hnonneg : 0 ≤ stepCost M k η * e^2 := by
      unfold stepCost
      positivity
    have herr : stepCost M k η * e^2 ≤ D*A^j*e^2 :=
      mul_le_mul_of_nonneg_right hcost (sq_nonneg e)
    exact pair_enlarge hp' le_rfl hs hnonneg herr
  · exact loop_changes_mono hs he hchange hc'

end TwistBand
