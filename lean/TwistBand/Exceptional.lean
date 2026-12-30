-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Converse
public import TwistBand.ConvergentGap
public import TwistBand.Covering
public import TwistBand.DigitSum
public import TwistBand.Extremal
public import TwistBand.Columns
public import TwistBand.Tails
public import TwistBand.Diameter
public import TwistBand.WholeLine

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open scoped ENNReal
namespace CF

def exceptional : Set ℝ :=
  {x | ∃ α : ℝ, ¬Admissible α ∧ Irrational (α/period) ∧ Int.fract (α/period) = x}

/-- A common word for every order converts slow denominator growth into good scales. -/
theorem growth_admissible (α : ℝ) (a : ℕ → ℕ)
    (hit : ∀ j, Int.fract (α/period) ∈ cyl j (fun i => a i.val))
    (growth : ∃ A : ℝ, ∀ᶠ j in atTop, ((cols a j).q : ℝ) ≤ Real.exp (A*j)) :
    Admissible α := by
  apply Extremal.scales_of_growth α (fun j => (cols a j).q)
    (fun j => (word_arithmetic j (fun i => a i.val)).2.2) (cols_growth a) _ growth
  intro j n hn hs z
  let d : Fin j → ℕ := fun i => a i.val
  let v := prefixCols j d
  let k := ⌊α/period⌋
  let p : ℤ := (v.p : ℤ) + k*v.q
  obtain ⟨hd,_,hq⟩ := word_arithmetic j d
  have hq' : 0 < (v.q : ℝ) := by exact_mod_cast (show 0 < v.q from hq)
  have ha := (cylinder_bound j d hd hq).2.2 _ (hit j)
  have hr : |α/period - p / (v.q : ℝ)| ≤ 1 / (v.q : ℝ)^2 := by
    have e : α/period - p / (v.q : ℝ) =
        Int.fract (α/period) - v.p / (v.q : ℝ) := by
      have hquot : (p : ℝ) / (v.q : ℝ) = (v.p : ℝ) / v.q + (k : ℝ) := by
        dsimp [p]
        push_cast
        rw [add_div, mul_div_cancel_right₀ _ hq'.ne']
      rw [hquot]
      change α/period - ((v.p : ℝ)/v.q + (k : ℝ)) =
        α/period - (k : ℝ) - (v.p : ℝ)/v.q
      ring
    rw [e]
    exact ha
  have h := convergent_grid_lower (θ := α/period) (p := p) (q := v.q)
      hq (cols_coprime v hd k) hn hs hr z
  rw [div_mul_cancel₀ _ period_pos.ne'] at h
  exact h

theorem cover_exceptional (A : ℝ) (_hA : 0 < A) (x : ℝ) (hx : x ∈ exceptional) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ ∃ d : Fin j → ℕ,
      Real.exp (A * j) < (wordDen j d : ℝ) ∧ x ∈ cyl j d := by
  obtain ⟨α, bad, hi, rfl⟩ := hx
  have hf : Irrational (Int.fract (α/period)) := by
    rw [Int.fract]
    exact hi.sub_intCast _
  have hp : 0 < Int.fract (α/period) :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hf.ne_zero)
  obtain ⟨a, hit⟩ := irrational_word _ hf hp (Int.fract_lt_one _)
  by_contra h
  push Not at h
  apply bad
  refine growth_admissible α a hit ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  exact le_of_not_gt fun hgt => h j hj (fun i => a i.val) hgt (hit j)

theorem sum_exceptional (σ : ℝ) (hσ : 1/2 < σ) :
    ∃ A : ℝ, 0 < A ∧ Summable (fun i : Covering.CylinderIndex wordDen A =>
      (((wordDen i.1 i.2.1 : ℝ) ^ 2)⁻¹) ^ σ) := by
  let ξ := (2 * σ - 1) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hlt : ξ < 2 * σ - 1 := by unfold ξ; linarith
  let C := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)
  obtain ⟨A, ha⟩ := exists_gt (max (0 : ℝ) (Real.log C / (2 * σ - 1 - ξ)))
  have hA : Real.log C < (2 * σ - 1 - ξ) * A := by
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right _ _).trans_lt ha)
  refine ⟨A, (le_max_left _ _).trans_lt ha, ?_⟩
  have h := DigitSum.summable_largeWords wordDen
    (fun j d => (word_arithmetic j d).2.1) hξ hlt hA
  refine h.congr ?_
  intro i
  simp [zpow_neg]

end CF

/-- The arithmetic dimension assertion of Theorem 1.3, with unrestricted real steps. -/
theorem exceptional_dimension : dimH {α : ℝ | ¬Admissible α} ≤ (1 / 2 : ℝ≥0∞) := by
  apply dim_of_normalized_steps CF.exceptional _ (fun α hn hi => ⟨α,hn,hi,rfl⟩)
  have bounds (j : ℕ) (d : Fin j → ℕ) :=
    CF.cylinder_bound j d (CF.word_arithmetic j d).1 (CF.word_arithmetic j d).2.2
  exact Covering.dimH_le_half_of_cylinders (q := CF.wordDen) (U := CF.cyl)
    (fun j d => (CF.word_arithmetic j d).2.2) (fun j d => (bounds j d).1)
    (fun j d => (bounds j d).2.1) CF.cover_exceptional CF.sum_exceptional

end TwistBand
