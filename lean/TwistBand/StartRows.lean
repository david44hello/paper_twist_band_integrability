-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartAR
public import TwistBand.StartAj
public import TwistBand.StartSlope
public import TwistBand.StartSup
public import TwistBand.StartCoef
public import TwistBand.AssembleRow

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma start_cost_bounds (hM : 1 ≤ M) (hB : 1 ≤ B) :
    32 ≤ cost M B ∧ 8*M^3 ≤ cost M B ∧ 4*M*B ≤ cost M B ∧
    B ≤ cost M B ∧ 4 + M*B ≤ cost M B ∧ 4*M ≤ cost M B := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hM4 : M ≤ M^4 := by
    calc
      M ≤ M^3 * M := le_mul_of_one_le_left hM0 (one_le_pow₀ hM)
      _ = M^4 := by ring
  have hB2 : B ≤ B^2 := by
    rw [sq]
    exact le_mul_of_one_le_right hB0 hB
  have hMB : M*B ≤ M^4*B^2 :=
    mul_le_mul hM4 hB2 hB0 (by positivity)
  have hM3 : M^3 ≤ M^4*B^2 := by
    calc
      M^3 ≤ M^3*M := le_mul_of_one_le_right (by positivity) hM
      _ = M^4 := by ring
      _ ≤ M^4*B^2 := le_mul_of_one_le_right (by positivity) (hB.trans hB2)
  have hBM : B ≤ M*B := le_mul_of_one_le_left hB0 hM
  have hMM : M ≤ M*B := le_mul_of_one_le_right hM0 hB
  unfold cost
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hB, hMB, hM3, hBM, hMM]

private lemma start_strip_mono {r s : ℝ} (hrs : r ≤ s) :
    strip r ⊆ strip s := by
  intro y hy
  exact (show |y.im| ≤ r from hy).trans hrs

private lemma start_displacement_rows {p : Phase.Step}
    (hm : Moves p S e B) (hv : |v| ≤ S/4)
    (hs : 0 < S) (hb : 0 ≤ B*S^2*e) :
    LTwo (horizontalRow v) p.D (B*S^2*e) ∧
    LTwo (horizontalRow v) (back p.t p.D) (B*S^2*e) ∧
    LTwo (horizontalRow v) (back p.t (deriv p.D)) (B*S^2*e) := by
  have hhalf : strip (S/4) ⊆ strip (S/2) :=
    start_strip_mono (by linarith only [hs])
  refine ⟨?_, ?_, ?_⟩
  · refine row_of_sup hv hb ?_
    intro y hy
    exact (hm.diff y (hhalf hy)).1
  · refine row_of_sup hv hb ?_
    intro y hy
    exact (hm.diff (y-p.t) (hm.back y hy).1).1
  · refine row_of_sup hv hb ?_
    intro y hy
    exact (hm.diff (y-p.t) (hm.back y hy).1).2

private lemma start_composed_coeff (h : Prepared L Ω V A R Z α M B S e)
    (hm : Moves (step L V A R Z α t) S e B) :
    let p := step L V A R Z α t
    ∀ y ∈ strip (S/2), ‖(p.a ∘ p.g) y‖ ≤ M := by
  intro p y hy
  have hg : p.g y ∈ strip (3*S/4) := hm.g y hy
  have hg' : p.g y ∈ strip S :=
    start_strip_mono (by linarith only [h.hs] : 3*S/4 ≤ S) hg
  exact (h.bounds.coef (p.g y) hg').2.1

private lemma start_scale_bound {a b x y : ℝ}
    (hab : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*x*y ≤ b*x*y := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hx) hy

theorem start_rows (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip S))
    (ht : let p := step L V A R Z α t
          ∀ y ∈ strip (S/4), ‖p.forwardRem y‖ ≤ (8*M^3/S)*‖p.D y‖^2 ∧
            ‖p.backwardRem y‖ ≤ (8*M^3/S)*‖back p.t p.D y‖^2)
    (hv : |v| ≤ S/4) :
    Phase.Step.RowInputs (step L V A R Z α t) (horizontalRow v) S e (cost M B) := by
  let p := step L V A R Z α t
  change Phase.Step.RowInputs p (horizontalRow v) S e (cost M B)
  have hs := h.hs
  have he := h.he
  have hM0 : 0 ≤ M := zero_le_one.trans h.hm
  have hB0 : 0 ≤ B := zero_le_one.trans h.hb
  have he1 : e ≤ 1 := by
    have hbe : e ≤ B*e := le_mul_of_one_le_left he.le h.hb
    linarith only [hbe, h.fit]
  have he2 : e^2 ≤ e := by
    rw [sq]
    exact mul_le_of_le_one_right he.le he1
  have hs2 : S^2 ≤ S := by
    rw [sq]
    exact mul_le_of_le_one_right hs.le h.hs1
  obtain ⟨hk32, hkT, hkC, hkB, hkJ, hkM⟩ :=
    start_cost_bounds h.hm h.hb
  have hk0 : 0 ≤ cost M B := by linarith only [hk32]
  have hk1 : 1 ≤ cost M B := by linarith only [hk32]
  have hk2 : 2 ≤ cost M B := by linarith only [hk32]
  have hk4 : 4 ≤ cost M B := by linarith only [hk32]
  have hhalf : strip (S/4) ⊆ strip (S/2) :=
    start_strip_mono (by linarith only [hs])
  have hvS : |v| ≤ S := by linarith only [hv, hs]
  have hrow := horizontal_support hv
  have hd0 : 0 ≤ B*S^2*e := by positivity
  obtain ⟨hD, hDm, hDp⟩ := start_displacement_rows hm hv hs hd0
  have hdle : B*S^2*e ≤ cost M B*S^2*e :=
    start_scale_bound hkB (sq_nonneg S) he.le
  have hdple : B*S^2*e ≤ cost M B*S*e :=
    mul_le_mul_of_nonneg_right (mul_le_mul hkB hs2 (sq_nonneg S) hk0) he.le
  have hdgle : B*S^2*e ≤ cost M B*e := by
    apply mul_le_mul_of_nonneg_right _ he.le
    exact (mul_le_of_le_one_right hB0 (hs2.trans h.hs1)).trans hkB
  obtain ⟨hAj, hAjm⟩ := start_aj h hm hv
  obtain ⟨hchangeA, hchangeR⟩ := moved_errors h hm hv
  obtain ⟨H, hH, hHA⟩ := start_slope h hm hv
  have hcoef := start_coeff h hm ha
  have hcomp := start_composed_coeff h hm
  have haJ : ∀ᵐ y ∂(horizontalRow v), ‖(p.a ∘ p.g) y‖ ≤ M := by
    filter_upwards [hrow] with y hy
    exact hcomp y (hhalf hy)
  have haJm : ∀ᵐ y ∂(horizontalRow v), ‖back p.t (p.a ∘ p.g) y‖ ≤ M := by
    filter_upwards [hrow] with y hy
    exact hcomp (y-p.t) (hm.back y hy).1
  have hJ := Phase.Step.J_bound (p := p) hAj hD hM0 haJ
  have hJm := Phase.Step.J_back_bound (p := p) hAjm hDm hM0 haJm
  have hJle : 4*S^2*e^2 + M*(B*S^2*e) ≤ cost M B*S^2*e := by
    calc
      4*S^2*e^2 + M*(B*S^2*e) ≤ 4*S^2*e + M*(B*S^2*e) :=
        add_le_add (mul_le_mul_of_nonneg_left he2 (by positivity)) le_rfl
      _ = (4 + M*B)*S^2*e := by ring
      _ ≤ cost M B*S^2*e := start_scale_bound hkJ (sq_nonneg S) he.le
  have hcR : ContinuousOn R (strip S) := by
    intro z hz
    exact (h.lift.residue.1 z hz).continuousAt.continuousWithinAt
  have hR := row_one_of_bound hcR hvS h.lift.boundR
  have hRle : S^3*e^2 ≤ cost M B*S^3*e := by
    calc
      S^3*e^2 ≤ S^3*e := mul_le_mul_of_nonneg_left he2 (by positivity)
      _ ≤ cost M B*(S^3*e) := le_mul_of_one_le_left (by positivity) hk1
      _ = cost M B*S^3*e := by ring
  have htK : 8*M^3/S ≤ cost M B/S :=
    div_le_div_of_nonneg_right hkT hs.le
  have hmK : 4*M/S ≤ cost M B/S :=
    div_le_div_of_nonneg_right hkM hs.le
  refine {
    hs := hs
    he := he.le
    hk := hk0
    dg := ?_
    dg_one := ?_
    d := hD.weaken hdle
    dm := hDm.weaken hdle
    dprime := hDp.weaken hdple
    j := hJ.weaken hJle
    jm := hJm.weaken hJle
    r := hR.weaken hRle
    changeA := hchangeA.weaken (start_scale_bound hk4 (sq_nonneg S) (sq_nonneg e))
    changea := ?_
    changeR := hchangeR.weaken (start_scale_bound hk4 (by positivity) (sq_nonneg e))
    taylorForward := ?_
    taylorBackward := ?_
    slopeA := ⟨H, hH.weaken (start_scale_bound hk32 hs.le he.le), hHA⟩
    slopea := ?_
  }
  · filter_upwards [hrow] with y hy
    exact (hm.dg y (hhalf hy)).1.trans hk2
  · filter_upwards [hrow] with y hy
    exact (hm.dg y (hhalf hy)).2.trans hdgle
  · filter_upwards [hrow] with y hy
    exact (hcoef y hy).1.trans (mul_le_mul_of_nonneg_right hkC he.le)
  · filter_upwards [hrow] with y hy
    exact (ht y hy).1.trans (mul_le_mul_of_nonneg_right htK (sq_nonneg _))
  · filter_upwards [hrow] with y hy
    exact (ht y hy).2.trans (mul_le_mul_of_nonneg_right htK (sq_nonneg _))
  · filter_upwards [hrow] with y hy
    exact (hcoef y hy).2.trans (mul_le_mul_of_nonneg_right hmK (norm_nonneg _))

end Origin

end TwistBand
