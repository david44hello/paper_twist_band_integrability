-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem jet_apply_estimate {s : Set ℝ} (hs : IsCompact s)
    {D : ℝ → (Plane →L[ℝ] ℝ)} {t : ℝ → Plane}
    (hD : ContDiff ℝ 1 D) (ht : Continuous t) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ s, ∀ y ∈ s,
      |D y (t y) - D x (t x)| ≤ K * (|y - x| + ‖t y - t x‖) := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => x) s from continuous_id.continuousOn)
  have hsub : s ⊆ Icc (-R) R := by
    intro x hx
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact hR x hx
  have hDI : ContDiffOn ℝ 1 D (Icc (-R) R) := hD.contDiffOn
  obtain ⟨L, hLI⟩ : ∃ L, LipschitzOnWith L D (Icc (-R) R) := by
    apply hDI.exists_lipschitzOnWith <;>
      first | exact isCompact_Icc | exact convex_Icc _ _ | exact one_ne_zero | exact le_rfl
  have hL : LipschitzOnWith L D s := hLI.mono hsub
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn ht.continuousOn
  let K : ℝ := max 1 (max ((L : ℝ) * M) B)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : (L : ℝ) * M ≤ K :=
    le_trans (le_max_left _ B) (le_max_right 1 _)
  have hKB : B ≤ K :=
    le_trans (le_max_right ((L : ℝ) * M) _) (le_max_right 1 _)
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  have hLxy : ‖D y - D x‖ ≤ (L : ℝ) * |y - x| := by
    rw [← dist_eq_norm, ← Real.dist_eq]
    apply hL.dist_le_mul <;> assumption
  have heq : D y (t y) - D x (t x) =
      (D y - D x) (t y) + D x (t y - t x) := by
    change D y (t y) - D x (t x) =
      (D y (t y) - D x (t y)) + D x (t y - t x)
    rw [map_sub]
    ring
  rw [← Real.norm_eq_abs, heq]
  calc
    ‖(D y - D x) (t y) + D x (t y - t x)‖
        ≤ ‖(D y - D x) (t y)‖ + ‖D x (t y - t x)‖ :=
      norm_add_le _ _
    _ ≤ ‖D y - D x‖ * ‖t y‖ + ‖D x‖ * ‖t y - t x‖ :=
      add_le_add ((D y - D x).le_opNorm _) ((D x).le_opNorm _)
    _ ≤ ((L : ℝ) * |y - x|) * M + B * ‖t y - t x‖ :=
      add_le_add
        (mul_le_mul hLxy (hM y hy) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
    _ = (L : ℝ) * M * |y - x| + B * ‖t y - t x‖ := by ring
    _ ≤ K * (|y - x| + ‖t y - t x‖) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hKM (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))

theorem slope_chain_estimate {γ V : ℝ → ℝ} {U : Set Plane} {F : Plane → Plane}
    (hγ : ContDiff ℝ 1 γ) (h : Twist F U) (hu : graphIn U γ) :
    ContDiff ℝ 1 (successor F γ) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (V 0) (V (period+1)), ∀ y ∈ Icc (V 0) (V (period+1)),
       |deriv (successor F γ) y - deriv (successor F γ) x| ≤
         K * (|y-x| + |deriv γ y - deriv γ x|) := by
  let G : ℝ → Plane := fun x => (x, γ x)
  let P : Plane → ℝ := Prod.fst ∘ F
  let D : ℝ → (Plane →L[ℝ] ℝ) := fun x => fderiv ℝ P (G x)
  let t : ℝ → Plane := fun x => (1, deriv γ x)
  have hG : ContDiff ℝ 1 G := contDiff_id.prodMk hγ
  have hP (n : WithTop ENat) (x : ℝ) : ContDiffAt ℝ n P (G x) := by
    have hf : ContDiffAt ℝ n F (G x) :=
      (h.analytic (G x) (hu x)).contDiffAt
    exact hf.fst
  have hsucc : ContDiff ℝ 1 (successor F γ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hP 1 x).comp x hG.contDiffAt
  have hD : ContDiff ℝ 1 D := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hd : ContDiffAt ℝ 1 (fderiv ℝ P) (G x) :=
      (hP (1 + 1) x).fderiv_right le_rfl
    exact hd.comp x hG.contDiffAt
  have ht : Continuous t :=
    continuous_const.prodMk (contDiff_one_iff_deriv.mp hγ).2
  have hder (x : ℝ) : deriv (successor F γ) x = D x (t x) := by
    have hg : HasDerivAt G (t x) x :=
      (hasDerivAt_id x).prodMk ((hγ.differentiable one_ne_zero x).hasDerivAt)
    have hp : HasFDerivAt P (D x) (G x) :=
      ((hP 1 x).differentiableAt (by first | exact one_ne_zero | exact le_rfl)).hasFDerivAt
    exact (hp.comp_hasDerivAt x hg).deriv
  have htnorm (x y : ℝ) : ‖t y - t x‖ = |deriv γ y - deriv γ x| := by
    change ‖((1 : ℝ) - 1, deriv γ y - deriv γ x)‖ = _
    rw [sub_self, Prod.norm_def]
    change max ‖(0 : ℝ)‖ ‖deriv γ y - deriv γ x‖ = _
    rw [norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg (deriv γ y - deriv γ x))]
  have hs : IsCompact (Icc (V 0) (V (period+1))) := isCompact_Icc
  obtain ⟨K, hK, hbound⟩ := jet_apply_estimate hs hD ht
  refine ⟨hsucc, K, hK, ?_⟩
  intro x hx y hy
  rw [hder y, hder x, ← htnorm x y]
  exact hbound x hx y hy

end TwistBand
