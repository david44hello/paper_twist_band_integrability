-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tangents
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

private theorem tangent_component {F : Plane → Plane} {z : Plane}
    (hf : DifferentiableAt ℝ F z) (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L (fderiv ℝ F z v) =
      dx (L ∘ F) z * v.1 + dp (L ∘ F) z * v.2 := by
  let A : Plane →L[ℝ] ℝ := L.comp (fderiv ℝ F z)
  have hA : HasFDerivAt (L ∘ F) A z :=
    L.hasFDerivAt.comp z hf.hasFDerivAt
  have hline {g : ℝ → Plane} {t : ℝ} {u : Plane}
      (hg : HasDerivAt g u t) (hz : g t = z) :
      A u = deriv ((L ∘ F) ∘ g) t := by
    have hA' : HasFDerivAt (L ∘ F) A (g t) := by
      rw [hz]
      exact hA
    exact (hA'.comp_hasDerivAt t hg).deriv.symm
  have h₁ : A (1, 0) = dx (L ∘ F) z := by
    have hg : HasDerivAt (fun t : ℝ => (t, z.2)) ((1, 0) : Plane) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact hline hg rfl
  have h₂ : A (0, 1) = dp (L ∘ F) z := by
    have hg : HasDerivAt (fun t : ℝ => (z.1, t)) ((0, 1) : Plane) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact hline hg rfl
  have hv : v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) = v := by
    apply Prod.ext
    · change v.1 * 1 + v.2 * 0 = v.1
      ring
    · change v.1 * 0 + v.2 * 1 = v.2
      ring
  change A v = _
  calc
    A v = A (v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane)) :=
      congrArg A hv.symm
    _ = _ := by
      simp only [map_add, map_smul, h₁, h₂, smul_eq_mul]
      ring

private theorem tangent_step {F : Plane → Plane} {U : Set Plane}
    (h : Twist F U) {z : Plane} (hz : z ∈ U) (v w : Plane) :
    (fderiv ℝ F z v).1 * (fderiv ℝ F z w).2 -
        (fderiv ℝ F z v).2 * (fderiv ℝ F z w).1 =
      v.1 * w.2 - v.2 * w.1 ∧
    (fderiv ℝ F z w).1 * v.1 - w.1 * (fderiv ℝ F z v).1 =
      dp (Prod.fst ∘ F) z * (v.1 * w.2 - v.2 * w.1) := by
  have hf : DifferentiableAt ℝ F z := (h.analytic z hz).differentiableAt
  have h₁ (a : Plane) :
      (fderiv ℝ F z a).1 =
        dx (Prod.fst ∘ F) z * a.1 + dp (Prod.fst ∘ F) z * a.2 :=
    tangent_component hf (ContinuousLinearMap.fst ℝ ℝ ℝ) a
  have h₂ (a : Plane) :
      (fderiv ℝ F z a).2 =
        dx (Prod.snd ∘ F) z * a.1 + dp (Prod.snd ∘ F) z * a.2 :=
    tangent_component hf (ContinuousLinearMap.snd ℝ ℝ ℝ) a
  constructor
  · calc
      _ = jac F z * (v.1 * w.2 - v.2 * w.1) := by
        rw [h₁ v, h₂ w, h₂ v, h₁ w]
        unfold jac
        ring
      _ = _ := by rw [h.area z hz, one_mul]
  · rw [h₁ w, h₁ v]
    ring

private theorem tangent_div_sub (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  field_simp <;> ring

private theorem tangent_not_lt {F : Plane → Plane} {γ : ℝ → ℝ} {U : Set Plane}
    (h : Twist F U) (hu : graphIn U γ)
    {m M δ : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (ht : ∀ x, δ ≤ dp (Prod.fst ∘ F) (onGraph γ x))
    {x r s : ℝ} (hr : trapped F γ m M x r) (hs : trapped F γ m M x s) :
    ¬ r < s := by
  intro hrs
  let v := linearized F γ x r
  let w := linearized F γ x s
  let z : ℕ → Plane := fun n => onGraph γ ((successor F γ)^[n] x)
  have hz (n : ℕ) : z n ∈ U := hu ((successor F γ)^[n] x)
  have hstep (n : ℕ) :
      (v (n+1)).1 * (w (n+1)).2 - (v (n+1)).2 * (w (n+1)).1 =
        (v n).1 * (w n).2 - (v n).2 * (w n).1 ∧
      (w (n+1)).1 * (v n).1 - (w n).1 * (v (n+1)).1 =
        dp (Prod.fst ∘ F) (z n) *
          ((v n).1 * (w n).2 - (v n).2 * (w n).1) := by
    simpa only [v, w, z, linearized] using
      tangent_step h (hz n) (v n) (w n)
  have hdet (n : ℕ) :
      (v n).1 * (w n).2 - (v n).2 * (w n).1 = s - r := by
    induction n with
    | zero => simp [v, w, linearized]
    | succ n ih => exact (hstep n).1.trans ih
  have hv (n : ℕ) : 0 < (v n).1 := lt_of_lt_of_le hm (hr n).1
  have hw (n : ℕ) : 0 < (w n).1 := lt_of_lt_of_le hm (hs n).1
  have hM : 0 < M := lt_of_lt_of_le (hv 0) (hr 0).2
  have hsr : 0 < s - r := sub_pos.mpr hrs
  let ε : ℝ := δ * (s - r) / (M * M)
  have he : 0 < ε := div_pos (mul_pos hd hsr) (mul_pos hM hM)
  let q : ℕ → ℝ := fun n => (w n).1 / (v n).1
  have hinc (n : ℕ) : ε ≤ q (n+1) - q n := by
    have hp : 0 < (v (n+1)).1 * (v n).1 :=
      mul_pos (hv (n+1)) (hv n)
    have hprod : (v (n+1)).1 * (v n).1 ≤ M * M :=
      mul_le_mul (hr (n+1)).2 (hr n).2 (hv n).le hM.le
    have htw : δ ≤ dp (Prod.fst ∘ F) (z n) :=
      ht ((successor F γ)^[n] x)
    calc
      ε ≤ δ * (s - r) / ((v (n+1)).1 * (v n).1) :=
        div_le_div_of_nonneg_left (mul_pos hd hsr).le hp hprod
      _ ≤ dp (Prod.fst ∘ F) (z n) * (s - r) /
          ((v (n+1)).1 * (v n).1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right htw hsr.le) hp.le
      _ = q (n+1) - q n := by
        dsimp only [q]
        rw [tangent_div_sub _ _ _ _ (hv (n+1)) (hv n),
          (hstep n).2, hdet n]
  have hsum (n : ℕ) : (n : ℝ) * ε ≤ q n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact (div_pos (hw 0) (hv 0)).le
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, hinc n]
  have hub (n : ℕ) : q n ≤ M / m := by
    calc
      q n ≤ M / (v n).1 :=
        div_le_div_of_nonneg_right (hs n).2 (hv n).le
      _ ≤ M / m :=
        div_le_div_of_nonneg_left hM.le hm (hr n).1
  obtain ⟨n, hn⟩ := exists_nat_gt ((M / m) / ε)
  have hlarge : M / m < (n : ℝ) * ε := (div_lt_iff₀ he).mp hn
  exact (not_lt_of_ge ((hsum n).trans (hub n))) hlarge

theorem tangent_unique {F : Plane → Plane} {γ : ℝ → ℝ} {U : Set Plane}
    (h : Twist F U) (hu : graphIn U γ)
    {m M δ : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (ht : ∀ x, δ ≤ dp (Prod.fst ∘ F) (onGraph γ x))
    {x r s : ℝ} (hr : trapped F γ m M x r) (hs : trapped F γ m M x s) :
    r = s := by
  exact le_antisymm
    (le_of_not_gt (tangent_not_lt h hu hm hd ht hs hr))
    (le_of_not_gt (tangent_not_lt h hu hm hd ht hr hs))

end TwistBand
