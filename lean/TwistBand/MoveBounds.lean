-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.FixedWidth
public import TwistBand.HorizontalRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
open scoped ComplexConjugate

private lemma move_strip_mono {a b : ℝ} (h : a ≤ b) :
    strip a ⊆ strip b := by
  intro z hz
  change |z.im| ≤ a at hz
  change |z.im| ≤ b
  exact hz.trans h

private lemma move_ball_subset {r d : ℝ} {z : ℂ}
    (hz : z ∈ strip (r+d)) :
    Metric.closedBall z d ⊆ strip (r+2*d) := by
  intro u hu
  change |z.im| ≤ r+d at hz
  change |u.im| ≤ r+2*d
  have hdist : ‖u-z‖ ≤ d := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hu
  have him : |u.im-z.im| ≤ d := by
    simpa only [Complex.sub_im] using
      (Complex.abs_im_le_norm (u-z)).trans hdist
  calc
    |u.im| = |u.im-z.im+z.im| := by rw [sub_add_cancel]
    _ ≤ |u.im-z.im| + |z.im| := abs_add_le _ _
    _ ≤ d + (r+d) := add_le_add him hz
    _ = r+2*d := by ring

private lemma move_value_bound {f : Fn} {r d M : ℝ} {z u : ℂ}
    (hd : 0 < d) (hz : z ∈ strip (r+d))
    (hu : u ∈ Metric.closedBall z d)
    (ha : AnalyticOnNhd ℂ f (strip (r+2*d)))
    (hb : supBound (deriv f) (r+2*d) M) :
    ‖f u - f z‖ ≤ M * ‖u-z‖ := by
  have hc : Convex ℝ (Metric.closedBall z d) := convex_closedBall z d
  have hz' : z ∈ Metric.closedBall z d := Metric.mem_closedBall_self hd.le
  have hf : ∀ x ∈ Metric.closedBall z d, DifferentiableAt ℂ f x :=
    fun x hx => (ha x (move_ball_subset hz hx)).differentiableAt
  have hbound : ∀ x ∈ Metric.closedBall z d, ‖deriv f x‖ ≤ M :=
    fun x hx => hb x (move_ball_subset hz hx)
  first
  | exact hc.norm_image_sub_le_of_norm_deriv_le hf hbound hz' hu
  | exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf x hx).hasDerivAt.hasDerivWithinAt) hbound hz' hu
  | exact hc.norm_image_sub_le_of_norm_fderiv_le hf
      (fun x hx => by
        rw [← norm_deriv_eq_norm_fderiv]
        exact hbound x hx) hz' hu

theorem correction_changes {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {V A R w : Fn} {α r s e k M η : ℝ}
    (hr : 0 < r) (hs : 0 < s) (he : 0 < e) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hη : 0 < η) (hl : η ≤ 1) (hsmall : k*e ≤ η/4)
    (hV : LiftOn (r+4*(η*s)) V) (hb : Bounds L Ω α (r+4*(η*s)) M V)
    (hw : Correction L α (r+2*(η*s)) s e k V A R w) :
    LiftOn (r+η*s) (make L α V A R w).W ∧
    Changes (r+η*s) s e (4*M*k/η) V (make L α V A R w).W := by
  let d := η*s
  let p := make L α V A R w
  have hd : 0 < d := mul_pos hη hs
  have hk0 : 0 ≤ k := by linarith only [hk]
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hMk : 0 ≤ M*k := mul_nonneg hM0 hk0
  have h12 : strip (r+d) ⊆ strip (r+2*d) :=
    move_strip_mono (by linarith only [hd])
  have h24 : strip (r+2*d) ⊆ strip (r+4*d) :=
    move_strip_mono (by linarith only [hd])
  have h34 : strip (r+2*d+d) ⊆ strip (r+4*d) :=
    move_strip_mono (by linarith only [hd])
  have ha₂ : AnalyticOnNhd ℂ V (strip (r+2*d)) :=
    fun z hz => hV.an z (h24 hz)
  have hb₂ : supBound (deriv V) (r+2*d) M :=
    fun z hz => (hb.speed z (h24 hz)).2.1
  have ha₃ : AnalyticOnNhd ℂ (deriv V) (strip (r+2*d+d)) :=
    fun z hz => (hV.an z (h34 hz)).deriv
  have hb₃ : supBound (deriv V) (r+2*d+d) M :=
    fun z hz => (hb.speed z (h34 hz)).2.1
  have hsize : k*s*e ≤ d := by
    calc
      k*s*e = k*e*s := by ring
      _ ≤ η*s := mul_le_mul_of_nonneg_right
        (by linarith only [hsmall, hη]) hs.le
      _ = d := rfl
  have hwder : supBound (deriv w) (r+d) (k*s*e/d) := by
    have hwidth : r+d+d = r+2*d := by ring
    apply phase_cauchy hd
    · rw [hwidth]
      exact hw.regular.1
    · rw [hwidth]
      exact hw.size
  have hmove (z : ℂ) (hz : z ∈ strip (r+d)) :
      ‖p.g z - z‖ ≤ k*s*e := by
    change ‖z + w z - z‖ ≤ k*s*e
    rw [show z + w z - z = w z by ring]
    exact hw.size z (h12 hz)
  have hball (z : ℂ) (hz : z ∈ strip (r+d)) :
      p.g z ∈ Metric.closedBall z d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hmove z hz).trans hsize
  have hg (z : ℂ) (hz : z ∈ strip (r+d)) :
      p.g z ∈ strip (r+2*d) :=
    move_ball_subset hz (hball z hz)
  have hcoeff : M*k ≤ 4*M*k/η := by
    apply (le_div_iff₀ hη).2
    linarith only [hMk, mul_le_mul_of_nonneg_left hl hMk]
  change LiftOn (r+d) p.W ∧ Changes (r+d) s e (4*M*k/η) V p.W
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro z hz
    have hi : AnalyticAt ℂ (fun x : ℂ => x) z := by
      apply analyticAt_id
    have hag : AnalyticAt ℂ p.g z := by
      change AnalyticAt ℂ (fun x : ℂ => x + w x) z
      exact hi.add (hw.regular.1 z (h12 hz))
    change AnalyticAt ℂ (V ∘ p.g) z
    exact (ha₂ (p.g z) (hg z hz)).comp hag
  · intro z
    change V (z + (period : ℂ) + w (z + (period : ℂ))) =
      V (z + w z) + (period : ℂ)
    rw [hw.regular.2.1 z, add_right_comm z (period : ℂ) (w z),
      hV.period_eq]
  · intro z hz
    change V (conj z + w (conj z)) = conj (V (z + w z))
    rw [hw.regular.2.2 z (h12 hz), ← map_add]
    exact hV.real (p.g z) (h24 (hg z hz))
  · intro z hz
    change ‖V (p.g z) - V z‖ ≤ 4*M*k/η*s*e
    calc
      ‖V (p.g z) - V z‖ ≤ M * ‖p.g z-z‖ :=
        move_value_bound hd hz (hball z hz) ha₂ hb₂
      _ ≤ M * (k*s*e) := mul_le_mul_of_nonneg_left (hmove z hz) hM0
      _ = M*k*s*e := by ring
      _ ≤ 4*M*k/η*s*e :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff hs.le) he.le
  · intro z hz
    have hdw : DifferentiableAt ℂ p.w z :=
      (hw.regular.1 z (h12 hz)).differentiableAt
    have hdV : DifferentiableAt ℂ p.V (p.g z) :=
      (ha₂ (p.g z) (hg z hz)).differentiableAt
    have hid : deriv p.W z - deriv V z =
        deriv V (p.g z) * deriv w z +
          (deriv V (p.g z) - deriv V z) := by
      rw [p.W_deriv z hdV hdw, (p.g_hasDerivAt z hdw).deriv]
      change deriv V (p.g z) * (1 + deriv w z) - deriv V z = _
      ring
    have hchange := phase_change_bound hd ha₃ hb₃ z (p.g z)
      (h12 hz) (hg z hz)
    calc
      ‖deriv p.W z - deriv V z‖ =
          ‖deriv V (p.g z) * deriv w z +
            (deriv V (p.g z) - deriv V z)‖ := by rw [hid]
      _ ≤ ‖deriv V (p.g z) * deriv w z‖ +
          ‖deriv V (p.g z) - deriv V z‖ := norm_add_le _ _
      _ ≤ M * (k*s*e/d) + M/d * (k*s*e) := by
        rw [norm_mul]
        exact add_le_add
          (mul_le_mul (hb₂ (p.g z) (hg z hz)) (hwder z hz)
            (norm_nonneg _) hM0)
          (hchange.trans (mul_le_mul_of_nonneg_left
            (hmove z hz) (div_nonneg hM0 hd.le)))
      _ = 2*M*k/η*e := by
        dsimp only [d]
        field_simp [hs.ne', hη.ne'] <;> ring
      _ ≤ 4*M*k/η*e := by
        apply mul_le_mul_of_nonneg_right _ he.le
        apply div_le_div_of_nonneg_right _ hη.le
        linarith only [hMk]

end TwistBand
