-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.WeightedEuler

/-!
Real-axis separation of the errors in §3.

The estimate is pointwise, with separate constants for the two Taylor
errors of the generating function and the Taylor error of the momentum.
The scalar Taylor estimates are also proved from suitable derivative bounds.

-/

def δ (f V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  V (y + α) - f (V y)

def nabla (α : ℝ) (A : ℝ → ℝ) (y : ℝ) : ℝ :=
  A y - A (y - α)

def E (L₁ L₂ : Plane → ℝ) (V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  deriv V y * (L₁ (V y, V (y + α)) + L₂ (V (y - α), V y))

def A₀ (L₁₂ : Plane → ℝ) (f V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  deriv V y * L₁₂ (V y, f (V y)) * δ f V α y

def R₀ (L₁ L₂ L₁₂ : Plane → ℝ) (f V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  E L₁ L₂ V α y - nabla α (A₀ L₁₂ f V α) y

/-- Scalar first-order Taylor error with prescribed slope `m`. -/
def taylorError (g : ℝ → ℝ) (z w m : ℝ) : ℝ :=
  g w - g z - m * (w - z)

/-- Taylor expansion in the second coordinate of an edge function. -/
def edgeTaylor (G D : Plane → ℝ) (f V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  taylorError (fun X => G (V y, X)) (f (V y)) (V (y + α))
    (D (V y, f (V y)))

def momentumTaylor (γ f V : ℝ → ℝ) (α y : ℝ) : ℝ :=
  taylorError γ (f (V y)) (V (y + α)) (deriv γ (f (V y)))

/-! ### Scalar Taylor estimates -/

/-- Apply the mean value inequality to the function with its linear
part removed. The unordered interval permits either sign of the increment. -/
theorem taylorError_le_of_deriv_bound
    {g : ℝ → ℝ} {z w m C : ℝ}
    (hg : ∀ t ∈ uIcc z w, DifferentiableAt ℝ g t)
    (hb : ∀ t ∈ uIcc z w, |deriv g t - m| ≤ C) :
    |taylorError g z w m| ≤ C * |w - z| := by
  have hd : ∀ t ∈ uIcc z w,
      HasDerivWithinAt (fun r => g r - m * r)
        (deriv g t - m) (uIcc z w) t := by
    intro t ht
    have hm : HasDerivAt (fun r : ℝ => m * r) m t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul m
    exact ((hg t ht).hasDerivAt.sub hm).hasDerivWithinAt
  have hn : ∀ t ∈ uIcc z w, ‖deriv g t - m‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using hb
  have hmv :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => g r - m * r)
      (f' := fun t => deriv g t - m)
      (x := z) (y := w)
      hd hn (convex_uIcc z w) left_mem_uIcc right_mem_uIcc
  have he : taylorError g z w m = (g w - m * w) - (g z - m * z) := by
    unfold taylorError
    ring
  rw [he]
  simpa only [Real.norm_eq_abs] using hmv

/-- A Lipschitz bound on the derivative gives a quadratic Taylor error. -/
theorem taylorError_quadratic
    {g : ℝ → ℝ} {z w m C : ℝ}
    (hg : ∀ t ∈ uIcc z w, DifferentiableAt ℝ g t)
    (hC : 0 ≤ C)
    (hLip : ∀ t ∈ uIcc z w, |deriv g t - m| ≤ C * |t - z|) :
    |taylorError g z w m| ≤ C * (w - z) ^ 2 := by
  calc
    |taylorError g z w m| ≤ C * |w - z| * |w - z| := by
      apply taylorError_le_of_deriv_bound hg
      intro t ht
      exact (hLip t ht).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hC)
    _ = C * (w - z) ^ 2 := by
      rw [mul_assoc, ← sq, sq_abs]

/-- A half-Hölder bound on the derivative gives the exponent 3/2,
including the degenerate case `w = z`. -/
theorem taylorError_three_halves
    {g : ℝ → ℝ} {z w H : ℝ}
    (hg : ∀ t ∈ uIcc z w, DifferentiableAt ℝ g t)
    (hH : 0 ≤ H)
    (hHolder : ∀ t ∈ uIcc z w,
      |deriv g t - deriv g z| ≤ H * |t - z| ^ (1 / 2 : ℝ)) :
    |taylorError g z w (deriv g z)| ≤ H * |w - z| ^ (3 / 2 : ℝ) := by
  calc
    |taylorError g z w (deriv g z)| ≤
        H * |w - z| ^ (1 / 2 : ℝ) * |w - z| := by
      apply taylorError_le_of_deriv_bound hg
      intro t ht
      have hp : |t - z| ^ (1 / 2 : ℝ) ≤ |w - z| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (abs_sub_left_of_mem_uIcc ht) (by norm_num)
      exact (hHolder t ht).trans (mul_le_mul_of_nonneg_left hp hH)
    _ = H * |w - z| ^ (3 / 2 : ℝ) := by
      have hp : |w - z| ^ (3 / 2 : ℝ) =
          |w - z| ^ (1 / 2 : ℝ) * |w - z| ^ (1 : ℝ) :=
        Real.rpow_of_add_eq (abs_nonneg _) (by norm_num) (by norm_num)
      rw [hp, Real.rpow_one, mul_assoc]

/-- The momentum Taylor hypothesis used below follows from the
half-Hölder estimate on `deriv γ`. -/
theorem momentumTaylor_le
    {γ : ℝ → ℝ} {H : ℝ}
    (hγ : Differentiable ℝ γ)
    (hH : 0 ≤ H)
    (hHolder : ∀ z t : ℝ,
      |deriv γ t - deriv γ z| ≤ H * |t - z| ^ (1 / 2 : ℝ))
    (f V : ℝ → ℝ) (α y : ℝ) :
    |momentumTaylor γ f V α y| ≤ H * |δ f V α y| ^ (3 / 2 : ℝ) := by
  unfold momentumTaylor δ
  exact taylorError_three_halves
    (g := γ) (z := f (V y)) (w := V (y + α))
    (fun t _ => hγ t) hH (fun t _ => hHolder (f (V y)) t)

/-! ### Differentiating the graph and successor identities -/

/-- The differential with first and second partial derivatives `a` and `b`. -/
def differential (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ +
    b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem differential_apply (a b u v : ℝ) :
    differential a b (u, v) = a * u + b * v := by
  rfl

/-- Differentiate `L₂ (x, f x) = -γ (f x)`.

The two entries of the differential of `L₂` are supplied explicitly.
In the application they are `L₁₂` and `L₂₂`, respectively. -/
theorem graph_deriv
    {L₂ : Plane → ℝ} {f γ : ℝ → ℝ} {x a b : ℝ}
    (h₂ : ∀ t, L₂ (t, f t) = -γ (f t))
    (hD : HasFDerivAt L₂ (differential a b) (x, f x))
    (hf : DifferentiableAt ℝ f x)
    (hγ : DifferentiableAt ℝ γ (f x)) :
    a + (b + deriv γ (f x)) * deriv f x = 0 := by
  have hc : HasDerivAt (fun t => (t, f t)) (1, deriv f x) x :=
    (hasDerivAt_id' x).prodMk hf.hasDerivAt
  have hleft : HasDerivAt (fun t => L₂ (t, f t))
      (differential a b (1, deriv f x)) x :=
    hD.comp_hasDerivAt x hc
  have hright : HasDerivAt (fun t => -γ (f t))
      (-(deriv γ (f x) * deriv f x)) x :=
    (hγ.hasDerivAt.comp x hf.hasDerivAt).neg
  have he : (fun t => L₂ (t, f t)) = (fun t => -γ (f t)) :=
    funext h₂
  rw [he] at hleft
  have hd := hleft.unique hright
  rw [differential_apply, mul_one] at hd
  rw [add_mul, ← add_assoc, hd, neg_add_cancel]

/-- Differentiate the actual successor error to recover the weight
at the terminal end of the edge. -/
theorem successor_deriv
    {f V : ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hV : Differentiable ℝ V)
    (α y : ℝ) :
    deriv V (y + α) =
      deriv f (V y) * deriv V y + deriv (δ f V α) y := by
  have ht : HasDerivAt (fun t : ℝ => t + α) 1 y :=
    (hasDerivAt_id' y).add_const α
  have hTV : HasDerivAt (fun t => V (t + α))
      (deriv V (y + α) * 1) y :=
    (hV (y + α)).hasDerivAt.comp y ht
  rw [mul_one] at hTV
  have hfV : HasDerivAt (fun t => f (V t))
      (deriv f (V y) * deriv V y) y :=
    (hf (V y)).hasDerivAt.comp y (hV y).hasDerivAt
  have hd : HasDerivAt (δ f V α)
      (deriv V (y + α) - deriv f (V y) * deriv V y) y :=
    hTV.sub hfV
  rw [hd.deriv]
  ring

/-! ### Weighted Taylor cancellation on one edge -/

/-- The scalar linear cancellation.

Here `u = V'`, `v = TV'`, `p = f'(V)`, `e = δ'`, and `d = δ`.
The differentiated graph identity removes the part of `v` equal
to `p * u`. The remaining product contains both `d` and `e`. -/
theorem linear_cancellation
    {a b p u v e : ℝ} (d : ℝ)
    (hc : a + b * p = 0)
    (hv : v = p * u + e) :
    v * (b * d) = -(u * a * d) + b * (d * e) := by
  rw [hv, eq_neg_of_add_eq_zero_left hc]
  ring

/-- Exact scalar expansion at the terminal end of one edge.
The two scalar Taylor errors remain separate. -/
theorem weighted_second
    (g γ : ℝ → ℝ) (z w : ℝ)
    {a b p u v e : ℝ}
    (h₀ : g z = -γ z)
    (hc : a + (b + deriv γ z) * p = 0)
    (hv : v = p * u + e) :
    v * (g w + γ w) =
      -(u * a * (w - z)) +
        (v * taylorError g z w b +
          (b + deriv γ z) * ((w - z) * e) +
          v * taylorError γ z w (deriv γ z)) := by
  have hlin := linear_cancellation (w - z) hc hv
  calc
    v * (g w + γ w) =
        v * ((b + deriv γ z) * (w - z)) +
          v * taylorError g z w b +
          v * taylorError γ z w (deriv γ z) := by
      unfold taylorError
      rw [h₀]
      ring
    _ = _ := by
      rw [hlin]
      ring

variable {L₁ L₂ L₁₂ L₂₂ : Plane → ℝ}
variable {f γ V : ℝ → ℝ}

/-- The initial end of the edge contributes `A₀` and a weighted
quadratic Taylor error. -/
theorem left_edge
    (h₁ : ∀ x, L₁ (x, f x) = γ x)
    (α y : ℝ) :
    deriv V y * (L₁ (V y, V (y + α)) - γ (V y)) =
      A₀ L₁₂ f V α y +
        deriv V y * edgeTaylor L₁ L₁₂ f V α y := by
  unfold A₀ edgeTaylor taylorError δ
  rw [← h₁ (V y)]
  ring

/-- The terminal end contributes `-A₀`, the mixed product and the
two weighted Taylor errors.

The first component of `hD` uses the same mixed partial `L₁₂`
as the expansion of `L₁`. -/
theorem right_edge
    (h₂ : ∀ x, L₂ (x, f x) = -γ (f x))
    (hD : ∀ x, HasFDerivAt L₂
      (differential (L₁₂ (x, f x)) (L₂₂ (x, f x))) (x, f x))
    (hf : Differentiable ℝ f)
    (hγ : Differentiable ℝ γ)
    (hV : Differentiable ℝ V)
    (α y : ℝ) :
    deriv V (y + α) * (L₂ (V y, V (y + α)) + γ (V (y + α))) =
      -A₀ L₁₂ f V α y +
        (deriv V (y + α) * edgeTaylor L₂ L₂₂ f V α y +
          (L₂₂ (V y, f (V y)) + deriv γ (f (V y))) *
            (δ f V α y * deriv (δ f V α) y) +
          deriv V (y + α) * momentumTaylor γ f V α y) := by
  have hc := graph_deriv h₂ (hD (V y)) (hf (V y)) (hγ (f (V y)))
  have hv := successor_deriv hf hV α y
  exact weighted_second (fun X => L₂ (V y, X)) γ
    (f (V y)) (V (y + α)) (h₂ (V y)) hc hv

/-! ### Backward shift and the exact Euler decomposition -/

/-- Shift the terminal contribution back by one edge.
Its momentum and its weight are then evaluated at the same vertex
as those of the initial contribution. -/
theorem backward_shift
    (L₁ L₂ : Plane → ℝ) (γ V : ℝ → ℝ) (α y : ℝ) :
    E L₁ L₂ V α y =
      deriv V y * (L₁ (V y, V (y + α)) - γ (V y)) +
      deriv V (y - α + α) *
        (L₂ (V (y - α), V (y - α + α)) + γ (V (y - α + α))) := by
  unfold E
  rw [sub_add_cancel]
  ring

/-- Exact separation before estimating any of the Taylor errors. -/
theorem separation
    (h₁ : ∀ x, L₁ (x, f x) = γ x)
    (h₂ : ∀ x, L₂ (x, f x) = -γ (f x))
    (hD : ∀ x, HasFDerivAt L₂
      (differential (L₁₂ (x, f x)) (L₂₂ (x, f x))) (x, f x))
    (hf : Differentiable ℝ f)
    (hγ : Differentiable ℝ γ)
    (hV : Differentiable ℝ V)
    (α y : ℝ) :
    E L₁ L₂ V α y =
      nabla α (A₀ L₁₂ f V α) y +
        (deriv V y * edgeTaylor L₁ L₁₂ f V α y +
          (deriv V y * edgeTaylor L₂ L₂₂ f V α (y - α) +
            (L₂₂ (V (y - α), f (V (y - α))) +
              deriv γ (f (V (y - α)))) *
              (δ f V α (y - α) * deriv (δ f V α) (y - α)) +
            deriv V y * momentumTaylor γ f V α (y - α))) := by
  rw [backward_shift L₁ L₂ γ V α y,
    left_edge (L₁₂ := L₁₂) (V := V) h₁ α y,
    right_edge h₂ hD hf hγ hV α (y - α),
    sub_add_cancel]
  unfold nabla
  ring

/-! ### Pointwise estimates -/

theorem abs_sum_bound {a b A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem abs_product_bound {a b A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- The coefficient of the backward difference is linear in `δ`. -/
theorem abs_A₀_le
    {M K : ℝ}
    (hM : ∀ t, |deriv V t| ≤ M)
    (hK : ∀ t, |L₁₂ (V t, f (V t))| ≤ K)
    (α y : ℝ) :
    |A₀ L₁₂ f V α y| ≤ M * K * |δ f V α y| := by
  unfold A₀
  exact abs_product_bound
    (abs_product_bound (hM y) (hK y)) (le_refl |δ f V α y|)

/-- Pointwise remainder estimate with generic scalar Taylor hypotheses.

The outgoing edge carries the first quadratic error. The incoming edge
carries the second quadratic error, the mixed product and the momentum
error of order 3/2. All weights in the shifted formula are `deriv V y`. -/
theorem abs_R₀_le
    {M B C₁ C₂ H α : ℝ}
    (h₁ : ∀ x, L₁ (x, f x) = γ x)
    (h₂ : ∀ x, L₂ (x, f x) = -γ (f x))
    (hD : ∀ x, HasFDerivAt L₂
      (differential (L₁₂ (x, f x)) (L₂₂ (x, f x))) (x, f x))
    (hf : Differentiable ℝ f)
    (hγ : Differentiable ℝ γ)
    (hV : Differentiable ℝ V)
    (hM : ∀ t, |deriv V t| ≤ M)
    (hB : ∀ t, |L₂₂ (V t, f (V t)) + deriv γ (f (V t))| ≤ B)
    (hT₁ : ∀ t, |edgeTaylor L₁ L₁₂ f V α t| ≤ C₁ * (δ f V α t) ^ 2)
    (hT₂ : ∀ t, |edgeTaylor L₂ L₂₂ f V α t| ≤ C₂ * (δ f V α t) ^ 2)
    (hTγ : ∀ t, |momentumTaylor γ f V α t| ≤
      H * |δ f V α t| ^ (3 / 2 : ℝ))
    (y : ℝ) :
    |R₀ L₁ L₂ L₁₂ f V α y| ≤
      M * (C₁ * (δ f V α y) ^ 2) +
        (M * (C₂ * (δ f V α (y - α)) ^ 2) +
          B * |δ f V α (y - α) * deriv (δ f V α) (y - α)| +
          M * (H * |δ f V α (y - α)| ^ (3 / 2 : ℝ))) := by
  unfold R₀
  rw [separation h₁ h₂ hD hf hγ hV α y, add_sub_cancel_left]
  apply abs_sum_bound
  · exact abs_product_bound (hM y) (hT₁ y)
  · apply abs_sum_bound
    · apply abs_sum_bound
      · exact abs_product_bound (hM y) (hT₂ (y - α))
      · exact abs_product_bound (hB (y - α))
          (le_refl |δ f V α (y - α) * deriv (δ f V α) (y - α)|)
    · exact abs_product_bound (hM y) (hTγ (y - α))

/-- The same conclusion with the momentum Taylor hypothesis discharged
using a half-Hölder estimate for `deriv γ`. -/
theorem abs_R₀_le_of_holder
    {M B C₁ C₂ H α : ℝ}
    (h₁ : ∀ x, L₁ (x, f x) = γ x)
    (h₂ : ∀ x, L₂ (x, f x) = -γ (f x))
    (hD : ∀ x, HasFDerivAt L₂
      (differential (L₁₂ (x, f x)) (L₂₂ (x, f x))) (x, f x))
    (hf : Differentiable ℝ f)
    (hγ : Differentiable ℝ γ)
    (hV : Differentiable ℝ V)
    (hM : ∀ t, |deriv V t| ≤ M)
    (hB : ∀ t, |L₂₂ (V t, f (V t)) + deriv γ (f (V t))| ≤ B)
    (hT₁ : ∀ t, |edgeTaylor L₁ L₁₂ f V α t| ≤ C₁ * (δ f V α t) ^ 2)
    (hT₂ : ∀ t, |edgeTaylor L₂ L₂₂ f V α t| ≤ C₂ * (δ f V α t) ^ 2)
    (hH : 0 ≤ H)
    (hHolder : ∀ z t : ℝ,
      |deriv γ t - deriv γ z| ≤ H * |t - z| ^ (1 / 2 : ℝ))
    (y : ℝ) :
    |R₀ L₁ L₂ L₁₂ f V α y| ≤
      M * (C₁ * (δ f V α y) ^ 2) +
        (M * (C₂ * (δ f V α (y - α)) ^ 2) +
          B * |δ f V α (y - α) * deriv (δ f V α) (y - α)| +
          M * (H * |δ f V α (y - α)| ^ (3 / 2 : ℝ))) := by
  exact abs_R₀_le h₁ h₂ hD hf hγ hV hM hB hT₁ hT₂
    (momentumTaylor_le hγ hH hHolder f V α) y

end TwistBand.WeightedEuler
