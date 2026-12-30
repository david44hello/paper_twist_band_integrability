-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.Phase

/-!
Sections 4 and 6. The phase variable and both steps are complex.

The old step is `b` and the new step is `t`. Taking `b = t` gives the
quadratic estimate used in both iterations. Allowing distinct steps also
gives the algebra for starting the parameter disk.

The analytic inputs are stated separately from the identities. In
particular, the Taylor errors below are explicit differences of partial
derivatives of the action. Their estimates, the composition estimates,
and the estimates from the two Fourier divisions are inputs.
-/

abbrev PhaseFn := ℂ → ℂ
abbrev Action := ℂ × ℂ → ℂ

def shift (t : ℂ) (f : PhaseFn) (y : ℂ) : ℂ := f (y + t)

def back (t : ℂ) (f : PhaseFn) (y : ℂ) : ℂ := f (y - t)

def delta (t : ℂ) (f : PhaseFn) (y : ℂ) : ℂ :=
  f (y + t) - f y

def nabla (t : ℂ) (f : PhaseFn) (y : ℂ) : ℂ :=
  f y - f (y - t)

theorem nabla_add (t : ℂ) (f g : PhaseFn) (y : ℂ) :
    nabla t (f + g) y = nabla t f y + nabla t g y := by
  simp only [nabla, Pi.add_apply]
  ring

theorem nabla_sub (t : ℂ) (f g : PhaseFn) (y : ℂ) :
    nabla t (f - g) y = nabla t f y - nabla t g y := by
  simp only [nabla, Pi.sub_apply]
  ring

theorem nabla_const (t c : ℂ) :
    nabla t (fun _ => c) = 0 := by
  funext y
  simp [nabla]

theorem nabla_sub_const (t : ℂ) (f : PhaseFn) (c : ℂ) :
    nabla t (f - fun _ => c) = nabla t f := by
  funext y
  simp only [nabla, Pi.sub_apply]
  ring

theorem nabla_eq_back_delta (t : ℂ) (f : PhaseFn) :
    nabla t f = back t (delta t f) := by
  funext y
  simp [nabla, back, delta]

/-- The sign of the commutator is important for the remainder. -/
theorem weighted_nabla_at (t : ℂ) (u J : PhaseFn) (y : ℂ) :
    u y * nabla t J y =
      nabla t (u * J) y - (u y - u (y - t)) * back t J y := by
  simp only [nabla, back, Pi.mul_apply]
  ring

theorem weighted_nabla (t : ℂ) (u J : PhaseFn) :
    u * nabla t J = nabla t (u * J) - nabla t u * back t J := by
  funext y
  exact weighted_nabla_at t u J y

theorem hasDerivAt_shift (t : ℂ) (f : PhaseFn) (y : ℂ)
    (hf : DifferentiableAt ℂ f (y + t)) :
    HasDerivAt (shift t f) (deriv f (y + t)) y := by
  have ht : HasDerivAt (fun z : ℂ => z + t) 1 y :=
    (hasDerivAt_id' y).add_const t
  have h := hf.hasDerivAt.comp_of_eq y ht rfl
  rw [mul_one] at h
  exact h

theorem deriv_delta_at (t : ℂ) (f : PhaseFn) (y : ℂ)
    (h₀ : DifferentiableAt ℂ f y)
    (h₁ : DifferentiableAt ℂ f (y + t)) :
    deriv (delta t f) y = delta t (deriv f) y := by
  exact ((hasDerivAt_shift t f y h₁).sub h₀.hasDerivAt).deriv

/-! ### The action and its partial derivatives -/

def partial₁ (L : Action) (x z : ℂ) : ℂ :=
  deriv (fun a => L (a,z)) x

def partial₂ (L : Action) (x z : ℂ) : ℂ :=
  deriv (fun b => L (x,b)) z

def mixed (L : Action) (x z : ℂ) : ℂ :=
  deriv (fun u => partial₁ L x u) z

def euler (L : Action) (t : ℂ) (V : PhaseFn) (y : ℂ) : ℂ :=
  deriv V y *
    (partial₁ L (V y) (V (y + t)) +
     partial₂ L (V (y - t)) (V y))

def weight (L : Action) (t : ℂ) (V : PhaseFn) (y : ℂ) : ℂ :=
  deriv V y * deriv V (y + t) * mixed L (V y) (V (y + t))

theorem linear_pair (F : ℂ × ℂ →L[ℂ] ℂ) (u v : ℂ) :
    F (u, v) = u * F (1, 0) + v * F (0, 1) := by
  have h : (u, v) =
      u • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by
    apply Prod.ext <;> simp
  rw [h, map_add, map_smul, map_smul]
  rfl

/-- Differentiating a backward difference with a moving step produces
the positive shifted spatial derivative. The first coordinate is the
parameter and the second coordinate is the phase. -/
theorem partials_at {L : Action} {x z : ℂ} (h : DifferentiableAt ℂ L (x,z)) :
    partial₁ L x z = fderiv ℂ L (x,z) (1,0) ∧
    partial₂ L x z = fderiv ℂ L (x,z) (0,1) := by
  have h₁ : HasDerivAt (fun a : ℂ => (a,z)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x z)
  have h₂ : HasDerivAt (fun b : ℂ => (x,b)) (0,1) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id' z)
  exact ⟨(h.hasFDerivAt.comp_hasDerivAt x h₁).deriv, (h.hasFDerivAt.comp_hasDerivAt z h₂).deriv⟩

theorem moving_nabla_hasDerivAt (F : Action) (t y : ℂ)
    (h₀ : DifferentiableAt ℂ F (t, y))
    (h₁ : DifferentiableAt ℂ F (t, y - t)) :
    HasDerivAt
      (fun u : ℂ => nabla u (fun z => F (u, z)) y)
      (nabla t (fun z => partial₁ F t z) y + partial₂ F t (y - t)) t := by
  have ha : HasDerivAt (fun u : ℂ => (u, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hb : HasDerivAt (fun u : ℂ => y - u) (0 - 1 : ℂ) t :=
    (hasDerivAt_const t y).sub (hasDerivAt_id' t)
  have hc : HasDerivAt (fun u : ℂ => (u, y - u)) (1, 0 - 1) t :=
    (hasDerivAt_id' t).prodMk hb
  have h := (h₀.hasFDerivAt.comp_hasDerivAt_of_eq t ha rfl).sub
    (h₁.hasFDerivAt.comp_hasDerivAt_of_eq t hc rfl)
  have he :
      nabla t (fun z => partial₁ F t z) y + partial₂ F t (y - t) =
        fderiv ℂ F (t, y) (1, 0) -
        fderiv ℂ F (t, y - t) (1, 0 - 1) := by
    rw [linear_pair (fderiv ℂ F (t, y - t)) 1 (0 - 1)]
    simp only [nabla, (partials_at h₀).1, (partials_at h₁).1, (partials_at h₁).2]
    ring
  rw [he]
  exact h

/-! ### A finite change of phase -/

structure Step where
  L : Action
  b : ℂ
  t : ℂ
  V : PhaseFn
  w : PhaseFn
  A : PhaseFn
  R : PhaseFn

namespace Step

variable (p : Step)

def g (y : ℂ) : ℂ := y + p.w y

def W : PhaseFn := p.V ∘ p.g

def a : PhaseFn := weight p.L p.b p.V

/-- Forward displacement relative to the old step. -/
def D (y : ℂ) : ℂ := delta p.t p.w y + (p.t - p.b)

theorem D_same (h : p.b = p.t) :
    p.D = delta p.t p.w := by
  funext y
  simp [D, h]

theorem D_start (Z : PhaseFn)
    (hw : ∀ y, p.w y = (p.t - p.b) * Z y) (y : ℂ) :
    p.D y = (p.t - p.b) * (1 + delta p.t Z y) := by
  simp only [D, delta, hw]
  ring

theorem forward_neighbor (y : ℂ) :
    p.g (y + p.t) = p.g y + p.b + p.D y := by
  unfold g D delta
  ring

theorem backward_neighbor (y : ℂ) :
    p.g (y - p.t) = p.g y - p.b - p.D (y - p.t) := by
  simp only [g, D, delta, sub_add_cancel]
  ring

theorem backward_argument (y : ℂ) :
    p.g y - p.b = p.g (y - p.t) + p.D (y - p.t) := by
  rw [p.backward_neighbor y]
  ring

theorem g_hasDerivAt (y : ℂ) (hw : DifferentiableAt ℂ p.w y) :
    HasDerivAt p.g (1 + deriv p.w y) y := by
  exact (hasDerivAt_id' y).add hw.hasDerivAt

theorem W_deriv (y : ℂ)
    (hV : DifferentiableAt ℂ p.V (p.g y))
    (hw : DifferentiableAt ℂ p.w y) :
    deriv p.W y = deriv p.V (p.g y) * deriv p.g y := by
  exact deriv_comp y hV (p.g_hasDerivAt y hw).differentiableAt

/-- The constant change of step has zero phase derivative. -/
theorem deriv_D (y : ℂ)
    (hw : DifferentiableAt ℂ p.w y)
    (hm : DifferentiableAt ℂ p.w (y - p.t)) :
    deriv p.g y - deriv p.g (y - p.t) =
      back p.t (deriv p.D) y := by
  have hwt : DifferentiableAt ℂ p.w (y - p.t + p.t) := by
    rwa [sub_add_cancel]
  have hs : HasDerivAt (shift p.t p.w) (deriv p.w y) (y - p.t) := by
    simpa only [sub_add_cancel] using
      hasDerivAt_shift p.t p.w (y - p.t) hwt
  have hd : HasDerivAt p.D (deriv p.w y - deriv p.w (y - p.t))
      (y - p.t) :=
    (hs.sub hm.hasDerivAt).add_const (p.t - p.b)
  unfold back
  rw [(p.g_hasDerivAt y hw).deriv,
      (p.g_hasDerivAt (y - p.t) hm).deriv, hd.deriv]
  ring

theorem commute_deriv (J : PhaseFn) (y : ℂ)
    (hw : DifferentiableAt ℂ p.w y)
    (hm : DifferentiableAt ℂ p.w (y - p.t)) :
    deriv p.g y * nabla p.t J y =
      nabla p.t (deriv p.g * J) y -
        back p.t (deriv p.D) y * back p.t J y := by
  rw [weighted_nabla_at, p.deriv_D y hw hm]

/-- Only the old equation and local differentiability are required for
the exact identity. No extension of the equation outside its strip is
required. -/
structure InputAt (y : ℂ) : Prop where
  dw : DifferentiableAt ℂ p.w y
  dm : DifferentiableAt ℂ p.w (y - p.t)
  dv : DifferentiableAt ℂ p.V (p.g y)
  pair :
    euler p.L p.b p.V (p.g y) =
      nabla p.b p.A (p.g y) + p.R (p.g y)

/-- Taylor remainder in the forward neighboring phase, including V'
at the central phase. -/
def forwardRem (y : ℂ) : ℂ :=
  deriv p.V (p.g y) *
    (partial₁ p.L (p.V (p.g y)) (p.V (p.g y + p.b + p.D y)) -
     partial₁ p.L (p.V (p.g y)) (p.V (p.g y + p.b)) -
     deriv p.V (p.g y + p.b) *
       mixed p.L (p.V (p.g y)) (p.V (p.g y + p.b)) * p.D y)

/-- The displacement in the backward neighboring phase is negative.
The mixed partial is written in the same order as in the weight. -/
def backwardRem (y : ℂ) : ℂ :=
  deriv p.V (p.g y) *
    (partial₂ p.L (p.V (p.g y - p.b - p.D (y - p.t))) (p.V (p.g y)) -
     partial₂ p.L (p.V (p.g y - p.b)) (p.V (p.g y)) +
     deriv p.V (p.g y - p.b) *
       mixed p.L (p.V (p.g y - p.b)) (p.V (p.g y)) * p.D (y - p.t))

/-- Exact Taylor decomposition. The estimates of the explicit
remainders are supplied later. -/
theorem taylor_at (y : ℂ)
    (hV : DifferentiableAt ℂ p.V (p.g y))
    (hw : DifferentiableAt ℂ p.w y) :
    euler p.L p.t p.W y =
      deriv p.g y *
        (euler p.L p.b p.V (p.g y) +
          p.a (p.g y) * p.D y -
          p.a (p.g y - p.b) * p.D (y - p.t) +
          (p.forwardRem y + p.backwardRem y)) := by
  unfold euler
  rw [p.W_deriv y hV hw]
  simp only [W, Function.comp_apply, p.forward_neighbor y,
    p.backward_neighbor y, a, weight, forwardRem, backwardRem,
    sub_add_cancel]
  ring

/-- The difference between evaluating at the new backward phase and
at the backward translate of the new central phase. -/
def mismatch (f : PhaseFn) (y : ℂ) : ℂ :=
  f (p.g (y - p.t)) - f (p.g y - p.b)

theorem mismatch_eq (f : PhaseFn) (y : ℂ) :
    p.mismatch f y =
      f (p.g (y - p.t)) -
      f (p.g (y - p.t) + back p.t p.D y) := by
  unfold mismatch back
  rw [p.backward_argument y]

def J : PhaseFn :=
  (p.A ∘ p.g) + (p.a ∘ p.g) * p.D

/-- The two Taylor errors and the two changes of backward argument. -/
def Q : PhaseFn :=
  p.forwardRem + p.backwardRem + p.mismatch p.A +
    p.mismatch p.a * back p.t p.D

theorem regroup_at (y : ℂ) :
    nabla p.b p.A (p.g y) + p.R (p.g y) +
        p.a (p.g y) * p.D y -
        p.a (p.g y - p.b) * p.D (y - p.t) +
        (p.forwardRem y + p.backwardRem y) =
      nabla p.t p.J y + p.R (p.g y) + p.Q y := by
  simp only [nabla, J, Q, mismatch, back, Pi.add_apply,
    Pi.mul_apply, Function.comp_apply]
  ring

theorem transport_at (y : ℂ) (h : p.InputAt y) :
    euler p.L p.t p.W y =
      nabla p.t (deriv p.g * p.J) y +
        deriv p.g y * p.R (p.g y) +
        deriv p.g y * p.Q y -
        back p.t (deriv p.D) y * back p.t p.J y := by
  rw [p.taylor_at y h.dv h.dw, h.pair, p.regroup_at y,
    mul_add, mul_add, p.commute_deriv p.J y h.dw h.dm]
  ring

/-- Quadratic flux correction. -/
def X : PhaseFn :=
  deriv p.g * p.J - (p.A + p.a * p.D)

/-- Quadratic remainder, including the commutator. -/
def Y : PhaseFn :=
  deriv p.g * (p.R ∘ p.g) - p.R +
    deriv p.g * p.Q - back p.t (deriv p.D) * back p.t p.J

theorem X_split :
    p.X =
      (deriv p.g - 1) * p.J + ((p.A ∘ p.g) - p.A) +
        ((p.a ∘ p.g) - p.a) * p.D := by
  funext y
  simp only [X, J, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.one_apply, Function.comp_apply]
  ring

theorem Y_split :
    p.Y =
      deriv p.g * ((p.R ∘ p.g) - p.R) +
        (deriv p.g - 1) * p.R +
        deriv p.g * p.Q - back p.t (deriv p.D) * back p.t p.J := by
  funext y
  simp only [Y, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.one_apply, Function.comp_apply]
  ring

theorem flux_eq :
    p.A + p.a * p.D + p.X = deriv p.g * p.J := by
  unfold X
  abel

/-- The quadratic decomposition, pointwise on the restricted domain. -/
theorem quadratic_at (y : ℂ) (h : p.InputAt y) :
    euler p.L p.t p.W y =
      nabla p.t (p.A + p.a * p.D + p.X) y + p.R y + p.Y y := by
  rw [p.transport_at y h, p.flux_eq]
  simp only [Y, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Function.comp_apply]
  ring

theorem quadratic_on (U : Set ℂ) (h : ∀ y ∈ U, p.InputAt y) :
    EqOn (euler p.L p.t p.W)
      (nabla p.t (p.A + p.a * p.D + p.X) + p.R + p.Y) U := by
  intro y hy
  exact p.quadratic_at y (h y hy)

theorem quadratic (h : ∀ y, p.InputAt y) :
    euler p.L p.t p.W =
      nabla p.t (p.A + p.a * p.D + p.X) + p.R + p.Y := by
  funext y
  exact p.quadratic_at y (h y)

theorem quadratic_same_at (y : ℂ) (h : p.InputAt y)
    (hb : p.b = p.t) :
    euler p.L p.t p.W y =
      nabla p.t (p.A + p.a * delta p.t p.w + p.X) y +
        p.R y + p.Y y := by
  rw [← p.D_same hb]
  exact p.quadratic_at y h

/-- At the start of the parameter disk an arbitrary constant can be
removed from the transported flux. In particular one can take
`c = (t - b) / mean (1 / a₀)`. -/
theorem start_at (c y : ℂ) (h : p.InputAt y) :
    euler p.L p.t p.W y =
      nabla p.t (deriv p.g * p.J - fun _ => c) y +
        (p.R + p.Y) y := by
  rw [nabla_sub_const, p.quadratic_at y h, p.flux_eq]
  simp only [Pi.add_apply]
  ring

end Step

/-! ### The normalized phase mean and the division constant -/

def TraceInt (f : PhaseFn) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x : ℂ)) volume 0 period

def phaseMean (f : PhaseFn) : ℂ :=
  (period : ℂ)⁻¹ * ∫ x in (0 : ℝ)..period, f (x : ℂ)

theorem mean_add {f g : PhaseFn} (hf : TraceInt f) (hg : TraceInt g) :
    phaseMean (f + g) = phaseMean f + phaseMean g := by
  unfold TraceInt at hf hg
  simp only [phaseMean, Pi.add_apply, intervalIntegral.integral_add hf hg,
    mul_add]

theorem mean_sub {f g : PhaseFn} (hf : TraceInt f) (hg : TraceInt g) :
    phaseMean (f - g) = phaseMean f - phaseMean g := by
  unfold TraceInt at hf hg
  simp only [phaseMean, Pi.sub_apply, intervalIntegral.integral_sub hf hg,
    mul_sub]

theorem mean_const_mul (c : ℂ) (f : PhaseFn) :
    phaseMean (fun y => c * f y) = c * phaseMean f := by
  unfold phaseMean
  rw [intervalIntegral.integral_const_mul]
  ring

theorem mean_const (c : ℂ) :
    phaseMean (fun _ => c) = c := by
  have hp : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (by norm_num) Real.pi_pos.ne'
  have hp' : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp
  unfold phaseMean
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    ← mul_assoc, inv_mul_cancel₀ hp', one_mul]

/-- A complex translation preserves the mean on a periodic holomorphic
strip. The vertical edges of the Cauchy rectangle cancel. -/
theorem mean_shift (z : ℂ) (f : PhaseFn)
    (hp : Function.Periodic f (period : ℂ))
    (hd : DifferentiableOn ℂ f {w : ℂ | w.im ∈ uIcc 0 z.im}) :
    phaseMean (shift z f) = phaseMean f := by
  let F : ℝ → ℂ := fun x => f ((x : ℂ) + (z.im : ℂ) * Complex.I)
  have hper : Function.Periodic F period := by
    intro x
    dsimp [F]
    rw [Complex.ofReal_add, add_right_comm, hp]
  have hhor :
      (∫ x in (0 : ℝ)..period, F (x + z.re)) =
        ∫ x in (0 : ℝ)..period, F x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add,
      add_comm period z.re]
    simpa only [zero_add] using hper.intervalIntegral_add_eq z.re 0
  have hv : ∀ y : ℝ,
      f ((period : ℂ) + (y : ℂ) * Complex.I) =
        f ((y : ℂ) * Complex.I) := by
    intro y
    rw [add_comm, hp]
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f 0 ⟨period, z.im⟩ (hd.mono (by
      intro w hw
      exact hw.2))
  change
    (∫ x in (0 : ℝ)..period,
      f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
    (∫ x in (0 : ℝ)..period, F x) +
    Complex.I • (∫ y in (0 : ℝ)..z.im,
      f ((period : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y in (0 : ℝ)..z.im,
      f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 at hr
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, hv,
    add_sub_cancel_right] at hr
  have hF : (fun x : ℝ => shift z f (x : ℂ)) =
      (fun x : ℝ => F (x + z.re)) := by
    funext x
    dsimp [shift, F]
    rw [Complex.ofReal_add, add_assoc, Complex.re_add_im]
  unfold phaseMean
  rw [hF, hhor]
  exact congrArg (fun v : ℂ => (period : ℂ)⁻¹ * v)
    (sub_eq_zero.mp hr).symm

theorem mean_back (t : ℂ) (f : PhaseFn)
    (hp : Function.Periodic f (period : ℂ))
    (hd : DifferentiableOn ℂ f {w : ℂ | w.im ∈ uIcc 0 (-t).im}) :
    phaseMean (back t f) = phaseMean f := by
  have h : back t f = shift (-t) f := by
    funext y
    simp only [back, shift, sub_eq_add_neg]
  rw [h]
  exact mean_shift (-t) f hp hd

theorem mean_nabla (t : ℂ) (f : PhaseFn)
    (hf : TraceInt f) (hm : TraceInt (back t f))
    (hp : Function.Periodic f (period : ℂ))
    (hd : DifferentiableOn ℂ f {w : ℂ | w.im ∈ uIcc 0 (-t).im}) :
    phaseMean (nabla t f) = 0 := by
  change phaseMean (f - back t f) = 0
  rw [mean_sub hf hm, mean_back t f hp hd, sub_self]

theorem mean_delta (t : ℂ) (f : PhaseFn)
    (hf : TraceInt f) (hp' : TraceInt (shift t f))
    (hp : Function.Periodic f (period : ℂ))
    (hd : DifferentiableOn ℂ f {w : ℂ | w.im ∈ uIcc 0 t.im}) :
    phaseMean (delta t f) = 0 := by
  change phaseMean (shift t f - f) = 0
  rw [mean_sub hp' hf, mean_shift t f hp hd, sub_self]

def divisionQuotient (a A H : PhaseFn) (c : ℂ) (y : ℂ) : ℂ :=
  (H y - A y + c) / a y

def divisionConstant (a A H : PhaseFn) : ℂ :=
  -phaseMean ((H - A) / a) / phaseMean ((1 : PhaseFn) / a)

def divisionTarget (a A H : PhaseFn) : PhaseFn :=
  divisionQuotient a A H (divisionConstant a A H)

theorem quotient_split (a A H : PhaseFn) (c : ℂ) :
    divisionQuotient a A H c =
      (H - A) / a + (fun y => c * ((1 : PhaseFn) / a) y) := by
  funext y
  change (H y - A y + c) / a y = (H y - A y) / a y + c * (1 / a y)
  rw [add_div, mul_one_div]

theorem mean_quotient (a A H : PhaseFn) (c : ℂ)
    (hn : TraceInt ((H - A) / a))
    (ha : TraceInt ((1 : PhaseFn) / a)) :
    phaseMean (divisionQuotient a A H c) =
      phaseMean ((H - A) / a) + c * phaseMean ((1 : PhaseFn) / a) := by
  have hc : TraceInt (fun y => c * ((1 : PhaseFn) / a) y) := by
    unfold TraceInt at ha ⊢
    exact ha.const_mul c
  rw [quotient_split, mean_add hn hc, mean_const_mul]

/-- The zero-mean constraint determines the constant uniquely. -/
theorem mean_quotient_zero_iff (a A H : PhaseFn) (c : ℂ)
    (hn : TraceInt ((H - A) / a))
    (ha : TraceInt ((1 : PhaseFn) / a))
    (hne : phaseMean ((1 : PhaseFn) / a) ≠ 0) :
    phaseMean (divisionQuotient a A H c) = 0 ↔
      c = divisionConstant a A H := by
  rw [mean_quotient a A H c hn ha]
  unfold divisionConstant
  rw [eq_div_iff hne]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem divisionTarget_mean_zero (a A H : PhaseFn)
    (hn : TraceInt ((H - A) / a))
    (ha : TraceInt ((1 : PhaseFn) / a))
    (hne : phaseMean ((1 : PhaseFn) / a) ≠ 0) :
    phaseMean (divisionTarget a A H) = 0 := by
  exact (mean_quotient_zero_iff a A H (divisionConstant a A H)
    hn ha hne).mpr rfl

theorem divisionTarget_mean_zero_of_re (a A H : PhaseFn)
    (hn : TraceInt ((H - A) / a))
    (ha : TraceInt ((1 : PhaseFn) / a))
    (hpos : 0 < (phaseMean ((1 : PhaseFn) / a)).re) :
    phaseMean (divisionTarget a A H) = 0 := by
  apply divisionTarget_mean_zero a A H hn ha
  intro h
  rw [h] at hpos
  exact lt_irrefl _ hpos

theorem quotient_balance (a A H : PhaseFn) (c y : ℂ)
    (ha : a y ≠ 0) :
    A y + a y * divisionQuotient a A H c y = H y + c := by
  unfold divisionQuotient
  rw [mul_div_cancel₀ _ ha]
  ring

/-- The additive constant in the first division has no effect on the
normalized target. -/
theorem divisionTarget_unique (a A H : PhaseFn) (D : PhaseFn) (c : ℂ)
    (hn : TraceInt ((H - A) / a))
    (hi : TraceInt ((1 : PhaseFn) / a))
    (hne : phaseMean ((1 : PhaseFn) / a) ≠ 0)
    (ha : ∀ y, a y ≠ 0)
    (hD : phaseMean D = 0)
    (hflux : ∀ y, A y + a y * D y = H y + c) :
    D = divisionTarget a A H := by
  have he : D = divisionQuotient a A H c := by
    funext y
    unfold divisionQuotient
    rw [eq_div_iff (ha y)]
    linear_combination hflux y
  have hc : c = divisionConstant a A H := by
    apply (mean_quotient_zero_iff a A H c hn hi hne).mp
    rw [← he]
    exact hD
  rw [he, hc]
  rfl

/-! ### The update with approximate and exact divisions -/

namespace Step

variable (p : Step)

def B (H : PhaseFn) : PhaseFn := divisionTarget p.a p.A H

def newA (H : PhaseFn) : PhaseFn :=
  p.a * (p.D - p.B H) + p.X

def newR (H : PhaseFn) : PhaseFn :=
  nabla p.t H + p.R + p.Y

theorem B_mean_zero (H : PhaseFn)
    (hn : TraceInt ((H - p.A) / p.a))
    (ha : TraceInt ((1 : PhaseFn) / p.a))
    (hne : phaseMean ((1 : PhaseFn) / p.a) ≠ 0) :
    phaseMean (p.B H) = 0 :=
  divisionTarget_mean_zero p.a p.A H hn ha hne

theorem balance_at (H : PhaseFn) (y : ℂ) (ha : p.a y ≠ 0) :
    p.A y + p.a y * p.B H y =
      H y + divisionConstant p.a p.A H :=
  quotient_balance p.a p.A H (divisionConstant p.a p.A H) y ha

theorem balance_nabla_at (H : PhaseFn) (y : ℂ)
    (ha : p.a y ≠ 0) (hm : p.a (y - p.t) ≠ 0) :
    nabla p.t (p.A + p.a * p.B H) y = nabla p.t H y := by
  simp only [nabla, Pi.add_apply, Pi.mul_apply]
  rw [p.balance_at H y ha, p.balance_at H (y - p.t) hm]
  ring

/-- The linear flux splits into the first solution, its constant,
and the residual of the second division. -/
theorem flux_update_at (H : PhaseFn) (y : ℂ) (ha : p.a y ≠ 0) :
    (p.A + p.a * p.D + p.X) y =
      H y + divisionConstant p.a p.A H + p.newA H y := by
  simp only [newA, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  linear_combination p.balance_at H y ha

theorem flux_update_nabla_at (H : PhaseFn) (y : ℂ)
    (ha : p.a y ≠ 0) (hm : p.a (y - p.t) ≠ 0) :
    nabla p.t (p.A + p.a * p.D + p.X) y =
      nabla p.t H y + nabla p.t (p.newA H) y := by
  unfold nabla
  rw [p.flux_update_at H y ha, p.flux_update_at H (y - p.t) hm]
  ring

/-- The variable-step update uses precisely the two division residuals.
Neither of the divisions is required to be exact. -/
theorem update_at (H : PhaseFn) (y : ℂ) (h : p.InputAt y)
    (ha : p.a y ≠ 0) (hm : p.a (y - p.t) ≠ 0) :
    euler p.L p.t p.W y =
      nabla p.t (p.newA H) y + p.newR H y := by
  rw [p.quadratic_at y h, p.flux_update_nabla_at H y ha hm]
  simp only [newR, Pi.add_apply]
  ring

theorem update_on (H : PhaseFn) (U : Set ℂ)
    (h : ∀ y ∈ U, p.InputAt y)
    (ha : ∀ y ∈ U, p.a y ≠ 0)
    (hm : ∀ y ∈ U, p.a (y - p.t) ≠ 0) :
    EqOn (euler p.L p.t p.W)
      (nabla p.t (p.newA H) + p.newR H) U := by
  intro y hy
  exact p.update_at H y (h y hy) (ha y hy) (hm y hy)

theorem update (H : PhaseFn)
    (h : ∀ y, p.InputAt y) (ha : ∀ y, p.a y ≠ 0) :
    euler p.L p.t p.W =
      nabla p.t (p.newA H) + p.newR H := by
  funext y
  exact p.update_at H y (h y) (ha y) (ha (y - p.t))

/-- Exact cancellation before the nonlinear errors are added. -/
theorem cancel_at (H : PhaseFn) (y : ℂ)
    (ha : p.a y ≠ 0) (hm : p.a (y - p.t) ≠ 0)
    (hH : nabla p.t H y = -p.R y)
    (hD : p.D y = p.B H y)
    (hDm : p.D (y - p.t) = p.B H (y - p.t)) :
    nabla p.t (p.A + p.a * p.D) y + p.R y = 0 := by
  have he : nabla p.t (p.A + p.a * p.D) y =
      nabla p.t (p.A + p.a * p.B H) y := by
    simp only [nabla, Pi.add_apply, Pi.mul_apply, hD, hDm]
  rw [he, p.balance_nabla_at H y ha hm, hH, neg_add_cancel]

theorem cancel (H : PhaseFn)
    (ha : ∀ y, p.a y ≠ 0)
    (hH : nabla p.t H = -p.R)
    (hD : p.D = p.B H) :
    nabla p.t (p.A + p.a * p.D) + p.R = 0 := by
  funext y
  exact p.cancel_at H y (ha y) (ha (y - p.t))
    (congrFun hH y) (congrFun hD y) (congrFun hD (y - p.t))

theorem newA_exact (H : PhaseFn) (hD : p.D = p.B H) :
    p.newA H = p.X := by
  unfold newA
  rw [hD, sub_self, mul_zero, zero_add]

theorem newR_exact (H : PhaseFn) (hH : nabla p.t H = -p.R) :
    p.newR H = p.Y := by
  unfold newR
  rw [hH, neg_add_cancel, zero_add]

/-- Section 6, local version with exact divisions. -/
theorem fixed_update_at (H : PhaseFn) (y : ℂ)
    (hb : p.b = p.t) (h : p.InputAt y)
    (ha : p.a y ≠ 0) (hm : p.a (y - p.t) ≠ 0)
    (hH : nabla p.t H y = -p.R y)
    (hD : delta p.t p.w y = p.B H y)
    (hDm : delta p.t p.w (y - p.t) = p.B H (y - p.t)) :
    euler p.L p.t p.W y = nabla p.t p.X y + p.Y y := by
  have hd : p.D y = p.B H y := by
    rw [p.D_same hb, hD]
  have hdm : p.D (y - p.t) = p.B H (y - p.t) := by
    rw [p.D_same hb, hDm]
  have hc := p.cancel_at H y ha hm hH hd hdm
  rw [p.quadratic_at y h, nabla_add]
  linear_combination hc

theorem fixed_update (H : PhaseFn)
    (hb : p.b = p.t)
    (h : ∀ y, p.InputAt y) (ha : ∀ y, p.a y ≠ 0)
    (hH : nabla p.t H = -p.R)
    (hD : delta p.t p.w = p.B H) :
    euler p.L p.t p.W = nabla p.t p.X + p.Y := by
  have hd : p.D = p.B H := (p.D_same hb).trans hD
  rw [p.update H h ha, p.newA_exact H hd, p.newR_exact H hH]

end Step

/-- A parameterized version of the update on an arbitrary joint
domain. All functions in a step may depend on the parameter. -/
theorem variable_update (P : ℂ → Step) (H : ℂ → PhaseFn)
    (U : Set (ℂ × ℂ))
    (ht : ∀ t, (P t).t = t)
    (h : ∀ z ∈ U, (P z.1).InputAt z.2)
    (ha : ∀ z ∈ U, (P z.1).a z.2 ≠ 0)
    (hm : ∀ z ∈ U, (P z.1).a (z.2 - z.1) ≠ 0) :
    EqOn
      (fun z : ℂ × ℂ => euler (P z.1).L z.1 (P z.1).W z.2)
      (fun z : ℂ × ℂ =>
        nabla z.1 ((P z.1).newA (H z.1)) z.2 +
          (P z.1).newR (H z.1) z.2) U := by
  intro z hz
  have hm' : (P z.1).a (z.2 - (P z.1).t) ≠ 0 := by
    rw [ht z.1]
    exact hm z hz
  have he := (P z.1).update_at (H z.1) z.2 (h z hz) (ha z hz) hm'
  rw [ht z.1] at he
  exact he

/-! ### Euler mean identity and preservation of the zero mean -/

def actionPath (L : Action) (t : ℂ) (V : PhaseFn) (y : ℂ) : ℂ :=
  L (V y, V (y + t))

def outgoing (L : Action) (t : ℂ) (V : PhaseFn) (y : ℂ) : ℂ :=
  deriv V (y + t) * partial₂ L (V y) (V (y + t))

/-- The derivative of the action density is the Euler expression plus
a periodic backward difference. -/
theorem actionPath_hasDerivAt (L : Action) (t : ℂ) (V : PhaseFn) (y : ℂ)
    (hL : DifferentiableAt ℂ L (V y, V (y + t)))
    (h₀ : DifferentiableAt ℂ V y)
    (h₁ : DifferentiableAt ℂ V (y + t)) :
    HasDerivAt (actionPath L t V)
      (euler L t V y + nabla t (outgoing L t V) y) y := by
  have hs := hasDerivAt_shift t V y h₁
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq y
    (h₀.hasDerivAt.prodMk hs) rfl
  rw [linear_pair] at h
  have he : euler L t V y + nabla t (outgoing L t V) y =
      deriv V y * partial₁ L (V y) (V (y + t)) +
      deriv V (y + t) * partial₂ L (V y) (V (y + t)) := by
    simp only [euler, nabla, outgoing, sub_add_cancel]
    ring
  rw [he, (partials_at hL).1, (partials_at hL).2]
  exact h

/-- Analytic conditions for the Euler mean identity. The endpoint
condition is periodicity of the action density over one period.
No mean condition on the Euler expression is included. -/
structure EulerMeanData (L : Action) (t : ℂ) (V : PhaseFn) : Prop where
  diffL : ∀ x ∈ uIcc (0 : ℝ) period,
    DifferentiableAt ℂ L (V (x : ℂ), V ((x : ℂ) + t))
  diffV : ∀ x ∈ uIcc (0 : ℝ) period,
    DifferentiableAt ℂ V (x : ℂ)
  diffShift : ∀ x ∈ uIcc (0 : ℝ) period,
    DifferentiableAt ℂ V ((x : ℂ) + t)
  closes :
    actionPath L t V (period : ℂ) = actionPath L t V ((0 : ℝ) : ℂ)
  periodic : Function.Periodic (outgoing L t V) (period : ℂ)
  holo : DifferentiableOn ℂ (outgoing L t V)
    {w : ℂ | w.im ∈ uIcc 0 (-t).im}
  intEuler : TraceInt (euler L t V)
  intOut : TraceInt (outgoing L t V)
  intBack : TraceInt (back t (outgoing L t V))

theorem traceInt_nabla (t : ℂ) (f : PhaseFn)
    (hf : TraceInt f) (hm : TraceInt (back t f)) :
    TraceInt (nabla t f) := by
  unfold TraceInt at *
  exact hf.sub hm

theorem euler_mean_zero (L : Action) (t : ℂ) (V : PhaseFn)
    (h : EulerMeanData L t V) :
    phaseMean (euler L t V) = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) period,
      HasDerivAt (fun r : ℝ => actionPath L t V (r : ℂ))
        ((euler L t V + nabla t (outgoing L t V)) (x : ℂ)) x := by
    intro x hx
    exact (actionPath_hasDerivAt L t V (x : ℂ)
      (h.diffL x hx) (h.diffV x hx) (h.diffShift x hx)).comp_ofReal
  have hn := traceInt_nabla t (outgoing L t V) h.intOut h.intBack
  have hi : TraceInt (euler L t V + nabla t (outgoing L t V)) := by
    have hi₁ := h.intEuler
    unfold TraceInt at hi₁ hn ⊢
    exact hi₁.add hn
  have hzero :
      phaseMean (euler L t V + nabla t (outgoing L t V)) = 0 := by
    unfold phaseMean
    unfold TraceInt at hi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      h.closes, sub_self, mul_zero]
  rw [mean_add h.intEuler hn,
    mean_nabla t (outgoing L t V) h.intOut h.intBack h.periodic h.holo,
    add_zero] at hzero
  exact hzero

/-- The flux need only be periodic and holomorphic on the strip
between the integration row and its backward translate. -/
structure FluxMeanData (t : ℂ) (A : PhaseFn) : Prop where
  periodic : Function.Periodic A (period : ℂ)
  holo : DifferentiableOn ℂ A {w : ℂ | w.im ∈ uIcc 0 (-t).im}
  intA : TraceInt A
  intBack : TraceInt (back t A)

theorem pair_mean_zero (L : Action) (t : ℂ) (V A R : PhaseFn)
    (he : EulerMeanData L t V)
    (ha : FluxMeanData t A)
    (hr : TraceInt R)
    (hpair : ∀ x ∈ uIcc (0 : ℝ) period,
      euler L t V (x : ℂ) = nabla t A (x : ℂ) + R (x : ℂ)) :
    phaseMean R = 0 := by
  have hi := traceInt_nabla t A ha.intA ha.intBack
  have hm : phaseMean (euler L t V) = phaseMean (nabla t A + R) := by
    unfold phaseMean
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    exact hpair x hx
  rw [euler_mean_zero L t V he, mean_add hi hr,
    mean_nabla t A ha.intA ha.intBack ha.periodic ha.holo,
    zero_add] at hm
  exact hm.symm

namespace Step

variable (p : Step)

theorem newR_mean_zero (H : PhaseFn)
    (he : EulerMeanData p.L p.t p.W)
    (hf : FluxMeanData p.t (p.newA H))
    (hr : TraceInt (p.newR H))
    (h : ∀ x ∈ uIcc (0 : ℝ) period, p.InputAt (x : ℂ))
    (ha : ∀ x ∈ uIcc (0 : ℝ) period, p.a (x : ℂ) ≠ 0)
    (hm : ∀ x ∈ uIcc (0 : ℝ) period, p.a ((x : ℂ) - p.t) ≠ 0) :
    phaseMean (p.newR H) = 0 := by
  apply pair_mean_zero p.L p.t p.W (p.newA H) (p.newR H) he hf hr
  intro x hx
  exact p.update_at H (x : ℂ) (h x hx) (ha x hx) (hm x hx)

theorem fixed_Y_mean_zero (H : PhaseFn)
    (hb : p.b = p.t)
    (he : EulerMeanData p.L p.t p.W)
    (hf : FluxMeanData p.t p.X)
    (hr : TraceInt p.Y)
    (h : ∀ x ∈ uIcc (0 : ℝ) period, p.InputAt (x : ℂ))
    (ha : ∀ x ∈ uIcc (0 : ℝ) period, p.a (x : ℂ) ≠ 0)
    (hm : ∀ x ∈ uIcc (0 : ℝ) period, p.a ((x : ℂ) - p.t) ≠ 0)
    (hH : nabla p.t H = -p.R)
    (hD : delta p.t p.w = p.B H) :
    phaseMean p.Y = 0 := by
  apply pair_mean_zero p.L p.t p.W p.X p.Y he hf hr
  intro x hx
  exact p.fixed_update_at H (x : ℂ) hb (h x hx) (ha x hx) (hm x hx)
    (congrFun hH (x : ℂ)) (congrFun hD (x : ℂ))
    (congrFun hD ((x : ℂ) - p.t))

end Step

/-! ### Integral estimates on a row

The measure can be any normalized horizontal row. The estimates are
stated for arbitrary measures so that a restriction or a translated
row can be used directly.

`LOne μ f r` supplies an integrable majorant of the norm with integral
at most r. `LTwo μ f r` supplies a nonnegative integrable F satisfying
‖f‖² ≤ r F and ∫ F ≤ r. This form permits the Cauchy–Schwarz and
triangle arguments without division by a possibly vanishing bound.
The lemmas below relate these predicates to the usual integrals.
-/

def horizontalRow (h : ℝ) : Measure ℂ :=
  Measure.map (fun x : ℝ => (x : ℂ) + (h : ℂ) * Complex.I)
    ((ENNReal.ofReal period)⁻¹ •
      (volume.restrict (Icc (0 : ℝ) period)))

def LOne (μ : Measure ℂ) (f : PhaseFn) (r : ℝ) : Prop :=
  ∃ F : ℂ → ℝ, MeasureTheory.Integrable F μ ∧
    (∀ᵐ y ∂μ, ‖f y‖ ≤ F y) ∧ (∫ y, F y ∂μ) ≤ r

def LTwo (μ : Measure ℂ) (f : PhaseFn) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ F : ℂ → ℝ, MeasureTheory.Integrable F μ ∧
    (∀ᵐ y ∂μ, 0 ≤ F y ∧ ‖f y‖ ^ 2 ≤ r * F y) ∧
    (∫ y, F y ∂μ) ≤ r

section IntegralBounds

variable {μ : Measure ℂ} {f g u : PhaseFn} {r s c : ℝ}

theorem LOne.of_integral
    (hi : MeasureTheory.Integrable (fun y => ‖f y‖) μ)
    (h : (∫ y, ‖f y‖ ∂μ) ≤ r) :
    LOne μ f r := by
  refine ⟨fun y => ‖f y‖, hi, ?_, h⟩
  exact Filter.Eventually.of_forall fun _ => le_rfl

theorem LOne.integral_le (hf : LOne μ f r)
    (hi : MeasureTheory.Integrable (fun y => ‖f y‖) μ) :
    (∫ y, ‖f y‖ ∂μ) ≤ r := by
  obtain ⟨F, hF, hbound, hsum⟩ := hf
  exact (integral_mono_ae hi hF hbound).trans hsum

theorem LTwo.of_sq_integral (hr : 0 < r)
    (hi : MeasureTheory.Integrable (fun y => ‖f y‖ ^ 2) μ)
    (h : (∫ y, ‖f y‖ ^ 2 ∂μ) ≤ r ^ 2) :
    LTwo μ f r := by
  refine ⟨hr.le, fun y => r⁻¹ * ‖f y‖ ^ 2, hi.const_mul _, ?_, ?_⟩
  · filter_upwards with y
    refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _), ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · rw [integral_const_mul]
    calc
      _ ≤ r⁻¹ * r ^ 2 :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
      _ = r := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

theorem LTwo.sq_integral_le (hf : LTwo μ f r)
    (hi : MeasureTheory.Integrable (fun y => ‖f y‖ ^ 2) μ) :
    (∫ y, ‖f y‖ ^ 2 ∂μ) ≤ r ^ 2 := by
  obtain ⟨hr, F, hF, hbound, hsum⟩ := hf
  calc
    _ ≤ ∫ y, r * F y ∂μ := by
      apply integral_mono_ae hi (hF.const_mul r)
      filter_upwards [hbound] with y hy
      exact hy.2
    _ = r * ∫ y, F y ∂μ := integral_const_mul _ _
    _ ≤ r * r := mul_le_mul_of_nonneg_left hsum hr
    _ = r ^ 2 := (pow_two _).symm

theorem LOne.change_bound (hf : LOne μ f r) (h : r = s) :
    LOne μ f s := by
  rw [← h]
  exact hf

theorem LTwo.change_bound (hf : LTwo μ f r) (h : r = s) :
    LTwo μ f s := by
  rw [← h]
  exact hf

theorem LOne.weaken (hf : LOne μ f r) (h : r ≤ s) :
    LOne μ f s := by
  obtain ⟨F, hi, hb, hs⟩ := hf
  exact ⟨F, hi, hb, hs.trans h⟩

theorem LTwo.weaken (hf : LTwo μ f r) (h : r ≤ s) :
    LTwo μ f s := by
  obtain ⟨hr, F, hi, hb, hs⟩ := hf
  refine ⟨hr.trans h, F, hi, ?_, hs.trans h⟩
  filter_upwards [hb] with y hy
  exact ⟨hy.1, hy.2.trans (mul_le_mul_of_nonneg_right h hy.1)⟩

theorem LOne.mono (hf : LOne μ f r)
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ ‖f y‖) :
    LOne μ g r := by
  obtain ⟨F, hi, hb, hs⟩ := hf
  refine ⟨F, hi, ?_, hs⟩
  filter_upwards [h, hb] with y hy hy'
  exact hy.trans hy'

theorem LTwo.mono (hf : LTwo μ f r)
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ ‖f y‖) :
    LTwo μ g r := by
  obtain ⟨hr, F, hi, hb, hs⟩ := hf
  refine ⟨hr, F, hi, ?_, hs⟩
  filter_upwards [h, hb] with y hy hy'
  exact ⟨hy'.1, (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans hy'.2⟩

theorem LOne.add (hf : LOne μ f r) (hg : LOne μ g s) :
    LOne μ (f + g) (r + s) := by
  obtain ⟨F, hF, hf', hFi⟩ := hf
  obtain ⟨G, hG, hg', hGi⟩ := hg
  refine ⟨fun y => F y + G y, hF.add hG, ?_, ?_⟩
  · filter_upwards [hf', hg'] with y hy hz
    exact (norm_add_le (f y) (g y)).trans (add_le_add hy hz)
  · rw [integral_add hF hG]
    exact add_le_add hFi hGi

theorem LOne.sub (hf : LOne μ f r) (hg : LOne μ g s) :
    LOne μ (f - g) (r + s) := by
  obtain ⟨F, hF, hf', hFi⟩ := hf
  obtain ⟨G, hG, hg', hGi⟩ := hg
  refine ⟨fun y => F y + G y, hF.add hG, ?_, ?_⟩
  · filter_upwards [hf', hg'] with y hy hz
    exact (norm_sub_le (f y) (g y)).trans (add_le_add hy hz)
  · rw [integral_add hF hG]
    exact add_le_add hFi hGi

theorem LOne.dominate (hf : LOne μ f r) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ c * ‖f y‖) :
    LOne μ g (c * r) := by
  obtain ⟨F, hF, hb, hi⟩ := hf
  refine ⟨fun y => c * F y, hF.const_mul c, ?_, ?_⟩
  · filter_upwards [h, hb] with y hy hz
    exact hy.trans (mul_le_mul_of_nonneg_left hz hc)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi hc

theorem LOne.mul_left (hf : LOne μ f r) (hc : 0 ≤ c)
    (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ c) :
    LOne μ (u * f) (c * r) := by
  apply hf.dominate hc
  filter_upwards [hu] with y hy
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- The elementary inequality used for both the triangle inequality
and Cauchy–Schwarz with integrable majorants. -/
theorem cross_le {x y F G : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hxF : x ^ 2 ≤ r * F) (hyG : y ^ 2 ≤ s * G) :
    2 * x * y ≤ s * F + r * G := by
  have hprod : x ^ 2 * y ^ 2 ≤ (r * F) * (s * G) :=
    mul_le_mul hxF hyG (sq_nonneg y) (mul_nonneg hr hF)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (2 * x * y) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
    _ ≤ 4 * (r * F * (s * G)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ (s * F + r * G) ^ 2 := by
      nlinarith only [sq_nonneg (s * F - r * G)]

theorem LTwo.add (hf : LTwo μ f r) (hg : LTwo μ g s) :
    LTwo μ (f + g) (r + s) := by
  obtain ⟨hr, F, hF, hf', hFi⟩ := hf
  obtain ⟨hs, G, hG, hg', hGi⟩ := hg
  refine ⟨add_nonneg hr hs, fun y => F y + G y, hF.add hG, ?_, ?_⟩
  · filter_upwards [hf', hg'] with y hy hz
    refine ⟨add_nonneg hy.1 hz.1, ?_⟩
    have hc := cross_le (norm_nonneg (f y)) (norm_nonneg (g y))
      hr hs hy.1 hz.1 hy.2 hz.2
    calc
      ‖(f + g) y‖ ^ 2 ≤ (‖f y‖ + ‖g y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ (r + s) * (F y + G y) := by
        nlinarith only [hy.2, hz.2, hc]
  · rw [integral_add hF hG]
    exact add_le_add hFi hGi

theorem LTwo.mul_left (hf : LTwo μ f r) (hc : 0 ≤ c)
    (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ c) :
    LTwo μ (u * f) (c * r) := by
  obtain ⟨hr, F, hF, hb, hi⟩ := hf
  refine ⟨mul_nonneg hc hr, fun y => c * F y, hF.const_mul c, ?_, ?_⟩
  · filter_upwards [hu, hb] with y hy hz
    refine ⟨mul_nonneg hc hz.1, ?_⟩
    rw [Pi.mul_apply, norm_mul]
    calc
      (‖u y‖ * ‖f y‖) ^ 2 ≤ (c * ‖f y‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) 2
      _ = c ^ 2 * ‖f y‖ ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * (r * F y) :=
        mul_le_mul_of_nonneg_left hz.2 (sq_nonneg c)
      _ = c * r * (c * F y) := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi hc

/-- Cauchy–Schwarz, including the zero-bound cases. -/
theorem LTwo.mul (hf : LTwo μ f r) (hg : LTwo μ g s) :
    LOne μ (f * g) (r * s) := by
  obtain ⟨hr, F, hF, hf', hFi⟩ := hf
  obtain ⟨hs, G, hG, hg', hGi⟩ := hg
  refine ⟨fun y => (2 : ℝ)⁻¹ * (s * F y + r * G y),
    ((hF.const_mul s).add (hG.const_mul r)).const_mul _, ?_, ?_⟩
  · filter_upwards [hf', hg'] with y hy hz
    have hc := cross_le (norm_nonneg (f y)) (norm_nonneg (g y))
      hr hs hy.1 hz.1 hy.2 hz.2
    rw [Pi.mul_apply, norm_mul]
    linarith only [hc]
  · rw [integral_const_mul,
      integral_add (hF.const_mul s) (hG.const_mul r),
      integral_const_mul, integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left hFi hs
    have h₂ := mul_le_mul_of_nonneg_left hGi hr
    nlinarith only [h₁, h₂]

theorem LTwo.quadratic (hf : LTwo μ f r) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ c * ‖f y‖ ^ 2) :
    LOne μ g (c * (r * r)) := by
  apply (hf.mul hf).dominate hc
  simpa only [Pi.mul_apply, norm_mul, pow_two] using h

end IntegralBounds

/-! ### Scaled quadratic bounds

The common nonnegative constant k may absorb the finitely many losses
from Cauchy estimates, composition estimates and strip restrictions.
The parameter e denotes ε in Section 4 and λ in Section 6.

Each field below bounds an individual analytic input. In particular
there is no estimate of X, Y, Q, or either updated error among the
hypotheses.
-/

namespace Step

structure RowInputs (p : Step) (μ : Measure ℂ) (s e k : ℝ) : Prop where
  hs : 0 < s
  he : 0 ≤ e
  hk : 0 ≤ k
  dg : ∀ᵐ y ∂μ, ‖deriv p.g y‖ ≤ k
  dg_one : ∀ᵐ y ∂μ, ‖(deriv p.g - 1) y‖ ≤ k * e
  d : LTwo μ p.D (k * s ^ 2 * e)
  dm : LTwo μ (back p.t p.D) (k * s ^ 2 * e)
  dprime : LTwo μ (back p.t (deriv p.D)) (k * s * e)
  j : LTwo μ p.J (k * s ^ 2 * e)
  jm : LTwo μ (back p.t p.J) (k * s ^ 2 * e)
  r : LOne μ p.R (k * s ^ 3 * e)
  changeA : LTwo μ ((p.A ∘ p.g) - p.A) (k * s ^ 2 * e ^ 2)
  changea : ∀ᵐ y ∂μ, ‖((p.a ∘ p.g) - p.a) y‖ ≤ k * e
  changeR : LOne μ ((p.R ∘ p.g) - p.R) (k * s ^ 3 * e ^ 2)
  taylorForward :
    ∀ᵐ y ∂μ, ‖p.forwardRem y‖ ≤ (k / s) * ‖p.D y‖ ^ 2
  taylorBackward :
    ∀ᵐ y ∂μ, ‖p.backwardRem y‖ ≤ (k / s) * ‖back p.t p.D y‖ ^ 2
  slopeA : ∃ M : PhaseFn,
    LTwo μ M (k * s * e) ∧
    ∀ᵐ y ∂μ, ‖p.mismatch p.A y‖ ≤ ‖M y‖ * ‖back p.t p.D y‖
  slopea :
    ∀ᵐ y ∂μ, ‖p.mismatch p.a y‖ ≤ (k / s) * ‖back p.t p.D y‖

variable {p : Step} {μ : Measure ℂ} {s e k : ℝ}

/-- A convenient way of obtaining the input bound for J from the
ordinary composition and coefficient bounds. -/
theorem J_bound {r d c : ℝ}
    (hA : LTwo μ (p.A ∘ p.g) r)
    (hD : LTwo μ p.D d)
    (hc : 0 ≤ c)
    (ha : ∀ᵐ y ∂μ, ‖(p.a ∘ p.g) y‖ ≤ c) :
    LTwo μ p.J (r + c * d) := by
  exact hA.add (hD.mul_left hc ha)

theorem J_back_bound {r d c : ℝ}
    (hA : LTwo μ (back p.t (p.A ∘ p.g)) r)
    (hD : LTwo μ (back p.t p.D) d)
    (hc : 0 ≤ c)
    (ha : ∀ᵐ y ∂μ, ‖back p.t (p.a ∘ p.g) y‖ ≤ c) :
    LTwo μ (back p.t p.J) (r + c * d) := by
  exact hA.add (hD.mul_left hc ha)

/-- The backward change of argument in A is estimated by the product
of two L² bounds. -/
theorem mismatch_A_bound (h : RowInputs p μ s e k) :
    LOne μ (p.mismatch p.A) (k ^ 2 * s ^ 3 * e ^ 2) := by
  obtain ⟨M, hM, hpoint⟩ := h.slopeA
  have hm : LOne μ (p.mismatch p.A)
      ((k * s * e) * (k * s ^ 2 * e)) := by
    apply (hM.mul h.dm).mono
    simpa only [Pi.mul_apply, norm_mul] using hpoint
  apply hm.change_bound
  ring

theorem mismatch_a_bound (h : RowInputs p μ s e k) :
    LOne μ (p.mismatch p.a * back p.t p.D)
      (k ^ 3 * s ^ 3 * e ^ 2) := by
  have hc : 0 ≤ k / s := div_nonneg h.hk h.hs.le
  have hm : LOne μ (p.mismatch p.a * back p.t p.D)
      ((k / s) * ((k * s ^ 2 * e) * (k * s ^ 2 * e))) := by
    apply h.dm.quadratic hc
    filter_upwards [h.slopea] with y hy
    rw [Pi.mul_apply, norm_mul, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  apply hm.change_bound
  field_simp [h.hs.ne'] <;> ring

theorem forwardRem_bound (h : RowInputs p μ s e k) :
    LOne μ p.forwardRem (k ^ 3 * s ^ 3 * e ^ 2) := by
  have hc : 0 ≤ k / s := div_nonneg h.hk h.hs.le
  apply (h.d.quadratic hc h.taylorForward).change_bound
  field_simp [h.hs.ne'] <;> ring

theorem backwardRem_bound (h : RowInputs p μ s e k) :
    LOne μ p.backwardRem (k ^ 3 * s ^ 3 * e ^ 2) := by
  have hc : 0 ≤ k / s := div_nonneg h.hk h.hs.le
  apply (h.dm.quadratic hc h.taylorBackward).change_bound
  field_simp [h.hs.ne'] <;> ring

theorem Q_bound (h : RowInputs p μ s e k) :
    LOne μ p.Q ((3 * k ^ 3 + k ^ 2) * s ^ 3 * e ^ 2) := by
  have h₁ := forwardRem_bound h
  have h₂ := backwardRem_bound h
  have h₃ := mismatch_A_bound h
  have h₄ := mismatch_a_bound h
  unfold Q
  apply (((h₁.add h₂).add h₃).add h₄).change_bound
  ring

/-- This term is the cost of commuting g' through the backward
difference. A supremum estimate for D' is unnecessary. -/
theorem commutator_bound (h : RowInputs p μ s e k) :
    LOne μ (back p.t (deriv p.D) * back p.t p.J)
      (k ^ 2 * s ^ 3 * e ^ 2) := by
  apply (h.dprime.mul h.jm).change_bound
  ring

theorem X_bound (h : RowInputs p μ s e k) :
    LTwo μ p.X ((2 * k ^ 2 + k) * s ^ 2 * e ^ 2) := by
  have hc : 0 ≤ k * e := mul_nonneg h.hk h.he
  have h₁ := h.j.mul_left hc h.dg_one
  have h₂ := h.d.mul_left hc h.changea
  rw [p.X_split]
  apply ((h₁.add h.changeA).add h₂).change_bound
  ring

theorem Y_bound (h : RowInputs p μ s e k) :
    LOne μ p.Y
      ((3 * k ^ 4 + k ^ 3 + 3 * k ^ 2) * s ^ 3 * e ^ 2) := by
  have hc : 0 ≤ k * e := mul_nonneg h.hk h.he
  have h₁ := h.changeR.mul_left h.hk h.dg
  have h₂ := h.r.mul_left hc h.dg_one
  have h₃ := (Q_bound h).mul_left h.hk h.dg
  have h₄ := commutator_bound h
  rw [p.Y_split]
  apply (((h₁.add h₂).add h₃).sub h₄).change_bound
  ring

/-- Equation (quad) with explicit row estimates. -/
theorem quadratic_estimate (U : Set ℂ)
    (hinput : ∀ y ∈ U, p.InputAt y)
    (h : RowInputs p μ s e k) :
    EqOn (euler p.L p.t p.W)
      (nabla p.t (p.A + p.a * p.D + p.X) + p.R + p.Y) U ∧
    LTwo μ p.X ((2 * k ^ 2 + k) * s ^ 2 * e ^ 2) ∧
    LOne μ p.Y ((3 * k ^ 4 + k ^ 3 + 3 * k ^ 2) * s ^ 3 * e ^ 2) :=
  ⟨p.quadratic_on U hinput, X_bound h, Y_bound h⟩

/-- The three residual estimates used with the two parameter-dependent
Fourier divisions. -/
structure DivisionBounds (p : Step) (H : PhaseFn)
    (μ : Measure ℂ) (s e k : ℝ) : Prop where
  coefficient : ∀ᵐ y ∂μ, ‖p.a y‖ ≤ k
  first : LOne μ (nabla p.t H + p.R) (k * s ^ 3 * e ^ 2)
  second : LTwo μ (p.D - p.B H) (k * s ^ 2 * e ^ 2)

theorem newA_bound {H : PhaseFn}
    (h : RowInputs p μ s e k)
    (hd : DivisionBounds p H μ s e k) :
    LTwo μ (p.newA H) ((3 * k ^ 2 + k) * s ^ 2 * e ^ 2) := by
  have h₁ := hd.second.mul_left h.hk hd.coefficient
  unfold newA
  apply (h₁.add (X_bound h)).change_bound
  ring

theorem newR_bound {H : PhaseFn}
    (h : RowInputs p μ s e k)
    (hd : DivisionBounds p H μ s e k) :
    LOne μ (p.newR H)
      ((3 * k ^ 4 + k ^ 3 + 3 * k ^ 2 + k) * s ^ 3 * e ^ 2) := by
  unfold newR
  apply (hd.first.add (Y_bound h)).change_bound
  ring

/-- One common loss constant for the updated pair. -/
def loss (k : ℝ) : ℝ :=
  3 * k ^ 4 + k ^ 3 + 3 * k ^ 2 + k

theorem loss_nonneg (hk : 0 ≤ k) : 0 ≤ loss k := by
  unfold loss
  positivity

theorem updated_pair_bounds {H : PhaseFn}
    (h : RowInputs p μ s e k)
    (hd : DivisionBounds p H μ s e k) :
    LTwo μ (p.newA H) (s ^ 2 * (loss k * e ^ 2)) ∧
    LOne μ (p.newR H) (s ^ 3 * (loss k * e ^ 2)) := by
  constructor
  · apply (newA_bound h hd).weaken
    have hk := h.hk
    have hc : 3 * k ^ 2 + k ≤ loss k := by
      unfold loss
      have h₁ : 0 ≤ 3 * k ^ 4 := by positivity
      have h₂ : 0 ≤ k ^ 3 := by positivity
      linarith
    calc
      (3 * k ^ 2 + k) * s ^ 2 * e ^ 2 ≤ loss k * s ^ 2 * e ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) (sq_nonneg e)
      _ = s ^ 2 * (loss k * e ^ 2) := by ring
  · apply (newR_bound h hd).change_bound
    unfold loss
    ring

/-- Section 4 update, including the two residual bounds. The zero
mean of the remainder follows separately from `newR_mean_zero`. -/
theorem variable_step_estimate {H : PhaseFn} (U : Set ℂ)
    (hinput : ∀ y ∈ U, p.InputAt y)
    (ha : ∀ y ∈ U, p.a y ≠ 0)
    (hm : ∀ y ∈ U, p.a (y - p.t) ≠ 0)
    (h : RowInputs p μ s e k)
    (hd : DivisionBounds p H μ s e k) :
    EqOn (euler p.L p.t p.W)
      (nabla p.t (p.newA H) + p.newR H) U ∧
    LTwo μ (p.newA H) (s ^ 2 * (loss k * e ^ 2)) ∧
    LOne μ (p.newR H) (s ^ 3 * (loss k * e ^ 2)) :=
  ⟨p.update_on H U hinput ha hm, updated_pair_bounds h hd⟩

theorem fixed_pair_bounds (h : RowInputs p μ s e k) :
    LTwo μ p.X (s ^ 2 * (loss k * e ^ 2)) ∧
    LOne μ p.Y (s ^ 3 * (loss k * e ^ 2)) := by
  have hk := h.hk
  constructor
  · apply (X_bound h).weaken
    have hc : 2 * k ^ 2 + k ≤ loss k := by
      unfold loss
      have h₁ : 0 ≤ 3 * k ^ 4 := by positivity
      have h₂ : 0 ≤ k ^ 3 := by positivity
      linarith [sq_nonneg k]
    calc
      (2 * k ^ 2 + k) * s ^ 2 * e ^ 2 ≤ loss k * s ^ 2 * e ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) (sq_nonneg e)
      _ = s ^ 2 * (loss k * e ^ 2) := by ring
  · apply (Y_bound h).weaken
    have hc : 3 * k ^ 4 + k ^ 3 + 3 * k ^ 2 ≤ loss k := by
      unfold loss
      exact le_add_of_nonneg_right hk
    calc
      (3 * k ^ 4 + k ^ 3 + 3 * k ^ 2) * s ^ 3 * e ^ 2 ≤
          loss k * s ^ 3 * e ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (pow_nonneg h.hs.le 3))
          (sq_nonneg e)
      _ = s ^ 3 * (loss k * e ^ 2) := by ring

/-- Section 6 update on a restricted domain. The premises of the
exact divisions are needed only where their values are used. -/
theorem fixed_step_estimate (H : PhaseFn) (U : Set ℂ)
    (hb : p.b = p.t)
    (hinput : ∀ y ∈ U, p.InputAt y)
    (ha : ∀ y ∈ U, p.a y ≠ 0)
    (hm : ∀ y ∈ U, p.a (y - p.t) ≠ 0)
    (hH : ∀ y ∈ U, nabla p.t H y = -p.R y)
    (hD : ∀ y ∈ U, delta p.t p.w y = p.B H y)
    (hDm : ∀ y ∈ U,
      delta p.t p.w (y - p.t) = p.B H (y - p.t))
    (h : RowInputs p μ s e k) :
    EqOn (euler p.L p.t p.W) (nabla p.t p.X + p.Y) U ∧
    LTwo μ p.X (s ^ 2 * (loss k * e ^ 2)) ∧
    LOne μ p.Y (s ^ 3 * (loss k * e ^ 2)) := by
  refine ⟨?_, fixed_pair_bounds h⟩
  intro y hy
  exact p.fixed_update_at H y hb (hinput y hy) (ha y hy) (hm y hy)
    (hH y hy) (hD y hy) (hDm y hy)

/-- The common quadratic smallness criterion for either iteration. -/
theorem loss_absorption (he : 0 ≤ e)
    (hsmall : loss k * Real.sqrt e ≤ 1) :
    loss k * e ^ 2 ≤ e * Real.sqrt e := by
  have hs := Real.sq_sqrt he
  calc
    loss k * e ^ 2 =
        (loss k * Real.sqrt e) * (e * Real.sqrt e) := by
      rw [show (loss k * Real.sqrt e) * (e * Real.sqrt e) =
          loss k * e * Real.sqrt e ^ 2 by ring, hs]
      ring
    _ ≤ 1 * (e * Real.sqrt e) :=
      mul_le_mul_of_nonneg_right hsmall
        (mul_nonneg he (Real.sqrt_nonneg _))
    _ = e * Real.sqrt e := one_mul _

end Step

/-!
The strip estimates for the action and its Taylor remainders, the
Cauchy and composition estimates, and the Fourier division estimates
are the analytic inputs to `Step.RowInputs` and `Step.DivisionBounds`.
Their construction is outside the identities proved here.

For a family of rows, apply the row estimates to `horizontalRow h`
with the same loss constant on each retained row and parameter.
-/

end TwistBand.Phase
