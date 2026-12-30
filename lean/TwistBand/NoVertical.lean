-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem horizontal_path (x p : ℝ) :
    HasDerivAt (fun s : ℝ => (s, p)) ((1, 0) : Plane) x := by
  exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x p)

private theorem vertical_path (x p : ℝ) :
    HasDerivAt (fun s : ℝ => (x, s)) ((0, 1) : Plane) p := by
  exact (hasDerivAt_const p x).prodMk (hasDerivAt_id' p)

private theorem dx_eq_fderiv_basis {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) :
    dx f z = fderiv ℝ f z (1, 0) := by
  have h : HasDerivAt (fun s : ℝ => f (s, z.2))
      (fderiv ℝ f z (1, 0)) z.1 :=
    hf.hasFDerivAt.comp_hasDerivAt z.1 (horizontal_path z.1 z.2)
  exact h.deriv

private theorem dp_eq_fderiv_basis {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) :
    dp f z = fderiv ℝ f z (0, 1) := by
  have h : HasDerivAt (fun s : ℝ => f (z.1, s))
      (fderiv ℝ f z (0, 1)) z.2 :=
    hf.hasFDerivAt.comp_hasDerivAt z.2 (vertical_path z.1 z.2)
  exact h.deriv

private theorem fderiv_in_coordinates {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (u v : ℝ) :
    fderiv ℝ f z (u, v) = dx f z * u + dp f z * v := by
  have he : ((u, v) : Plane) =
      u • ((1, 0) : Plane) + v • ((0, 1) : Plane) := by
    ext <;> simp [smul_eq_mul]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    dx_eq_fderiv_basis hf, dp_eq_fderiv_basis hf]
  ring

private theorem hasDerivAt_along_curve {f : Plane → ℝ} {c : ℝ → Plane}
    {y u v : ℝ} (hf : DifferentiableAt ℝ f (c y))
    (hc : HasDerivAt c (u, v) y) :
    HasDerivAt (fun x => f (c x)) (dx f (c y) * u + dp f (c y) * v) y := by
  rw [← fderiv_in_coordinates hf u v]
  exact hf.hasFDerivAt.comp_hasDerivAt y hc

private theorem deriv_shifted_curve {f : Plane → ℝ} {g : ℝ → ℝ}
    {c : ℝ → Plane} {y t u v : ℝ}
    (hf : DifferentiableAt ℝ f (c y))
    (hc : HasDerivAt c (u, v) y)
    (hg : DifferentiableAt ℝ g (y + t))
    (he : ∀ x, f (c x) = g (x + t)) :
    deriv g (y + t) = dx f (c y) * u + dp f (c y) * v := by
  have h₁ := hasDerivAt_along_curve hf hc
  have he' : (fun x => f (c x)) = (fun x => g (x + t)) := funext he
  rw [he'] at h₁
  have hshift : HasDerivAt (fun x : ℝ => x + t) 1 y :=
    (hasDerivAt_id' y).add_const t
  have h₂ : HasDerivAt (fun x => g (x + t)) (deriv g (y + t)) y := by
    simpa [Function.comp_def] using hg.hasDerivAt.comp y hshift
  exact h₂.unique h₁

theorem no_vertical {F Φ : Plane → Plane} {U : Set Plane} {T : Set ℝ}
    (h : Twist F U) (hT : IsOpen T) (hΦ : AnalyticOnNhd ℝ Φ (cylinder T))
    (hi : MapsTo Φ (cylinder T) U)
    (hinv : ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder T) ∧ LeftInvOn Ψ Φ (cylinder T))
    (hd : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t))
    (hm : ∀ t ∈ T, StrictMono (chartBase Φ t)) :
    ∀ t ∈ T, ∀ y, 0 < deriv (chartBase Φ t) y := by
  intro t ht
  let c : ℝ → Plane := fun x => Φ (x, t)
  let X : ℝ → ℝ := chartBase Φ t
  let P : ℝ → ℝ := fun x => (Φ (x, t)).2
  let u : ℝ → ℝ := deriv X
  let v : ℝ → ℝ := deriv P
  have hcyl : ∀ x : ℝ, (x, t) ∈ cylinder T := fun _ => ht
  have hinside : ∀ x, c x ∈ U := fun x => hi (hcyl x)
  have hc : ∀ x, DifferentiableAt ℝ c x := by
    intro x
    exact (hΦ (x, t) (hcyl x)).differentiableAt.comp x
      (horizontal_path x t).differentiableAt
  have hX : ∀ x, DifferentiableAt ℝ X x := fun x => (hc x).fst
  have hP : ∀ x, DifferentiableAt ℝ P x := fun x => (hc x).snd
  have hcurve : ∀ x, HasDerivAt c (u x, v x) x := by
    intro x
    exact (hX x).hasDerivAt.prodMk (hP x).hasDerivAt
  have hF : ∀ x, DifferentiableAt ℝ F (c x) := by
    intro x
    exact (h.analytic (c x) (hinside x)).differentiableAt
  have hu : ∀ x, 0 ≤ u x := by
    intro x
    change 0 ≤ deriv (chartBase Φ t) x
    apply (hm t ht).monotone.deriv_nonneg
  have hfirst : ∀ x, u (x + t) =
      dx (Prod.fst ∘ F) (c x) * u x + dp (Prod.fst ∘ F) (c x) * v x := by
    intro x
    exact deriv_shifted_curve (f := Prod.fst ∘ F) (g := X) (c := c)
      (y := x) (t := t) (hF x).fst (hcurve x) (hX (x + t))
      (fun s => congrArg Prod.fst (hd t ht s))
  have hsecond : ∀ x, v (x + t) =
      dx (Prod.snd ∘ F) (c x) * u x + dp (Prod.snd ∘ F) (c x) * v x := by
    intro x
    exact deriv_shifted_curve (f := Prod.snd ∘ F) (g := P) (c := c)
      (y := x) (t := t) (hF x).snd (hcurve x) (hP (x + t))
      (fun s => congrArg Prod.snd (hd t ht s))
  have hback : ∀ x, u x =
      dp (Prod.snd ∘ F) (c x) * u (x + t) -
      dp (Prod.fst ∘ F) (c x) * v (x + t) := by
    intro x
    rw [hfirst x, hsecond x]
    calc
      u x = jac F (c x) * u x := by
        rw [h.area (c x) (hinside x), one_mul]
      _ = _ := by
        unfold jac
        ring
  intro y
  change 0 < u y
  apply lt_of_le_of_ne (hu y)
  intro hzero
  have hy : u y = 0 := hzero.symm
  have hv_nonneg : 0 ≤ v y := by
    by_contra! hv
    have hneg := mul_neg_of_pos_of_neg (h.positive (c y) (hinside y)) hv
    have hh := hu (y + t)
    rw [hfirst y, hy, mul_zero, zero_add] at hh
    exact (not_lt_of_ge hh) hneg
  have hv_nonpos : v y ≤ 0 := by
    by_contra! hv
    have hpos := mul_pos (h.positive (c (y - t)) (hinside (y - t))) hv
    have hh := hu (y - t)
    rw [hback (y - t), sub_add_cancel, hy, mul_zero, zero_sub] at hh
    exact (not_lt_of_ge hh) (neg_lt_zero.mpr hpos)
  have hv : v y = 0 := le_antisymm hv_nonpos hv_nonneg
  obtain ⟨Ψ, hΨ, hleft⟩ := hinv
  have himage : c y ∈ Φ '' cylinder T := ⟨(y, t), hcyl y, rfl⟩
  have hψ : DifferentiableAt ℝ Ψ (c y) :=
    (hΨ (c y) himage).differentiableAt
  have hin := hasDerivAt_along_curve (f := Prod.fst ∘ Ψ) (c := c)
    hψ.fst (hcurve y)
  have hident : (fun x => (Prod.fst ∘ Ψ) (c x)) = (fun x : ℝ => x) := by
    funext x
    exact congrArg Prod.fst (hleft (hcyl x))
  rw [hident, hy, hv, mul_zero, mul_zero, add_zero] at hin
  exact one_ne_zero ((hasDerivAt_id' y).unique hin)

end TwistBand
