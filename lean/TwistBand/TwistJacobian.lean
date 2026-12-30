-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma jac_plane_split (a b : ℝ) :
    a • ((1,0) : Plane) + b • ((0,1) : Plane) = (a,b) := by
  change (a * 1 + b * 0, a * 0 + b * 1) = (a,b)
  simp

private lemma jac_plane_pair {x p : ℝ → ℝ} {u a b : ℝ}
    (hx : HasDerivAt x a u) (hp : HasDerivAt p b u) :
    HasDerivAt (fun s => (x s, p s)) (a,b) u := by
  have h :
      HasDerivAt
        (fun s => x s • ((1,0) : Plane) + p s • ((0,1) : Plane))
        (a • ((1,0) : Plane) + b • ((0,1) : Plane)) u :=
    (hx.smul_const ((1,0) : Plane)).add (hp.smul_const ((0,1) : Plane))
  simpa only [jac_plane_split] using h

private lemma jac_plane_fderiv {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (a b : ℝ) :
    fderiv ℝ f z (a,b) = dx f z * a + dp f z * b := by
  have h₁ : HasDerivAt (fun r : ℝ => (r,z.2)) ((1,0) : Plane) z.1 :=
    jac_plane_pair (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2)
  have h₂ : HasDerivAt (fun r : ℝ => (z.1,r)) ((0,1) : Plane) z.2 :=
    jac_plane_pair (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2)
  have hdx : dx f z = fderiv ℝ f z (1,0) :=
    (hf.hasFDerivAt.comp_hasDerivAt z.1 h₁).deriv
  have hdp : dp f z = fderiv ℝ f z (0,1) :=
    (hf.hasFDerivAt.comp_hasDerivAt z.2 h₂).deriv
  calc
    fderiv ℝ f z (a,b) =
        fderiv ℝ f z (a • ((1,0) : Plane) + b • ((0,1) : Plane)) := by
      rw [jac_plane_split]
    _ = dx f z * a + dp f z * b := by
      simp only [map_add, map_smul, smul_eq_mul, hdx, hdp]
      ring

private lemma jac_plane_chain {x p : ℝ → ℝ} {u a b : ℝ}
    {f : Plane → ℝ}
    (hx : HasDerivAt x a u) (hp : HasDerivAt p b u)
    (hf : DifferentiableAt ℝ f (x u, p u)) :
    HasDerivAt (fun s => f (x s, p s))
      (dx f (x u, p u) * a + dp f (x u, p u) * b) u := by
  rw [← jac_plane_fderiv hf a b]
  exact hf.hasFDerivAt.comp_hasDerivAt u (jac_plane_pair hx hp)

private lemma jac_horizontal_slice {f : Plane → ℝ} {y t : ℝ}
    (hf : DifferentiableAt ℝ f (y,t)) :
    HasDerivAt (fun u => f (u,t)) (dx f (y,t)) y := by
  simpa only [mul_one, mul_zero, add_zero] using
    jac_plane_chain (hasDerivAt_id' y) (hasDerivAt_const y t) hf

private lemma jac_vertical_slice {f : Plane → ℝ} {y t : ℝ}
    (hf : DifferentiableAt ℝ f (y,t)) :
    HasDerivAt (fun u => f (y,u)) (dp f (y,t)) t := by
  simpa only [mul_one, mul_zero, zero_add] using
    jac_plane_chain (hasDerivAt_const t y) (hasDerivAt_id' t) hf

private lemma jac_twist_algebra {A B a b c d a' b' : ℝ}
    (hy : A * a + B * c = a')
    (ht : A * b + B * d = a' + b')
    (ha : 0 < a) (ha' : 0 < a') (hB : 0 < B) :
    a * d - b * c = a * a' / B * (1 + b' / a' - b / a) := by
  have hdet : B * (a * d - b * c) = a * a' + a * b' - a' * b := by
    calc
      B * (a * d - b * c) =
          a * (A * b + B * d) - (A * a + B * c) * b := by ring
      _ = a * a' + a * b' - a' * b := by
        rw [ht, hy]
        ring
  apply mul_left_cancel₀ hB.ne'
  rw [hdet]
  field_simp
  <;> ring

theorem jac_twist_identity {F Φ : Plane → Plane} {U : Set Plane} {T : Set ℝ}
    (h : Twist F U) (hT : IsOpen T) (hΦ : AnalyticOnNhd ℝ Φ (cylinder T))
    (hi : MapsTo Φ (cylinder T) U)
    (hd : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t))
    (hs : ∀ t ∈ T, ∀ y, 0 < dx (Prod.fst ∘ Φ) (y,t))
    (t : ℝ) (ht : t ∈ T) (y : ℝ) :
    let X := Prod.fst ∘ Φ
    let z := fun u => dp X (u,t) / dx X (u,t)
    jac Φ (y,t) = dx X (y,t) * dx X (y+t,t) / dp (Prod.fst ∘ F) (Φ (y,t)) *
      (1 + z (y+t) - z y) := by
  intro X z
  let P : Plane → ℝ := Prod.snd ∘ Φ
  let H : Plane → ℝ := Prod.fst ∘ F
  have hmem : (y,t) ∈ cylinder T := ht
  have hmem' : (y+t,t) ∈ cylinder T := ht
  have hφ : DifferentiableAt ℝ Φ (y,t) :=
    (hΦ (y,t) hmem).differentiableAt
  have hφ' : DifferentiableAt ℝ Φ (y+t,t) :=
    (hΦ (y+t,t) hmem').differentiableAt
  have hX : DifferentiableAt ℝ X (y,t) := hφ.fst
  have hP : DifferentiableAt ℝ P (y,t) := hφ.snd
  have hX' : DifferentiableAt ℝ X (y+t,t) := hφ'.fst
  have hH : DifferentiableAt ℝ H (Φ (y,t)) :=
    (h.analytic (Φ (y,t)) (hi hmem)).differentiableAt.fst
  have hy :
      dx H (Φ (y,t)) * dx X (y,t) +
        dp H (Φ (y,t)) * dx P (y,t) = dx X (y+t,t) := by
    have hL : HasDerivAt (fun u => H (Φ (u,t)))
        (dx H (Φ (y,t)) * dx X (y,t) +
          dp H (Φ (y,t)) * dx P (y,t)) y :=
      jac_plane_chain (jac_horizontal_slice hX) (jac_horizontal_slice hP) hH
    have hR : HasDerivAt (fun u => X (u+t,t)) (dx X (y+t,t)) y := by
      simpa only [mul_one, mul_zero, add_zero] using
        jac_plane_chain ((hasDerivAt_id' y).add_const t)
          (hasDerivAt_const y t) hX'
    have heq : (fun u => H (Φ (u,t))) =ᶠ[𝓝 y] (fun u => X (u+t,t)) := by
      exact Eventually.of_forall fun u => congrArg Prod.fst (hd t ht u)
    exact hL.unique (hR.congr_of_eventuallyEq heq)
  have hv :
      dx H (Φ (y,t)) * dp X (y,t) +
        dp H (Φ (y,t)) * dp P (y,t) =
          dx X (y+t,t) + dp X (y+t,t) := by
    have hL : HasDerivAt (fun u => H (Φ (y,u)))
        (dx H (Φ (y,t)) * dp X (y,t) +
          dp H (Φ (y,t)) * dp P (y,t)) t :=
      jac_plane_chain (jac_vertical_slice hX) (jac_vertical_slice hP) hH
    have hR : HasDerivAt (fun u => X (y+u,u))
        (dx X (y+t,t) + dp X (y+t,t)) t := by
      simpa only [mul_one] using
        jac_plane_chain ((hasDerivAt_id' t).const_add y)
          (hasDerivAt_id' t) hX'
    have heq : (fun u => H (Φ (y,u))) =ᶠ[𝓝 t] (fun u => X (y+u,u)) := by
      filter_upwards [hT.mem_nhds ht] with u hu
      exact congrArg Prod.fst (hd u hu y)
    exact hL.unique (hR.congr_of_eventuallyEq heq)
  exact jac_twist_algebra hy hv (hs t ht y) (hs t ht (y+t))
    (h.positive (Φ (y,t)) (hi hmem))

end TwistBand
