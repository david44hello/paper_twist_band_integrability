-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Taylor
public import TwistBand.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem pair_deriv {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => (f s, g s)) (a, b) t := by
  first
  | exact hf.prodMk hg
  | simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private theorem along_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {L : Plane →L[ℝ] E} {c : ℝ → Plane} {t : ℝ} {w : Plane}
    (hc : HasDerivAt c w t) (hf : HasFDerivAt f L (c t)) :
    HasDerivAt (f ∘ c) (L w) t := by
  first
  | exact hf.comp_hasDerivAt t hc
  | simpa using (hf.comp t hc.hasFDerivAt).hasDerivAt

private theorem scalar_partial_eval {f : Plane → ℝ} {p : Plane}
    {L : Plane →L[ℝ] ℝ} (hf : HasFDerivAt f L p) (s t : ℝ) :
    L (s, t) = dx f p * s + dp f p * t := by
  have lineX : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    pair_deriv (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
  have lineP : HasDerivAt (fun q : ℝ => (p.1, q)) (0, 1) p.2 :=
    pair_deriv (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  have hx : dx f p = L (1, 0) :=
    (along_curve lineX hf).deriv
  have hp : dp f p = L (0, 1) :=
    (along_curve lineP hf).deriv
  have hsplit : (s, t) = s • ((1, 0) : Plane) + t • ((0, 1) : Plane) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hx, hp]
  simp only [smul_eq_mul]
  ring

private theorem point_deriv {γ V : ℝ → ℝ}
    (hp : PositiveSpeed V) (hc : ContDiff ℝ 1 γ) (t : ℝ) :
    HasDerivAt (point γ V) (speed V t, speed V t * slope γ V t) t := by
  have hV : HasDerivAt V (speed V t) t :=
    (hp.1.differentiable (by simp) t).hasDerivAt
  have hγ : HasDerivAt γ (slope γ V t) (V t) :=
    (hc.differentiable (by simp) (V t)).hasDerivAt
  have hγV : HasDerivAt (γ ∘ V) (speed V t * slope γ V t) t := by
    rw [mul_comm]
    exact hγ.comp t hV
  exact pair_deriv hV hγV

theorem linear_shear {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hp : PositiveSpeed V)
    (hc : ContDiff ℝ 1 γ) : linearShear F γ V α := by
  have hconj : F ∘ point γ V = fun t => point γ V (t + α) := by
    funext t
    have hs : successor F γ (V t) = V (t + α) := hv.2.2.2 t
    exact Prod.ext hs ((hg.2.2 (V t)).trans (congrArg γ hs))
  intro y x z
  let p := point γ V y
  let k := speed V y
  let K := speed V (y + α)
  let r := k * slope γ V y
  let R := K * slope γ V (y + α)
  let a := dx (Prod.fst ∘ F) p
  let b := dp (Prod.fst ∘ F) p
  let c := dx (Prod.snd ∘ F) p
  let d := dp (Prod.snd ∘ F) p
  have hk : 0 < k := hp.2 y
  have hK : 0 < K := hp.2 (y + α)
  have hpU : p ∈ U := hu (V y)
  have hF : HasFDerivAt F (fderiv ℝ F p) p :=
    (h.analytic p hpU).differentiableAt.hasFDerivAt
  have hdf (s t : ℝ) :
      fderiv ℝ F p (s, t) = (a * s + b * t, c * s + d * t) := by
    exact Prod.ext (scalar_partial_eval hF.fst s t)
      (scalar_partial_eval hF.snd s t)
  have ht : fderiv ℝ F p (k, r) = (K, R) := by
    have hl : HasDerivAt (F ∘ point γ V) (fderiv ℝ F p (k, r)) y :=
      along_curve (point_deriv hp hc y) hF
    rw [hconj] at hl
    have hshift : HasDerivAt (fun t : ℝ => t + α) 1 y :=
      (hasDerivAt_id' y).add_const α
    have hr : HasDerivAt (fun t => point γ V (t + α)) (K, R) y := by
      simpa only [Function.comp_def, one_smul] using
        (point_deriv hp hc (y + α)).scomp y hshift
    exact hl.unique hr
  rw [hdf] at ht
  have h1 : a * k + b * r = K := congrArg Prod.fst ht
  have h2 : c * k + d * r = R := congrArg Prod.snd ht
  have hdet : a * d - b * c = 1 := h.area p hpU
  obtain ⟨hx, hz⟩ := frame_shear hk hK hdet h1 h2 x z
  change inv γ V (y + α) (fderiv ℝ F p (k * x, r * x + z / k)) =
    (x + b / (k * K) * z, z)
  rw [hdf, hx, hz]
  let w := x + b / (k * K) * z
  have hK0 : K ≠ 0 := hK.ne'
  have hfst : K * w / K = w := by
    field_simp
  have hsnd : K * (R * w + z / K - slope γ V (y + α) * (K * w)) = z := by
    dsimp only [R]
    field_simp
    <;> ring
  exact Prod.ext hfst hsnd

end TwistBand
