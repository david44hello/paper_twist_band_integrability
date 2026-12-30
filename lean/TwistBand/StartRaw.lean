-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private def rawPhase (Z : Fn) (α : ℝ) (y t : ℂ) : ℂ :=
  y + (t-α)*Z y

private lemma raw_deriv_periodic (hZ : AnalyticOnNhd ℂ Z univ)
    (hp : Function.Periodic Z (period : ℂ)) (y : ℂ) :
    deriv Z (y+period) = deriv Z y := by
  have hd := Phase.hasDerivAt_shift (period : ℂ) Z y
    (hZ (y+period) (mem_univ _)).differentiableAt
  have hs : Phase.shift (period : ℂ) Z = Z := by
    funext x
    exact hp x
  rw [hs] at hd
  exact hd.deriv.symm

private lemma raw_deriv_real (hZ : AnalyticOnNhd ℂ Z univ)
    (hr : ∀ z, Z (conj z) = conj (Z z)) (y : ℂ) :
    deriv Z (conj y) = conj (deriv Z y) := by
  have hc : Continuous (fun z : ℂ => conj z) := continuous_star
  have hcy : Tendsto (fun z : ℂ => conj z) (𝓝[≠] y) (𝓝[≠] (conj y)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ y at hx
    change conj x ≠ conj y
    intro hxy
    apply hx
    simpa using congrArg (fun z : ℂ => conj z) hxy
  have hd (w : ℂ) := hasDerivAt_iff_tendsto_slope.mp
    (hZ w (mem_univ w)).differentiableAt.hasDerivAt
  have heq : slope Z (conj y) ∘ (fun z : ℂ => conj z) =
      (fun z : ℂ => conj z) ∘ slope Z y := by
    funext x
    simp only [Function.comp_apply, slope_def_field, hr, map_div₀, map_sub]
  have hlim := (hd (conj y)).comp hcy
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim ((hc.tendsto (deriv Z y)).comp (hd y))

private lemma raw_transport_formula (L : ComplexPlane → ℂ) (V A Z : Fn)
    (α C : ℝ) (hZ : AnalyticOnNhd ℂ Z univ) :
    transport L V A Z α C =
      fun y t => (1 + (t-α)*deriv Z y) *
        (A (rawPhase Z α y t) + coeff L V α (rawPhase Z α y t) *
          ((t-α)*(1 + (Z (y+t) - Z y)))) - (t-α)*C := by
  funext y t
  let p := step L V A 0 Z α t
  have hw : HasDerivAt p.w ((t-α)*deriv Z y) y :=
    (hZ y (mem_univ y)).differentiableAt.hasDerivAt.const_mul (t-(α : ℂ))
  have hg : deriv p.g y = 1 + (t-α)*deriv Z y := by
    rw [(p.g_hasDerivAt y hw.differentiableAt).deriv, hw.deriv]
  have hd : p.D y = (t-α)*(1 + (Z (y+t) - Z y)) :=
    p.D_start Z (fun _ => rfl) y
  change deriv p.g y *
    (A (rawPhase Z α y t) + coeff L V α (rawPhase Z α y t) * p.D y) -
      (t-α)*C = _
  rw [hg, hd]

private lemma raw_phase_period (hp : Function.Periodic Z (period : ℂ))
    (α : ℝ) (y t : ℂ) :
    rawPhase Z α (y+period) t = rawPhase Z α y t + period := by
  unfold rawPhase
  rw [hp y]
  exact add_right_comm _ _ _

private lemma raw_phase_real (hr : ∀ z, Z (conj z) = conj (Z z))
    (α : ℝ) (y t : ℂ) :
    rawPhase Z α (conj y) (conj t) = conj (rawPhase Z α y t) := by
  simp only [rawPhase, hr, map_add, map_mul, map_sub, Complex.conj_ofReal]

private lemma raw_analytic_comp {f : ComplexPlane → ℂ} {g : Fn}
    {z : ComplexPlane} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  exact hg.comp hf

theorem transport_raw (h : Prepared L Ω V A R Z α M B S e)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip S) ∧
      (∀ z ∈ strip S, coeff L V α (z+period) = coeff L V α z) ∧
       ∀ z ∈ strip S, coeff L V α (conj z) = conj (coeff L V α z))
    (hm : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ S^2*e/16 → Moves (step L V A R Z α t) S e B)
    (C : ℝ) :
    Joint.Raw α (S/2) (S^2*e/16) (transport L V A Z α C) := by
  have hmem : ∀ z ∈ Joint.closedBox α (S/2) (S^2*e/16),
      rawPhase Z α z.1 z.2 ∈ strip S := by
    intro z hz
    have hg : |(rawPhase Z α z.1 z.2).im| ≤ 3*S/4 :=
      (hm z.2 hz.2).g z.1 hz.1
    change |(rawPhase Z α z.1 z.2).im| ≤ S
    linarith [h.hs]
  rw [raw_transport_formula L V A Z α C h.an]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hy : AnalyticAt ℂ (fun w : ComplexPlane => w.1) z := by
      change AnalyticAt ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) z
      apply ContinuousLinearMap.analyticAt
    have ht : AnalyticAt ℂ (fun w : ComplexPlane => w.2) z := by
      change AnalyticAt ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) z
      apply ContinuousLinearMap.analyticAt
    have hc (c : ℂ) : AnalyticAt ℂ (fun _ : ComplexPlane => c) z := by
      apply analyticAt_const
    have he : AnalyticAt ℂ (fun w : ComplexPlane => w.2 - (α : ℂ)) z :=
      ht.sub (hc α)
    have hZy : AnalyticAt ℂ (fun w : ComplexPlane => Z w.1) z :=
      raw_analytic_comp (f := fun w : ComplexPlane => w.1) (g := Z)
        hy (h.an z.1 (mem_univ _))
    have hZt : AnalyticAt ℂ (fun w : ComplexPlane => Z (w.1+w.2)) z :=
      raw_analytic_comp (f := fun w : ComplexPlane => w.1+w.2) (g := Z)
        (hy.add ht) (h.an (z.1+z.2) (mem_univ _))
    have hZd : AnalyticAt ℂ (fun w : ComplexPlane => deriv Z w.1) z :=
      raw_analytic_comp (f := fun w : ComplexPlane => w.1) (g := deriv Z)
        hy (h.an z.1 (mem_univ _)).deriv
    have hg : AnalyticAt ℂ (fun w : ComplexPlane => rawPhase Z α w.1 w.2) z :=
      hy.add (he.mul hZy)
    have hA : AnalyticAt ℂ
        (fun w : ComplexPlane => A (rawPhase Z α w.1 w.2)) z :=
      raw_analytic_comp
        (f := fun w : ComplexPlane => rawPhase Z α w.1 w.2) (g := A)
        hg (h.lift.flux.1 _ (hmem z hz))
    have hcoeff : AnalyticAt ℂ
        (fun w : ComplexPlane => coeff L V α (rawPhase Z α w.1 w.2)) z :=
      raw_analytic_comp
        (f := fun w : ComplexPlane => rawPhase Z α w.1 w.2) (g := coeff L V α)
        hg (ha.1 _ (hmem z hz))
    have hd := he.mul ((hc 1).add (hZt.sub hZy))
    have hJ := hA.add (hcoeff.mul hd)
    have hdg := (hc 1).add (he.mul hZd)
    exact (hdg.mul hJ).sub (he.mul (hc C))
  · intro z hz
    have hshift : Z (z.1 + period + z.2) = Z (z.1 + z.2) := by
      rw [add_right_comm z.1 (period : ℂ) z.2, h.per (z.1+z.2)]
    simp only [raw_phase_period h.per α z.1 z.2,
      h.lift.flux.2.1 (rawPhase Z α z.1 z.2),
      ha.2.1 (rawPhase Z α z.1 z.2) (hmem z hz),
      raw_deriv_periodic h.an h.per z.1, hshift, h.per z.1]
  · intro z hz
    have hshift : Z (conj z.1 + conj z.2) = conj (Z (z.1+z.2)) := by
      rw [← map_add, h.real]
    simp only [raw_phase_real h.real α z.1 z.2,
      h.lift.flux.2.2 _ (hmem z hz), ha.2.2 _ (hmem z hz),
      raw_deriv_real h.an h.real z.1, hshift, h.real,
      map_add, map_sub, map_mul, map_one, Complex.conj_ofReal]

end Origin

end TwistBand
