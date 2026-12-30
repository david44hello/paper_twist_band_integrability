-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
open scoped ComplexConjugate

private lemma flux_strip_mono {d b : ℝ} (h : d ≤ b) :
    strip d ⊆ strip b := by
  intro z hz
  exact le_trans (show |z.im| ≤ d from hz) h

private lemma flux_comp_at {f g : Fn} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (f ∘ g) z := by
  first
  | exact hf.comp hg
  | exact hf.comp z hg

private lemma flux_delta_strip {b : ℝ} {w : Fn}
    (hw : StripFunction b w) (α : ℝ) :
    StripFunction b (Phase.delta α w) := by
  have hs : ∀ z ∈ strip b, z + (α : ℂ) ∈ strip b := by
    intro z hz
    simpa [strip] using hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hid : AnalyticAt ℂ (fun y : ℂ => y) z := by
      apply analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => (α : ℂ)) z := by
      apply analyticAt_const
    have ht : AnalyticAt ℂ (fun y : ℂ => y + (α : ℂ)) z :=
      hid.add hc
    have hcomp := flux_comp_at (g := fun y : ℂ => y + (α : ℂ))
      (hw.1 _ (hs z hz)) ht
    exact hcomp.sub (hw.1 z hz)
  · intro z
    unfold Phase.delta
    rw [add_right_comm z (period : ℂ) (α : ℂ),
      hw.2.1 (z + α), hw.2.1 z]
  · intro z hz
    unfold Phase.delta
    rw [map_sub, ← hw.2.2 (z + α) (hs z hz), ← hw.2.2 z hz,
      map_add, Complex.conj_ofReal]

private lemma flux_deriv_period {b : ℝ} {g : Fn}
    (hg : LiftOn b g) {z : ℂ} (hz : z ∈ strip b) :
    deriv g (z + period) = deriv g z := by
  have hp : z + (period : ℂ) ∈ strip b := by
    simpa [strip] using hz
  have hd := Phase.hasDerivAt_shift (period : ℂ) g z
    (hg.an _ hp).differentiableAt
  have he : Phase.shift (period : ℂ) g = fun y => g y + period :=
    funext hg.period_eq
  rw [he] at hd
  exact hd.unique
    ((hg.an z hz).differentiableAt.hasDerivAt.add_const (period : ℂ))

private lemma flux_deriv_limit {f : Fn} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    Tendsto (fun t : ℂ => t⁻¹ * (f (z + t) - f z))
      (𝓝[≠] 0) (𝓝 (deriv f z)) := by
  simpa only [smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt)

private lemma flux_deriv_real {b : ℝ} {g : Fn}
    (hg : LiftOn b g) {z : ℂ} (hz : |z.im| < b) :
    deriv g (conj z) = conj (deriv g z) := by
  have hz₀ : z ∈ strip b := hz.le
  have hz₁ : conj z ∈ strip b := by
    simpa [strip] using hz.le
  have hc : Continuous (fun t : ℂ => conj t) := continuous_star
  have hc₀ : Tendsto (fun t : ℂ => conj t)
      (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [map_zero] using hc.tendsto (0 : ℂ)
  have hc' : Tendsto (fun t : ℂ => conj t)
      (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_inf.mpr
      ⟨hc₀.mono_left nhdsWithin_le_nhds, tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    change conj t ≠ 0
    intro he
    apply ht
    simpa using congrArg (fun u : ℂ => conj u) he
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, |(z + t).im| < b := by
    have hcim : Continuous (fun t : ℂ => |(z + t).im|) := by
      fun_prop
    have hlt : |(z + (0 : ℂ)).im| < b := by
      simpa using hz
    exact (hcim.tendsto 0).eventually
      (show ∀ᶠ x : ℝ in 𝓝 (|(z + (0 : ℂ)).im|), x < b from
        Iio_mem_nhds hlt)
  have hnear' : ∀ᶠ t : ℂ in 𝓝[≠] 0, |(z + t).im| < b :=
    hnear.filter_mono nhdsWithin_le_nhds
  have h₁ := (flux_deriv_limit (hg.an _ hz₁).differentiableAt).comp hc'
  have h₂ := (hc.tendsto (deriv g z)).comp
    (flux_deriv_limit (hg.an z hz₀).differentiableAt)
  refine tendsto_nhds_unique ?_ h₂
  refine h₁.congr' ?_
  filter_upwards [hnear'] with t ht
  have he := hg.real (z + t) ht.le
  rw [map_add] at he
  simp only [Function.comp_apply, he, hg.real z hz₀, map_mul,
    map_inv₀, map_sub]

private lemma flux_localize {r d b c : ℝ} {g A a D : Fn}
    (hr : r < d) (hd : d < b) (hb : b ≤ c)
    (hg : LiftOn b g)
    (hA : StripFunction c A)
    (hD : StripFunction b D)
    (ha : AnalyticOnNhd ℂ a (strip c))
    (hp : ∀ z ∈ strip c, a (z + period) = a z)
    (hreal : ∀ z ∈ strip c, a (conj z) = conj (a z))
    (hm : MapsTo g (strip d) (strip c)) :
    StripFunction r (localize d (fun z =>
      deriv g z * (A (g z) + a (g z) * D z) -
        (A z + a z * D z))) := by
  have hi := flux_strip_mono hd.le
  have hu := flux_strip_mono hb
  refine localize_strip hr ?_ ?_ ?_
  · intro z hz
    have hz' := hi hz
    have hz'' := hu hz'
    have hgz := hg.an z hz'
    have hDz := hD.1 z hz'
    have hAg := flux_comp_at (g := g) (hA.1 _ (hm hz)) hgz
    have hag := flux_comp_at (g := g) (ha _ (hm hz)) hgz
    exact (hgz.deriv.mul (hAg.add (hag.mul hDz))).sub
      ((hA.1 z hz'').add ((ha z hz'').mul hDz))
  · intro z hz
    have hz' := hi hz
    have hz'' := hu hz'
    simp only [flux_deriv_period hg hz', hg.period_eq z,
      hA.2.1 (g z), hp (g z) (hm hz), hD.2.1 z,
      hA.2.1 z, hp z hz'']
  · intro z hz
    have hz' := hi hz
    have hz'' := hu hz'
    have hlt : |z.im| < b :=
      lt_of_le_of_lt (show |z.im| ≤ d from hz) hd
    simp only [flux_deriv_real hg hlt, hg.real z hz',
      hA.2.2 (g z) (hm hz), hreal (g z) (hm hz),
      hD.2.2 z hz', hA.2.2 z hz'', hreal z hz'',
      map_sub, map_add, map_mul]

theorem update_flux_holomorphic {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip (r+4*(η*s))))
    (hp : ∀ z ∈ strip (r+4*(η*s)), coeff L V α (z+period) = coeff L V α z)
    (hreal : ∀ z ∈ strip (r+4*(η*s)), coeff L V α (conj z) = conj (coeff L V α z)) :
    let p := make L α V A R w
    StripFunction r (localize (r+η*s) p.X) := by
  let p := make L α V A R w
  change StripFunction r (localize (r + η*s) p.X)
  have hpos : 0 < η*s := mul_pos h.hη h.hs
  have hr : r < r + η*s := by
    linarith only [hpos]
  have hd : r + η*s < r + 2*(η*s) := by
    linarith only [hpos]
  have hb : r + 2*(η*s) ≤ r + 4*(η*s) := by
    linarith only [hpos]
  have hw := h.hw.regular
  have hg : LiftOn (r + 2*(η*s)) p.g := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hid : AnalyticAt ℂ (fun y : ℂ => y) z := by
        apply analyticAt_id
      exact hid.add (hw.1 z hz)
    · intro z
      change z + (period : ℂ) + w (z + period) = z + w z + period
      rw [hw.2.1 z, add_right_comm]
    · intro z hz
      change conj z + w (conj z) = conj (z + w z)
      rw [hw.2.2 z hz, map_add]
  have hks : k*s*e ≤ η*s := by
    linarith only [mul_le_mul_of_nonneg_right h.small h.hs.le, hpos]
  have hm : MapsTo p.g (strip (r + η*s)) (strip (r + 4*(η*s))) := by
    intro z hz
    have hz₀ : |z.im| ≤ r + η*s := hz
    have hz₁ := flux_strip_mono hd.le hz
    have hwz := (Complex.abs_im_le_norm (w z)).trans (h.hw.size z hz₁)
    change |(z + w z).im| ≤ r + 4*(η*s)
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith only [hz₀, hwz, hks, hpos])
  have hD : p.D = Phase.delta α w := p.D_same rfl
  have hX : p.X = (fun z =>
      deriv p.g z * (A (p.g z) + coeff L V α (p.g z) * Phase.delta α w z) -
        (A z + coeff L V α z * Phase.delta α w z)) := by
    unfold Phase.Step.X Phase.Step.J
    rw [hD] <;> rfl
  rw [hX]
  exact flux_localize hr hd hb hg h.hp.flux (flux_delta_strip hw α)
    ha hp hreal hm

end TwistBand
