-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

private lemma node_strip_mono {x y : ℝ} (hxy : x ≤ y) :
    strip x ⊆ strip y := by
  intro z hz
  exact le_trans (show |z.im| ≤ x from hz) hxy

private lemma node_raw_slice (hc : Raw α b d H)
    (ht : ‖t - (α : ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt H t) (strip b) := by
  intro z hz
  change AnalyticAt ℂ (Function.uncurry H ∘ (fun y : ℂ => (y,t))) z
  apply AnalyticAt.comp (f := fun y : ℂ => (y,t))
  · exact hc.an (z,t) ⟨hz,ht⟩
  · have hid : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
    have hconst : AnalyticAt ℂ (fun _ : ℂ => t) z := analyticAt_const
    first
    | exact hid.prodMk hconst
    | exact hid.prod hconst
    | fun_prop

private lemma node_coeff_agreement {f : Fn}
    (hdom : r+8*a ≤ r')
    (hf : EqOn f (sectionAt V α) (strip r'))
    (hf' : EqOn (deriv f) (deriv (sectionAt V α)) (strip (r+8*a))) :
    EqOn (coeff L f α) (sectionAt (coeffAt L V) α) (strip (r+8*a)) := by
  intro z hz
  have hz' : z + (α : ℂ) ∈ strip (r+8*a) := by
    simpa [strip] using hz
  have hsub := node_strip_mono hdom
  change deriv f z * deriv f (z+(α:ℂ)) *
    L₁₂ L (f z) (f (z+(α:ℂ))) = _
  rw [hf' hz, hf' hz', hf (hsub hz), hf (hsub hz')]
  <;> rfl

private lemma node_coeff_analytic {f : Fn}
    (hc : Raw α (r+6*a) d (coeffAt L V))
    (ha : 0 < a) (hd : 0 ≤ d)
    (hag : EqOn (coeff L f α) (sectionAt (coeffAt L V) α)
      (strip (r+8*a))) :
    AnalyticOnNhd ℂ (coeff L f α) (strip (r+6*a)) := by
  have ht : ‖(α : ℂ) - (α : ℂ)‖ ≤ d := by simpa using hd
  intro z hz
  have han := node_raw_slice hc ht z hz
  apply han.congr
  filter_upwards [Metric.closedBall_mem_nhds z (show 0 < 2*a by positivity)]
    with y hy
  have hy' : y ∈ strip (r+8*a) := by
    rw [show r+8*a = (r+6*a)+2*a by ring]
    exact phase_closedBall_subset hz hy
  first
  | exact (hag hy').symm
  | exact hag hy'

set_option maxHeartbeats 800000 in
theorem node_bounds {i : ℤ} {q : ℕ} {f : Fn} (hq : 0 < q)
    (hi : IsCoprime i (q:ℤ)) (hα : α = Disk.center q i)
    (h : Patch L Ω γ K V α r' d a M) (he : Errors L α r' d s e V A R)
    (hc : Raw α (r+6*a) d (coeffAt L V))
    (hr : 0 < r) (ha : 0 < a) (hdom : r+8*a ≤ r') (hd : 0 ≤ d)
    (hmesh : a ≤ period/q)
    (hf : EqOn f (sectionAt V α) (strip r'))
    (hv : AnalyticOnNhd ℂ f (strip (r+8*a)))
    (hf' : EqOn (deriv f) (deriv (sectionAt V α)) (strip (r+8*a))) :
    Node.Bounds ⟨L,f,sectionAt A α,sectionAt R α,α,q⟩ Ω r a M := by
  have ht : ‖(α : ℂ) - (α : ℂ)‖ ≤ d := by simpa using hd
  have h8 := node_strip_mono hdom
  have h6 : strip (r+6*a) ⊆ strip (r+8*a) :=
    node_strip_mono (by linarith only [ha])
  have h4 : strip (r+4*a) ⊆ strip (r+8*a) :=
    node_strip_mono (by linarith only [ha])
  have hgrid : a/4 ≤ period/(q:ℝ) := by
    exact le_trans (by linarith only [ha] : a/4 ≤ a) hmesh
  have hspeed : ∀ z ∈ strip (r+8*a),
      GoodValue M⁻¹ M (deriv f z) := by
    intro z hz
    rw [hf' hz]
    exact h.speed (z,(α:ℂ)) ⟨h8 hz,ht⟩
  have hedgeFull : ∀ z ∈ strip (r+8*a), ∀ x ∈ strip (r+8*a),
      ‖x-(z+(α:ℂ))‖ ≤ 2*a →
      (f z,f x) ∈ Ω ∧ ‖L₁₂ L (f z) (f x)‖ ≤ M ∧
      inBand γ K (f z).re (L₁ L (f z) (f x)).re ∧
      GoodValue M⁻¹ M (deriv f z * deriv f x * L₁₂ L (f z) (f x)) := by
    intro z hz x hx hzx
    rw [hf (h8 hz), hf (h8 hx), hf' hz, hf' hx]
    exact h.edge (z,(α:ℂ)) ⟨h8 hz,ht⟩ x (h8 hx) hzx
  have hedge : ∀ z ∈ strip (r+8*a), ∀ x ∈ strip (r+8*a),
      ‖x-(z+(α:ℂ))‖ ≤ 2*a →
      (f z,f x) ∈ Ω ∧ ‖L₁₂ L (f z) (f x)‖ ≤ M := by
    intro z hz x hx hzx
    have hh := hedgeFull z hz x hx hzx
    exact ⟨hh.1,hh.2.1⟩
  have hag : EqOn (coeff L f α) (sectionAt (coeffAt L V) α)
      (strip (r+8*a)) :=
    node_coeff_agreement hdom hf hf'
  have hca : AnalyticOnNhd ℂ (coeff L f α) (strip (r+6*a)) :=
    node_coeff_analytic hc ha hd hag
  have hgood : ∀ z ∈ strip (r+6*a),
      GoodValue M⁻¹ M (coeff L f α z) := by
    intro z hz
    have hz8 := h6 hz
    have hz' : z + (α : ℂ) ∈ strip (r+8*a) := by
      simpa [strip] using hz8
    have hzero : ‖z + (α:ℂ) - (z + (α:ℂ))‖ ≤ 2*a := by
      rw [sub_self, norm_zero]
      positivity
    exact (hedgeFull z hz8 (z+(α:ℂ)) hz' hzero).2.2.2
  have hA : AnalyticOnNhd ℂ (sectionAt A α) (strip (r+6*a)) := by
    intro z hz
    exact Projected.slice_analytic he.flux ht z (h8 (h6 hz))
  have hR : AnalyticOnNhd ℂ (sectionAt R α) (strip (r+6*a)) := by
    intro z hz
    exact Projected.slice_analytic he.residue ht z (h8 (h6 hz))
  have hAp : Function.Periodic (sectionAt A α) (period:ℂ) :=
    he.flux.per α ht
  have hRp : Function.Periodic (sectionAt R α) (period:ℂ) :=
    he.residue.per α ht
  have hpair : ∀ z ∈ strip (r+4*a),
      euler L f α z = backward (sectionAt A α) α z + sectionAt R α z := by
    intro z hz
    have hz8 := h4 hz
    have hz' : z + (α : ℂ) ∈ strip (r+8*a) := by
      simpa [strip] using hz8
    have hz'' : z - (α : ℂ) ∈ strip (r+8*a) := by
      simpa [strip] using hz8
    have hzr : |z.im| ≤ r' := h8 hz8
    have hp := he.eqn (z,(α:ℂ)) ⟨hzr,ht⟩ (by simpa using hzr)
    unfold euler
    rw [hf' hz8, hf (h8 hz8), hf (h8 hz'), hf (h8 hz'')]
    exact hp
  exact {
    hr := hr
    hd := ha
    hm := h.size
    hq := hq
    ht := ⟨i, hi, hα⟩
    grid := hgrid
    lift := hv
    speed := hspeed
    edge := hedge
    coef := ⟨hca, hgood⟩
    flux := ⟨hA, hAp⟩
    rem := ⟨hR, hRp⟩
    pair := hpair
  }

end Joint

end TwistBand
