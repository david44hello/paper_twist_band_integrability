-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma approx_triangle (x y z : ℂ) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private lemma approx_real_norm (a : ℝ) :
    ‖(a : ℂ)‖ = |a| := by
  simp [Real.norm_eq_abs]

private lemma approx_cast_norm (a b : ℝ) :
    ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub]
  exact approx_real_norm (a - b)

private lemma approx_transfer {z : ℂ} {a b δ ρ : ℝ}
    (hz : ‖z - (a : ℂ)‖ ≤ δ) (hab : |a - b| ≤ ρ/2)
    (hd : δ ≤ ρ/2) :
    ‖z - (b : ℂ)‖ ≤ ρ := by
  calc
    ‖z - (b : ℂ)‖ ≤ ‖z - (a : ℂ)‖ + ‖(a : ℂ) - (b : ℂ)‖ :=
      approx_triangle z (a : ℂ) (b : ℂ)
    _ ≤ ρ/2 + ρ/2 := by
      rw [approx_cast_norm]
      exact add_le_add (hz.trans hd) hab
    _ = ρ := by ring

private lemma approx_displacement {v z : ℂ} {a δ M : ℝ}
    (hv : ‖v - (a : ℂ)‖ ≤ δ) (hz : |z.im| ≤ δ)
    (ha : |a - z.re| + 2 ≤ M) (hd : δ ≤ 1) :
    ‖v - z‖ ≤ M := by
  have him : ‖(z.re : ℂ) - z‖ = |z.im| := by
    have heq : (z.re : ℂ) - z = -((z.im : ℂ) * Complex.I) := by
      calc
        (z.re : ℂ) - z =
            (z.re : ℂ) - ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
        _ = -((z.im : ℂ) * Complex.I) := by ring
    rw [heq, norm_neg, norm_mul, Complex.norm_I, mul_one]
    exact approx_real_norm z.im
  have h₁ := approx_triangle v (a : ℂ) z
  have h₂ := approx_triangle (a : ℂ) (z.re : ℂ) z
  rw [approx_cast_norm, him] at h₂
  linarith only [h₁, h₂, hv, hz, ha, hd]

private lemma approx_edge {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {u : ℝ → ℝ}
    {α M ρ δ r d : ℝ} {V : Trial}
    (h : Reference L Ω γ K u α M ρ) (hd : δ ≤ ρ/2)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (hn : close u α r d δ V) (hdisk : d ≤ δ)
    (y t : ℂ) (hy : (y,t) ∈ closedBox α r d)
    (hp : (y+t,t) ∈ closedBox α r d) :
    Metric.ball (V y t, V (y+t) t) M⁻¹ ⊆ Ω ∧
    inBand γ K (V y t).re (L₁ L (V y t) (V (y+t) t)).re ∧
    GoodValue M⁻¹ M (slope V y t) ∧
    GoodValue M⁻¹ M (coeff L (sectionAt V t) t y) := by
  have hδ : δ ≤ ρ := by
    linarith only [hd, h.slack]
  have ht : |t.re - α| ≤ δ := by
    have ht' : ‖t - (α : ℂ)‖ ≤ d := hy.2
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (t - (α : ℂ))).trans (ht'.trans hdisk)
  have harg : |(y+t).re - (y.re+α)| ≤ δ := by
    rw [Complex.add_re,
      show y.re + t.re - (y.re + α) = t.re - α by ring]
    exact ht
  obtain ⟨hu, hdu⟩ := hshift (y+t).re (y.re+α) harg
  obtain ⟨hx, hv⟩ := hn (y,t) hy
  obtain ⟨hX, hw⟩ := hn (y+t,t) hp
  have hX' : ‖V (y+t) t - (u (y.re+α) : ℂ)‖ ≤ ρ :=
    approx_transfer hX hu hd
  have hw' : ‖slope V (y+t) t - Complex.ofReal (deriv u (y.re+α))‖ ≤ ρ :=
    approx_transfer hw hdu hd
  have hed := h.edge y.re (V y t) (V (y+t) t) (hx.trans hδ) hX'
  exact ⟨hed.1, hed.2.2.1,
    h.speed y.re (slope V y t) (hv.trans hδ),
    hed.2.2.2 (slope V y t) (slope V (y+t) t) (hv.trans hδ) hw'⟩

theorem final_approx {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {u : ℝ → ℝ} {α M ρ δ c s : ℝ} {V : Trial} {m : ℕ}
    (h : Reference L Ω γ K u α M ρ) (hd : δ ≤ ρ/2) (hd1 : δ ≤ 1)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (hs : 0 < s) (hs1 : s ≤ 1) (hc : 0 < c) (hc1 : c*s ≤ δ)
    (hv : Shape α (2*c*s) (c*s^2) V) (hn : close u α (2*c*s) (c*s^2) δ V)
    (he : small L α (2*c*s) (c*s^2) (s^m) V) :
    Approximate L Ω γ K α c M⁻¹ M s m V := by
  have hs2 : s^2 ≤ s := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left hs1 hs.le
  have hcs : c*s^2 ≤ c*s :=
    mul_le_mul_of_nonneg_left hs2 hc.le
  have hrad : c*s + c*s^2 ≤ 2*c*s := by
    linarith only [hcs]
  have hwide : box α (c*s+c*s^2) (c*s^2) ⊆
      closedBox α (2*c*s) (c*s^2) := by
    intro z hz
    exact ⟨hz.1.le.trans hrad, hz.2.le⟩
  have hinner : ∀ z ∈ box α (c*s) (c*s^2),
      z ∈ closedBox α (2*c*s) (c*s^2) ∧
      |z.1.im| + |z.2.im| ≤ 2*c*s ∧
      (z.1+z.2,z.2) ∈ closedBox α (2*c*s) (c*s^2) ∧
      (z.1-z.2,z.2) ∈ closedBox α (2*c*s) (c*s^2) := by
    intro z hz
    change |z.1.im| < c*s ∧ ‖z.2 - (α : ℂ)‖ < c*s^2 at hz
    have ht : |z.2.im| ≤ c*s^2 := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z.2 - (α : ℂ))).trans hz.2.le
    have hsum : |z.1.im| + |z.2.im| ≤ 2*c*s :=
      (add_le_add hz.1.le ht).trans hrad
    have hy : |z.1.im| ≤ 2*c*s :=
      (le_add_of_nonneg_right (abs_nonneg z.2.im)).trans hsum
    have hp : |(z.1+z.2).im| ≤ 2*c*s := by
      rw [Complex.add_im]
      exact (abs_add_le z.1.im z.2.im).trans hsum
    have hm : |(z.1-z.2).im| ≤ 2*c*s := by
      rw [Complex.sub_im, sub_eq_add_neg]
      have hab := abs_add_le z.1.im (-z.2.im)
      rw [abs_neg] at hab
      exact hab.trans hsum
    exact ⟨⟨hy, hz.2.le⟩, hsum, ⟨hp, hz.2.le⟩, ⟨hm, hz.2.le⟩⟩
  have edge := approx_edge h hd hshift hn (hcs.trans hc1)
  refine ⟨fun z hz => hv.analytic z (hwide hz),
    fun z hz => hv.degree z (hwide hz),
    fun z hz => hv.real z (hwide hz), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz₀, _, hp, _⟩ := hinner z hz
    have hx := (hn z hz₀).1
    have him : |z.1.im| ≤ δ := hz.1.le.trans hc1
    exact ⟨approx_displacement hx him (h.disp z.1.re) hd1,
      (edge z.1 z.2 hz₀ hp).2.2⟩
  · intro z hz
    obtain ⟨hz₀, hsum, _, _⟩ := hinner z hz
    exact he z hz₀ hsum
  · intro z hz
    obtain ⟨hz₀, _, hp, hm⟩ := hinner z hz
    have hback := (edge (z.1-z.2) z.2 hm (by
      rw [sub_add_cancel]
      exact hz₀)).1
    rw [sub_add_cancel] at hback
    exact ⟨(edge z.1 z.2 hz₀ hp).1, hback⟩
  · intro y t ht
    have hz : ((y : ℂ), (t : ℂ)) ∈ box α (c*s) (c*s^2) := by
      change |(y : ℂ).im| < c*s ∧ ‖(t : ℂ) - (α : ℂ)‖ < c*s^2
      rw [Complex.ofReal_im, abs_zero, approx_cast_norm]
      exact ⟨mul_pos hc hs, ht⟩
    obtain ⟨hy, _, hp, _⟩ := hinner _ hz
    rw [Complex.ofReal_add]
    exact (edge (y : ℂ) (t : ℂ) hy hp).2.1

end Joint

end TwistBand
