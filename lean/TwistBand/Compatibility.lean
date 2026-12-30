-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.JetLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Division Joint Spectral

/-- The exact rational lift gives a local analytic family simply by keeping
the phase correction fixed. The resonant Fourier derivatives vanish for
this family even though the full parameter derivative need not vanish. -/
theorem compatibility {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {p : Node.Problem} {r d M E N P ε ρ : ℝ} {γ : ℝ → ℝ → ℝ} {A : Set ℝ} {V : Trial}
    (h : Node.BallData p Ω r d M E N P ε)
    (gen : Generating F U Ω p.L) (hr : 6*d < r) (hp : 0 < ρ) (hpd : ρ ≤ d)
    (leaves : ∀ c ∈ A, InvariantGraph F (γ c))
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hv' : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (hb : ∀ x : ℝ, ∀ a b : ℂ, ‖a‖ ≤ d → ‖b‖ ≤ d →
      inBand γ A (p.V (x+a)).re (L₁ p.L (p.V (x+a)) (p.V (x+p.t+b))).re)
    (hl : Shape p.t r ρ V) (he : EqOn p.V (sectionAt V p.t) (strip r))
    (hf : tube Ω V p.t (r-4*d) ρ d) :
    let u := Node.radius d P ε
    ∃ w : Fn, Compatible p.L V p.t (r-4*d) ρ (p.q*u) u w := by
  have hd := h.hd
  obtain ⟨v,ha,hper,hsym,hu,hvD,hvE⟩ :=
    Node.rational_phase h gen (by linarith) leaves hv hv' hb
  let R := r-4*d
  let w := localize (r-2*d) v
  let u := Node.radius d P ε
  have hR : 2*ρ < R := by unfold R; linarith
  have hsub : R+ρ ≤ r-2*d := by unfold R; linarith
  have hsub' : R+ρ < r-2*d := by unfold R; linarith
  have hfield : StripFunction (R+ρ) w := localize_strip hsub' ha hper hsym
  have hval : supBound w (R+ρ) (p.q*u) := by
    intro y hy
    have hy' : y ∈ strip (r-2*d) := le_trans hy hsub
    rw [show w y = v y from localize_eq _ hy']
    exact hu y hy'
  have hqu : (p.q:ℝ)*u ≤ d := by
    have hfit := h.estimates.2.2.1
    unfold u
    linarith
  have hrr : R ≤ R+ρ := le_add_of_nonneg_right hp.le
  have hsl : R+d ≤ r := by unfold R; linarith
  have hsubV : closedBox p.t (R+d) ρ ⊆ closedBox p.t r ρ :=
    fun _ hz => ⟨hz.1.trans hsl,hz.2⟩
  have hw := strip_restrict hrr hfield
  have hn : supBound w R (p.q*u) := fun _ hz => hval _ (le_trans hz hrr)
  have hshape : Shape p.t R ρ (compose V w) :=
    compose_shape (b:=d)
      ⟨hl.analytic.mono hsubV,fun z hz => hl.degree z (hsubV hz),
        fun z hz => hl.real z (hsubV hz)⟩ hw (fun _ hz => (hn _ hz).trans hqu)
  have hfits : Joint.fits Ω p.t R ρ (compose V w) := by
    intro z hz
    have ht : |z.2.im| ≤ ρ := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z.2 - (p.t:ℂ))).trans hz.2
    have hmem : z.1+z.2 ∈ strip (R+ρ) := by
      change |(z.1+z.2).im| ≤ R+ρ
      rw [Complex.add_im]
      exact (abs_add_le _ _).trans (add_le_add hz.1 ht)
    exact hf z hz _ _ ((hn z.1 hz.1).trans hqu) ((hval _ hmem).trans hqu)
  have heq (z : ℂ) (hz : z ∈ strip R) :
      compose V w z p.t = p.V (z+v z) := by
    have hz' : z ∈ strip (r-2*d) := le_trans hz (hrr.trans hsub)
    have hmem : z+v z ∈ strip r := by
      change |(z+v z).im| ≤ r
      rw [Complex.add_im]
      exact (abs_add_le _ _).trans
        ((add_le_add hz ((Complex.abs_im_le_norm _).trans ((hu _ hz').trans hqu))).trans hsl)
    unfold compose
    rw [show w z = v z from localize_eq _ hz']
    exact (he hmem).symm
  have hexact : ∀ z ∈ openStrip R, eqn p.L (compose V w) z p.t = 0 := by
    intro z hz
    have hz' : z ∈ strip R := (show |z.im| < R from hz).le
    have hplus : z+(p.t:ℂ) ∈ strip R := by simpa [strip] using hz'
    have hminus : z-(p.t:ℂ) ∈ strip R := by simpa [strip] using hz'
    unfold eqn
    rw [heq z hz',heq _ hplus,heq _ hminus]
    exact hvE z (le_trans hz' (hrr.trans hsub))
  refine ⟨w,hshape,hw,hn,?_,hexact,fun _ hres =>
    resonant_vanishing gen hp hR hshape hfits hexact hres⟩
  intro a hac
  have hrow : rowPower 2 (Phase.delta p.t w) a = rowPower 2 (Phase.delta p.t v) a := by
    unfold rowPower
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    let z := (x:ℂ)+(a:ℂ)*Complex.I
    have hz : z ∈ strip (r-2*d) := by simpa [z,strip,Complex.mul_im] using hac.trans (hrr.trans hsub)
    have hzp : z+(p.t:ℂ) ∈ strip (r-2*d) := by simpa [strip] using hz
    change ‖w (z+p.t)-w z‖^2 = ‖v (z+p.t)-v z‖^2
    rw [show w (z+p.t) = v (z+p.t) from localize_eq _ hzp, show w z = v z from localize_eq _ hz]
  exact hrow.le.trans (hvD a (hac.trans (hrr.trans hsub)))

end Jet

end TwistBand
