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
theorem remnant_eqn (L : ComplexPlane → ℂ) (V A R w : Trial) (r : ℝ)
    (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (α:ℂ), ∀ y : ℝ,
      Jet.E L (reparam V w) y z =
        backward (sectionAt (cut r (fluxAt L V A w)) z + sectionAt (cut r (excess L V A w)) z) z y +
          R y z + cut r (remnant L V A R w) y z := by
  have hop : IsOpen {z : ℂ | |z.im| < r} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hnear : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), |z.im| < r :=
    hop.mem_nhds (by simpa using hr)
  filter_upwards [hnear] with z hz
  intro y
  have hy : (y : ℂ) ∈ strip r := by
    simpa [strip] using hr.le
  have hyz : (y : ℂ) - z ∈ strip r := by
    simpa [strip] using hz.le
  have hcut (B : Trial) (x : ℂ) (hx : x ∈ strip r) :
      cut r B x z = B x z := by
    change localize r (sectionAt B z) x = sectionAt B z x
    apply localize_eq
    exact hx
  have hsum (x : ℂ) (hx : x ∈ strip r) :
      (sectionAt (cut r (fluxAt L V A w)) z +
        sectionAt (cut r (excess L V A w)) z) x =
        transport L V A w x z := by
    change cut r (fluxAt L V A w) x z + cut r (excess L V A w) x z =
      transport L V A w x z
    rw [hcut (fluxAt L V A w) x hx, hcut (excess L V A w) x hx]
    unfold excess
    ring
  rw [backward, hsum _ hy, hsum _ hyz, hcut (remnant L V A R w) _ hy]
  change euler L (sectionAt (reparam V w) z) z y =
    (transport L V A w y z - transport L V A w (y-z) z) +
      R y z + remnant L V A R w y z
  simp only [remnant, defect, backward, sectionAt]
  ring

end Joint

end TwistBand
