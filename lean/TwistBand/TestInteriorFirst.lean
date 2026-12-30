-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSample
public import TwistBand.TiltShiftCoeff
public import TwistBand.TiltLocal
public import TwistBand.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
open Testing Disk
variable {τ g h j : ℝ} {G X Y E : Trial} {f : Fn}

private lemma initial_trace {Z : Trial} (hr : 0 < r)
    (hZ : Joint.Field a r τ Z) (ht : ‖t-(a:ℂ)‖ ≤ τ) :
    Continuous (fun y : ℝ => Z y t) := by
  have h0 : |(0:ℝ)| ≤ r := by simpa using hr.le
  have heq : row (sectionAt Z t) 0 = fun y : ℝ => Z y t := by
    funext y
    simp [row, sectionAt]
  rw [← heq]
  exact continuous_row_parseval (slice_analytic hZ ht) h0

theorem initial_pole {c : Trial} (hr : 0 < r) (hτ : 0 ≤ τ)
    (pt : Point L V R c G X Y E f a r τ x b g) (hw : wave n a = 1) (hv : |v| ≤ r) :
    ‖atHeight v (coeffs (Jet.E L V)) n a‖ ≤ b := by
  have ha : ‖(a : ℂ) - (a : ℂ)‖ ≤ τ := by simpa using hτ
  have hc : coeffs (Jet.E L V) n a = coeffs R n a := by
    unfold coeffs
    apply congrArg (fun u : ℝ → ℂ => coefficient u n)
    funext y
    have hy : |(y : ℂ).im| ≤ r := by simpa using hr.le
    exact (pt.eqn ((y : ℂ), (a : ℂ)) ⟨hy, ha⟩).symm
  have hm := (root_criterion n (a : ℂ)).mpr hw
  have heq := fourier_relation (show |(a : ℂ).im| ≤ r by simpa using hr.le)
    (slice_analytic pt.sample.flux ha) (pt.sample.flux.per a ha)
    (slice_analytic pt.sample.quad ha) (pt.sample.quad.per a ha)
    (initial_trace hr pt.field ha) (initial_trace hr pt.sample.rest ha)
    pt.sample.eqn.self_of_nhds n
  have hzero := (root_compatible pt.sample.zero pt.sample.vanishing n
    (root_criterion _ _).mp).1
  have hY : Joint.Field a r 0 Y := pt.sample.rest.shrink le_rfl hτ
  have htest := test_residue hr hv (slice_analytic pt.field ha)
    (pt.field.per _ ha) hY (pt.sample.sizeY _ ha) hzero heq hm
  simpa only [atHeight, hc] using htest

end Tilt

end TwistBand
