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
theorem point_for_center (test : Tests L V α r d τ x b g N)
    (hn : n ∈ Projected.support N) (hi : |center n i-α| ≤ d) :
    ∃ (q : ℕ) (k : ℤ), 0 < q ∧ q ≤ N ∧ center n i = center q k ∧
      ∃ R c G X Y E f, Point L V R c G X Y E f (center q k) r τ x b g := by
  simp only [Projected.support, Finset.mem_erase, Finset.mem_Icc] at hn
  obtain ⟨hn0, hnlo, hnhi⟩ := hn
  have hnN : n.natAbs ≤ N := by omega
  obtain ⟨q, k, hq, hqn, hcop, heq⟩ :=
    Testing.reduced_center (i := i) hn0
  have hqN : q ≤ N := le_trans hqn hnN
  rw [heq] at hi
  exact ⟨q, k, hq, hqN, heq, test q k hq hqN hcop hi⟩

end Tilt

end TwistBand
