-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Cutoff Spectral
open scoped ComplexConjugate

/-- Use a global periodic representative while keeping all evaluations
of the generating function within its holomorphic domain. -/
def localize (r : ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  if |z.im| ≤ r then E z else 0

theorem localize_eq {r : ℝ} {z : ℂ} (E : ℂ → ℂ) (hz : z ∈ strip r) :
    localize r E z = E z := if_pos hz

theorem localize_real {r : ℝ} (hr : 0 ≤ r) (E : ℂ → ℂ) (x : ℝ) :
    localize r E x = E x := localize_eq E (by simpa [strip])

theorem localize_strip {r d : ℝ} (hd : d < r) {E : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ E (strip r))
    (hp : ∀ z ∈ strip r, E (z+period) = E z)
    (hs : ∀ z ∈ strip r, E (conj z) = conj (E z)) :
    StripFunction d (localize r E) := by
  constructor
  · intro z hz
    have hnear : ∀ᶠ w in 𝓝 z, |Complex.im w| < r :=
      (Complex.continuous_im.abs.isOpen_preimage _ isOpen_Iio).mem_nhds
        (lt_of_le_of_lt hz hd)
    exact (ha z (le_trans hz hd.le)).congr
      (hnear.mono fun w hw => (localize_eq E (show w ∈ strip r from hw.le)).symm)
  constructor
  · intro z
    have hshift : (z + period).im = z.im := by simp
    unfold localize
    rw [hshift]
    split
    · exact hp z (by assumption)
    · rfl
  · intro z hz
    have hz' : z ∈ strip r := le_trans hz hd.le
    rw [localize_eq E hz', localize_eq E (show conj z ∈ strip r by simpa [strip] using hz'), hs z hz']

theorem strip_restrict {s r : ℝ} (hs : s ≤ r) {E : ℂ → ℂ}
    (he : StripFunction r E) : StripFunction s E :=
  ⟨fun z hz => he.1 z (le_trans hz hs), he.2.1, fun z hz => he.2.2 z (le_trans hz hs)⟩

theorem real_input_of_strip {s : ℝ} (hs : 0 ≤ s) {E : ℂ → ℂ} (he : StripFunction s E) :
    admissibleInput (Row.trace E) := by
  constructor
  · have hc : Continuous (fun x : ℝ => E x) :=
      he.1.continuousOn.comp_continuous Complex.continuous_ofReal
        (fun x => by simp [strip,hs])
    exact Complex.continuous_re.comp hc
  · intro x
    simp only [Row.trace, Complex.ofReal_add, he.2.1 x]

end TwistBand
