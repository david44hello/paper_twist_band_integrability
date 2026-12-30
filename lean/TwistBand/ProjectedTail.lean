-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row

theorem tail_from_trig {s C ε : ℝ} {S : (ℝ → ℝ) → ℂ → ℂ}
    (hs : 0 < s) (hC : 0 < C) (hp : Projector s C S) (E p : ℂ → ℂ)
    (he : StripFunction s E)
    (ht : trig s 16 p) (hsym : ∀ x : ℝ, p x = (trace p x : ℂ))
    (hper : admissibleInput (trace p))
    (hb : ∀ z ∈ strip s, ‖E z - p z‖ ≤ ε) :
    ∀ z ∈ strip s, ‖E z - S (trace E) z‖ ≤ (1+C)*ε := by
  have haxis : ∀ x : ℝ, (x : ℂ) ∈ strip s := by
    intro x
    simp [strip, hs.le]
  have hcont : Continuous (fun x : ℝ => E (x : ℂ)) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro x
    exact (he.1 (x : ℂ) (haxis x)).continuousAt.comp
      (show ContinuousAt (fun t : ℝ => (t : ℂ)) x from
        Complex.continuous_ofReal.continuousAt)
  have hE : admissibleInput (trace E) := by
    refine ⟨Complex.continuous_re.comp hcont, ?_⟩
    intro x
    change (E ((x + period : ℝ) : ℂ)).re = (E (x : ℂ)).re
    rw [Complex.ofReal_add, he.2.1 (x : ℂ)]
  let f : ℝ → ℝ := fun x => trace E x - trace p x
  have hf : admissibleInput f := by
    refine ⟨hE.1.sub hper.1, ?_⟩
    intro x
    change trace E (x + period) - trace p (x + period) =
      trace E x - trace p x
    rw [hE.2 x, hper.2 x]
  have hfbound : ∀ x : ℝ, |f x| ≤ ε := by
    intro x
    change |(E (x : ℂ)).re - (p (x : ℂ)).re| ≤ ε
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hb (x : ℂ) (haxis x))
  have hsum : (fun x => f x + trace p x) = trace E := by
    funext x
    exact sub_add_cancel (trace E x) (trace p x)
  have hS := hp.add f (trace p) hf hper
  rw [hsum, hp.pass p ht hsym] at hS
  intro z hz
  rw [hS]
  calc
    ‖E z - (S f z + p z)‖ = ‖(E z - p z) - S f z‖ := by
      congr 1
      ring
    _ ≤ ‖E z - p z‖ + ‖S f z‖ := norm_sub_le _ _
    _ ≤ ε + C * ε :=
      add_le_add (hb z hz) (hp.supBound f hf ε hfbound z hz)
    _ = (1 + C) * ε := by ring

end TwistBand
