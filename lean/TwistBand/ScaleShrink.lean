-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders
public import TwistBand.JointClose
public import TwistBand.JointRestrict

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem errors_shrink {L : ComplexPlane → ℂ} {α r d r' d' s e e' : ℝ} {V A R : Trial}
    (hs : 0 < s) (hr : r' ≤ r) (hd : d' ≤ d) (he : 0 ≤ e) (hee : e ≤ e')
    (h : Errors L α r d s e V A R) : Errors L α r' d' s e' V A R := by
  have hbox : closedBox α r' d' ⊆ closedBox α r d := by
    intro z hz
    exact ⟨hz.1.trans hr, hz.2.trans hd⟩
  have hfield (F : Trial) (hf : Field α r d F) : Field α r' d' F := by
    exact ⟨fun z hz => hf.analytic z (hbox hz),
      fun t ht => hf.per t (ht.trans hd),
      fun z hz => hf.real z (hbox hz)⟩
  have hrow (p k : ℕ) (f : Fn) (hb : rowBound p f r (s^k * e)) :
      rowBound p f r' (s^k * e') := by
    intro v hv
    have hk : 0 ≤ s^k := pow_nonneg hs.le k
    exact (hb v (hv.trans hr)).trans
      (pow_le_pow_left₀ (mul_nonneg hk he)
        (mul_le_mul_of_nonneg_left hee hk) p)
  exact {
    lift := {
      analytic := fun z hz => h.lift.analytic z (hbox hz)
      degree := fun z hz => h.lift.degree z (hbox hz)
      real := fun z hz => h.lift.real z (hbox hz)
    }
    flux := hfield A h.flux
    residue := hfield R h.residue
    eqn := fun z hz hshift => h.eqn z (hbox hz) (hshift.trans hr)
    zero := fun t ht => h.zero t (ht.trans hd)
    sizeA := fun t ht =>
      hrow 2 2 (sectionAt A t) (h.sizeA t (ht.trans hd))
    sizeR := fun t ht =>
      hrow 1 3 (sectionAt R t) (h.sizeR t (ht.trans hd))
  }

end Joint

end TwistBand
