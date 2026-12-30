-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StageBoth
public import TwistBand.ChargeLocal
public import TwistBand.ChargeTail
public import TwistBand.CashH
public import TwistBand.CashCompare
public import TwistBand.CashDefects
public import TwistBand.CashPos
public import TwistBand.CashFin
public import TwistBand.CashPhase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Charges Projected Testing Division

variable {α d d' D β r M η τ s e : ℝ} {A R c J v : Trial} {K Q : ℕ}

def adequate (A R c : Trial) (α d r τ M η s e : ℝ) (K Q : ℕ) :=
  let k := localK M η⁻¹ K
  let C := phaseCost M η⁻¹ k
  Samples A R c α d r τ (square C*s^2*e^2) (cubic C*s^3*e^2) (flux M k*s^2*e) K Q

def corrected (A R c : Trial) (α r d s e k : ℝ) :=
  ∃ J v, Divided A R c J v α r d (k*s*e) (k*s^3*e^2) (k*s^2*e^2) (k*s^2*e)

theorem global_one (hM : 1 ≤ M) {l : ℝ} (hl : 1 ≤ l) (K : ℕ) :
    1 ≤ globalCost M l K := by
  have hk := (local_facts hM hl K).2.1
  obtain ⟨_,_,_,hh,hB,hi,_,hj⟩ := charges_nonneg (K:=K) hM hl hk rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact (global_facts hh hB hi hj rfl).1

set_option maxHeartbeats 800000 in
/-- Restoring the factors s² and s³ shows which norms gain a factor
of Q in each division and where that factor is absorbed. -/
theorem scaled_divisions (hs : Disk.Scale α Q) (hk : K ≤ Q) (hK : 1 ≤ K)
    (hd : d ≤ Disk.width Q) (hη : 0 < η) (he : η ≤ 1)
    (hr : 0 < r) (hsQ : s = 1/(Q:ℝ)) (hD : d+η*s^2 < D)
    (hβ : β < d-η*s^2) (hsmall : β ≤ η*s)
    (hd' : d'+η*s^2 < β) (ht : η*s^2 < τ)
    (he0 : 0 < e) (he1 : e ≤ 1) (htail : Real.exp (-η*(K:ℝ)) ≤ e)
    (hA : Field α (r+η*s+η*s) D A) (hR : Field α (r+η*s+η*s) D R)
    (hzero : vanishes R α D)
    (hc : Field α (r+η*s+η*s) D c) (hh : Normalize.good α (r+η*s+η*s) D M c)
    (hM : 1 ≤ M)
    (h1 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 1 (sectionAt R t) (r+η*s+η*s) (s^3*e))
    (h2 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 2 (sectionAt A t) (r+η*s+η*s) (s^2*e))
    (samples : adequate A R c α d (r+η*s+η*s) τ M η s e K Q) :
    corrected A R c α r (d'-η*s^2) s e (globalCost M η⁻¹ K) := by
  have hQ := hs.pos
  have hs0 : 0 < s := by rw [hsQ]; positivity
  have hl : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr he
  have hlk := (local_facts hM hl K).2.1
  obtain ⟨hx,hb,hg,hh0,hB,hi,hz,hj⟩ :=
    charges_nonneg (K:=K) hM hl hlk rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hout,hfirst,hsecond,htot⟩ := global_bound hh0 hB hi hj rfl hs0 he0 he1
  obtain ⟨hcut,hδ⟩ := tail_translate hQ hsQ htail
  let B := normalized M (output η⁻¹ K)
  have houtB : M * (2*(outputCost K Q η*(s^3*e)+s^2*e)) = B*s^2*e := by
    rw [(Charges.scale_output hQ hsQ η e B K).1]
    unfold B normalized
    ring
  have hsup := (Charges.scale_output hQ hsQ η e B K).2.le.trans hout
  let k := localK M η⁻¹ K
  let C := phaseCost M η⁻¹ k
  let z := compared M η⁻¹ K (square C) (cubic C) (flux M k)
  obtain ⟨hF,hG⟩ := scale_defects (b:=cubic C) (z:=z) hs0 he0 hB hcut
  have hcomp := scale_comparison (x:=square C) (b:=cubic C) hQ hsQ he0 hg hM hcut
  unfold corrected
  rw [← hδ]
  exact both_stages hs hk hK hd hη he hr (by positivity) (by rwa [hδ]) (by rwa [hδ])
    hsmall (by rwa [hδ]) (by rwa [hδ]) hA hR hzero hc hh hM
    (by positivity) (by positivity)
    (by exact mul_nonneg (mul_nonneg hb (by positivity)) (by positivity))
    (by exact mul_nonneg (mul_nonneg hx (by positivity)) (by positivity))
    (by exact mul_nonneg (mul_nonneg hg (by positivity)) he0.le)
    h1 h2 samples houtB hsup (hF.trans hfirst) hcomp hG hsecond htot

end Joint

end TwistBand
