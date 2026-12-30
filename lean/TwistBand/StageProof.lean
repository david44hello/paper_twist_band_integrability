-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TakeAll
public import TwistBand.PatchReference
public import TwistBand.StageUpdate
public import TwistBand.TakeControl
public import TwistBand.ChargeSmall
public import TwistBand.CashRoom
public import TwistBand.CashMesh

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Charges
variable {α r d r' d' M ρ δ s e η Y : ℝ} {V A R : Trial} {K Q : ℕ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {u : ℝ → ℝ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}

set_option maxHeartbeats 1500000 in
/-- Single scaled step, with all division, composition, and rational
testing losses included. The two cutoff tests use nested parameter disks. -/
theorem one_scaled (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ S, InvariantGraph F (γ c))
    (ref : Reference L Ω γ S u α M ρ)
    (hδ : 0 < δ) (hdρ : δ ≤ ρ/2)
    (shift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (hs : Disk.Scale α Q) (hsQ : s = 1/(Q:ℝ))
    (hη : 0 < η) (hη' : η ≤ 1/16384) (he : 0 < e)
    (hK : 1 ≤ K) (hm : (K:ℝ)*η^3 ≤ 1)
    (htail : Real.exp (-η*(K:ℝ)) ≤ e)
    (hu : 1/32*s ≤ r') (hu' : 1/32*s^2 ≤ d') (hv : d ≤ 1/16*s^2)
    (hr : r'+256*(η*s) = r) (hd : d'+256*(η*s^2) = d)
    (ht : total M η⁻¹ K ≤ Y) (hy : 2*δ⁻¹ ≤ Y)
    (hsY : s*Y ≤ 1) (heY : Y*e ≤ 1)
    (hc : close u α r d δ V) (h : Errors L α r d s e V A R) :
    ∃ W X Z : Trial, change α r' d' (Y*e) V W ∧ Errors L α r' d' s (Y*e^2) W X Z := by
  let j := globalCost M η⁻¹ K
  have hQ := hs.pos
  have hs0 : 0 < s := by rw [hsQ]; positivity
  have ha : 0 < η*s := by positivity
  have hD : 0 < η*s^2 := by positivity
  have hη1 : η ≤ 1 := by linarith only [hη']
  have hl := (one_le_inv₀ hη).mpr hη1
  have hM := ref.size
  obtain ⟨hp,hk,_,_⟩ := local_facts hM hl K
  have hj : 1 ≤ j := global_one hM hl K
  have h0 : 0 ≤ phaseCost M η⁻¹ j := by unfold phaseCost; positivity
  have req := requirements hl hM hp hk hj (Phase.Step.loss_nonneg h0)
    hs0 he (Nat.cast_nonneg K) ht hsY heY
  rw [inv_inv] at req
  obtain ⟨hw,hcount,h1,h2,htiny,hjtiny,hj1,hj2,hj3,_,he1⟩ := req
  have hδs : (2*δ⁻¹)*s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hy hs0.le).trans (by rwa [mul_comm])
  obtain ⟨hr0,hd0,hfit,hsmall,hdisk,hnode,_,hba,hsd,has⟩ :=
    width_data hη hη' hQ hsQ hw hδ hδs hu hu' hv hr hd
  have hdd : d' ≤ d := by linarith only [hd,hD]
  have hdpos := hd0.trans_le hdd
  have hgeom := patch_of_close ref hdρ shift hfit h.lift hc
  let R₀ := r'+48*(η*s)
  let r₁ := r'+12*(η*s)
  let r₂ := r₁+η*s+η*s
  let d₁ := d-4*(η*s^2)
  let β := d-6*(η*s^2)
  have hrr : r₂ < R₀ := by unfold r₂ r₁ R₀; linarith only [ha]
  have hrmax : R₀ + d < r := by unfold R₀; linarith only [ha,hr,hsmall]
  obtain ⟨hrw,hgw⟩ := analytic_weight gen hgeom ha.le hdpos.le hrmax
  have hr₂ : 0 < r₂ := by unfold r₂ r₁; positivity
  have hD' : 2*η*s^2 ≤ d := by linarith only [hD,hd,hd0]
  have sample : adequate A R (cut R₀ (coeffAt L V)) α d₁ r₂ (2*η*s^2) M η s e K Q :=
    all_samples gen leaves hgeom h hQ hη hη1 hm hsQ he rfl rfl
      (by linarith only [hnode]) hba hr₂
      (by unfold r₂ r₁; linarith only [hr,ha])
      (by unfold d₁; linarith only [hD]) (hD'.trans hsmall) hrr.le h1 h2 htiny
  have hle : r₂ ≤ r := hrr.le.trans ((le_add_of_nonneg_right hdpos.le).trans hrmax.le)
  have hsol := scaled_divisions (r:=r₁) (d:=d₁) (d':=d'+η*s^2) (β:=β)
    hs (scale_natural hQ hsQ hcount) hK (by unfold d₁; linarith only [hdisk,hD])
    hη hη1 (by unfold r₁; positivity) hsQ
    (by unfold d₁; linarith only [hD]) (by unfold d₁ β; linarith only [hD])
    (by unfold β; linarith only [hD,hsmall,ha]) (by unfold β; linarith only [hd,hD])
    (show η*s^2 < 2*η*s^2 by linarith only [hD]) he he1 htail
    (h.flux.shrink hle le_rfl) (h.residue.shrink hle le_rfl) h.zero
    (local_field hrr hrw).1 (cut_good hgw hrr.le) hM
    (fun t ht _ hz => h.sizeR t ht _ (hz.trans hle))
    (fun t ht _ hz => h.sizeA t ht _ (hz.trans hle)) sample
  rw [add_sub_cancel_right] at hsol
  exact update_stage gen (hgeom.shrink le_rfl hdd) (h.shrink le_rfl hdd)
    hr0 ha has he hd0 (hdd.trans hsmall) (by linarith only [hsd,hdpos,hdd])
    (by linarith only [ha,hr]) (by unfold R₀; linarith only [ha]) hj hjtiny hj1 hj2
    (by rw [phase_scale hs0]; exact hj3) hsol

end Joint

end TwistBand
