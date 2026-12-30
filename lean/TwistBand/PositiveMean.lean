-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem invariant_jacobian_constant {T : Set ℝ} (ho : IsOpen T) (J : Plane → ℝ)
    (hc : ContinuousOn J (cylinder T)) (hp : ∀ t ∈ T, Function.Periodic (fun y => J (y,t)) period)
    (hi : ∀ t ∈ T, ∀ y : ℝ, J (y+t,t) = J (y,t)) :
    ∀ t ∈ T, ∀ y : ℝ, J (y,t) = J (0,t) := by
  have hopen : IsOpen (cylinder T) :=
    ho.preimage (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
  have hJ (x s : ℝ) (hs : s ∈ T) : ContinuousAt J (x,s) :=
    (hc (x,s) hs).continuousAt (hopen.mem_nhds hs)
  intro t ht y
  have hslice (x : ℝ) : ContinuousAt (fun s : ℝ => J (x,s)) t := by
    have h : Continuous (fun s : ℝ => (x,s)) :=
      continuous_const.prodMk continuous_id
    exact (hJ x t ht).tendsto.comp (h.tendsto t)
  by_contra hne
  have hd : ContinuousAt (fun s : ℝ => J (y,s) - J (0,s)) t :=
    (hslice y).sub (hslice 0)
  have hn : ∀ᶠ r in 𝓝 (J (y,t) - J (0,t)), r ≠ 0 := by
    exact isOpen_compl_singleton.mem_nhds
      (show J (y,t) - J (0,t) ∈ ({0} : Set ℝ)ᶜ from sub_ne_zero.mpr hne)
  have hmem : {s : ℝ | J (y,s) - J (0,s) ≠ 0} ∈ 𝓝 t :=
    hd.tendsto.eventually hn
  obtain ⟨U, hU, hUo, htU⟩ :=
    mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht) hmem)
  obtain ⟨s, hsU, hsirr⟩ :=
    mem_closure_iff.mp (BandGlue.dense_irrational_steps t) U hUo htU
  obtain ⟨hsT, hsne⟩ := hU hsU
  have hcs : Continuous (fun x : ℝ => J (x,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : Continuous (fun u : ℝ => (u,s)) :=
      continuous_id.prodMk continuous_const
    exact (hJ x s hsT).tendsto.comp (h.tendsto x)
  have heq : J (y,s) = J (0,s) :=
    constant_displacement (fun x => J (x,s)) s hcs
      (hp s hsT) (hi s hsT) hsirr y
  change J (y,s) - J (0,s) ≠ 0 at hsne
  exact hsne (sub_eq_zero.mpr heq)

theorem positive_constant_jacobian (a z : ℝ → ℝ) (t J : ℝ) (ha : ∀ y, 0 < a y)
    (hz : Continuous z) (hp : Function.Periodic z period)
    (he : ∀ y, J = a y * (1 + z (y+t) - z y)) : 0 < J := by
  have hperiod : 0 < period := by
    unfold period
    positivity
  obtain ⟨x, hx, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hperiod.le) hz.continuousOn
  let n : ℤ := ⌊(x + t) / period⌋
  have hn₁ : (n : ℝ) * period ≤ x + t :=
    (le_div_iff₀ hperiod).mp (Int.floor_le _)
  have hn₂ : x + t < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hperiod).mp (Int.lt_floor_add_one _)
  have hmem : x + t - (n : ℝ) * period ∈ Icc 0 period := by
    constructor <;> linarith
  have hper : z (x + t - (n : ℝ) * period) = z (x + t) := by
    have h := (hp.zsmul n) (x + t - (n : ℝ) * period)
    rw [zsmul_eq_mul, sub_add_cancel] at h
    exact h.symm
  have hm : z x ≤ z (x + t - (n : ℝ) * period) := hmin hmem
  rw [hper] at hm
  rw [he x]
  exact mul_pos (ha x) (by linarith)

end TwistBand
