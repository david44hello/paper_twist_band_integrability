-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.Extension
public import TwistBand.EulerMean
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
theorem pass_stationary {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {α r M : ℝ} {V : ℕ → Fn} {W : Fn}
    (h : Generating F U Ω L) (hr : 0 < r) (hM : 1 ≤ M)
    (hb : Bounds L Ω α r M W)
    (hc : ∀ z ∈ strip r, Tendsto (fun j => V j z) atTop (𝓝 (W z)) ∧
      Tendsto (fun j => deriv (V j) z) atTop (𝓝 (deriv W z)))
    (he : ∀ x : ℝ, Tendsto (fun j => euler L (V j) α x) atTop (𝓝 0)) :
    ∀ x : ℝ, euler L W α x = 0 := by
  intro x
  have hx : (x : ℂ) ∈ strip r := by
    simpa [strip] using hr.le
  have hp : (x : ℂ) + (α : ℂ) ∈ strip r := by
    simpa [strip] using hr.le
  have hm : (x : ℂ) - (α : ℂ) ∈ strip r := by
    simpa [strip] using hr.le
  have hMi : 0 ≤ M⁻¹ := inv_nonneg.mpr (zero_le_one.trans hM)
  have hforward : (W x, W ((x : ℂ) + α)) ∈ Ω :=
    (hb.neighbor (x : ℂ) hx ((x : ℂ) + α) hp
      (by simpa only [sub_self, norm_zero] using hMi)).1
  have hbackward : (W ((x : ℂ) - α), W x) ∈ Ω :=
    (hb.neighbor ((x : ℂ) - α) hm (x : ℂ) hx
      (by simpa only [sub_add_cancel, sub_self, norm_zero] using hMi)).1
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hmem => (h.periodic p hmem).2.2⟩
  have h₁ := ((edge_reg_first h hL).1 _ hforward).continuousAt
  have h₂ := ((edge_reg_second h hL).1 _ hbackward).continuousAt
  obtain ⟨hv, hd⟩ := hc (x : ℂ) hx
  have hvp := (hc ((x : ℂ) + α) hp).1
  have hvm := (hc ((x : ℂ) - α) hm).1
  have ht₁ := h₁.tendsto.comp (hv.prodMk_nhds hvp)
  have ht₂ := h₂.tendsto.comp (hvm.prodMk_nhds hv)
  have hlim : Tendsto (fun j => euler L (V j) α x) atTop
      (𝓝 (euler L W α x)) := by
    exact hd.mul (ht₁.add ht₂)
  exact tendsto_nhds_unique hlim (he x)

end TwistBand
