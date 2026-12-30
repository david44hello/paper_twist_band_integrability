-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ScaleIteration
public import TwistBand.JointApprox
public import TwistBand.JointReference
public import TwistBand.JointBand
public import TwistBand.JointUniform

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint

/-- Turn the polynomial residual estimate into the uniform statement
on a compact subband. -/
theorem scale_output {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {γ : ℝ → ℝ → ℝ} {K D : Set ℝ} {u : ℝ → ℝ} {α M ρ δ : ℝ}
    (h : Reference L Ω γ K u α M ρ) (hd0 : 0 < δ) (hd : δ ≤ ρ/2) (hd1 : δ ≤ 1)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (hk : IsCompact K) (ho : OrdConnected K) (hsu : K ⊆ D)
    (seeds : Seeds L u α (δ/2)) : Scaled L Ω γ D α := by
  intro m _
  have hm := zero_lt_one.trans_le h.size
  refine ⟨1/128,M⁻¹,M,K,by norm_num,inv_pos.mpr hm,hm,hk,ho,hsu,?_⟩
  intro N
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨j,hq,V,hv,hn',he⟩ := seeds m (max N n)
  let Q := (Real.convergent (α/period) j).den
  have hN : N < Q := lt_of_le_of_lt (le_max_left _ _) hq
  have hq0 : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hq' : 1/δ < (Q:ℝ) := hn.trans (by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hq))
  have hsmall : 1/(Q:ℝ) < δ := by
    rw [div_lt_iff₀ hq0,mul_comm]
    exact (div_lt_iff₀ hd0).mp hq'
  let s : ℝ := 1/Q
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := hsmall.le.trans hd1
  have hr : 2*(1/128:ℝ)*s ≤ s/64 := by linarith
  have hdd : (1/128:ℝ)*s^2 ≤ s^2/64 := by linarith [sq_nonneg s]
  obtain ⟨hshape,hnear,hsmall'⟩ :=
    shrink hr hdd (half_le_self hd0.le) le_rfl hv hn' he
  refine ⟨j,hN,V,final_approx h hd hd1 hshift hs hs1 (by norm_num) ?_ hshape hnear hsmall'⟩
  exact (mul_le_of_le_one_left hs.le (by norm_num : (1/128:ℝ) ≤ 1)).trans hsmall.le

end Joint

end TwistBand
