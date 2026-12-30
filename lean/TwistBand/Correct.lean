-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.ExactDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Division
namespace Fixed

def factor (M : ℝ) := 10*(M+1)^2*(1+M)

def adjust : Prop :=
  ∀ {r b M : ℝ}, 0 < r → 0 < b → ∀ a A H : Fn,
    StripFunction r a → StripFunction r H → StripFunction r A →
    (∀ z ∈ strip r, GoodValue b M (a z)) → ∀ {R : ℝ}, 0 < R →
    rowBound 2 A r R → rowBound 2 H r R →
    ∃ (D : Fn) (C : ℂ), StripFunction r D ∧ MeanZero D ∧
      (∀ z ∈ strip r, A z + a z * D z = H z + C) ∧
      rowBound 2 D r ((10 * (M+1)^2 * (1+b⁻¹)) * R)

theorem make_correction (hadj : adjust) {V A R : Fn} {L : ComplexPlane → ℂ}
    {α r d s e M k : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hs : 0 < s) (he : 0 < e) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (h1 : rightInverse α (r+4*d) d (k/s))
    (h2 : rightInverse α (r+3*d) d (k/s))
    (hp : Pair L α (r+4*d) s e V A R)
    (a : Fn) (ha : StripFunction (r+3*d) a)
    (hgood : ∀ z ∈ strip (r+3*d), GoodValue M⁻¹ M (a z))
    (haeq : EqOn a (coeff L V α) (strip (r+3*d))) :
    ∃ w, Correction L α (r+2*d) s e (factor M * k^2) V A R w := by
  have hk0 := zero_lt_one.trans_le hk
  have hM0 := zero_lt_one.trans_le hM
  have hf : 0 < factor M := by unfold factor; positivity
  have hr1 : r+3*d ≤ r+4*d := by linarith
  have hr2 : r+2*d ≤ r+3*d := by linarith
  obtain ⟨H,hH,hzero,hdelta,hbound⟩ :=
    backward_inverse (by linarith) hd h1 R hp.residue hp.zero
  rw [show r+4*d-d = r+3*d by ring] at hH hdelta hbound
  have hHbound := hbound _ (show 0 ≤ s^3*e by positivity) hp.boundR
  rw [show k/s * (s^3*e) = k*s^2*e by field_simp] at hHbound
  have hA : rowBound 2 A (r+3*d) (k*s^2*e) := by
    intro v hv
    refine (hp.boundA v (hv.trans hr1)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hk (show 0 ≤ s^2*e by positivity)
  obtain ⟨D,C,hD,hm,hbal,hDb⟩ := hadj (by positivity) (by positivity) a A H ha hH
    (strip_restrict hr1 hp.flux) hgood (by positivity) hA hHbound
  rw [inv_inv] at hDb
  change rowBound 2 D (r+3*d) (factor M * (k*s^2*e)) at hDb
  obtain ⟨w,hw,_,hdw,_,hsup⟩ := h2 D hD hm
  rw [show r+3*d-d = r+2*d by ring] at hw hdw hsup
  have hsize := hsup _ (by positivity) hDb
  rw [show k/s * (factor M * (k*s^2*e)) = factor M * k^2 * s * e by field_simp] at hsize
  refine ⟨w,hw,hsize,?_,?_⟩
  · intro v hv
    have heq : rowPower 2 (Phase.delta α w) v = rowPower 2 D v := by
      unfold rowPower
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      have hx : (x + (v:ℂ)*Complex.I : ℂ) ∈ strip (r+2*d) := by simpa [strip] using hv
      dsimp only
      rw [show Phase.delta α w (x + (v:ℂ)*Complex.I) = _ from hdw _ hx]
    rw [heq]
    refine (hDb v (hv.trans hr2)).trans ?_
    have hle : factor M * (k*s^2*e) ≤ factor M * k^2*s^2*e := by
      calc
        _ = factor M * k * s^2 * e := by ring
        _ ≤ _ := by gcongr; nlinarith
    exact pow_le_pow_left₀ (by positivity) hle _
  · have heq (z : ℂ) (hz : z ∈ strip (r+2*d)) :
        A z + coeff L V α z * Phase.delta α w z = H z + C := by
      have hz' : z ∈ strip (r+3*d) := le_trans hz hr2
      rw [show Phase.delta α w z = D z from hdw z hz, ← haeq hz']
      exact hbal z hz'
    intro y hy
    have hy' : y - α ∈ strip (r+2*d) := by simpa [strip] using hy
    have hx := hdelta y (le_trans hy hr2)
    unfold backward at hx ⊢
    dsimp only
    rw [heq y hy, heq _ hy']
    linear_combination hx

end Fixed

end TwistBand
