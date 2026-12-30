-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem factors (hM : 1 ≤ M) (hk : 1 ≤ k) (ha : 0 < a) (hs : a ≤ s) :
    let C := cost M k s a
    32 ≤ C ∧ 4*k*s/a ≤ C ∧ 4*M*k*(s/a) ≤ C ∧
    1+M*k ≤ C ∧ M^3/a ≤ C/s ∧ 4/a ≤ C/s ∧ 4*k ≤ C := by
  dsimp only [cost]
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hs0 : 0 < s := lt_of_lt_of_le ha hs
  have ht : 1 ≤ s/a := (le_div_iff₀ ha).2 (by simpa using hs)
  have ht0 : 0 ≤ s/a := zero_le_one.trans ht
  have hM14 : M ≤ M^4 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hM (show (1 : ℕ) ≤ 4 by decide))
  have hM34 : M^3 ≤ M^4 :=
    pow_le_pow_right₀ hM (show (3 : ℕ) ≤ 4 by decide)
  have hk2 : k ≤ k^2 := by
    simpa only [pow_two, mul_one] using
      (mul_le_mul_of_nonneg_left hk hk0)
  have hkM : k ≤ M*k := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hM hk0)
  have hmk : M*k ≤ M^4*k^2 :=
    mul_le_mul hM14 hk2 hk0 (by positivity)
  have h3 : M^3 ≤ M^4*k^2 := by
    simpa only [mul_one] using
      (mul_le_mul hM34 (hk.trans hk2) zero_le_one (by positivity))
  have hbase : 1 ≤ M^4*k^2 := hk.trans (hkM.trans hmk)
  have hratio : s/a ≤ M^4*k^2*(s/a) := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hbase ht0)
  have h1 : 1 ≤ M^4*k^2*(s/a) := ht.trans hratio
  have hkt : k*(s/a) ≤ M^4*k^2*(s/a) :=
    mul_le_mul_of_nonneg_right (hkM.trans hmk) ht0
  have hmkt : M*k*(s/a) ≤ M^4*k^2*(s/a) :=
    mul_le_mul_of_nonneg_right hmk ht0
  have h3t : M^3*(s/a) ≤ M^4*k^2*(s/a) :=
    mul_le_mul_of_nonneg_right h3 ht0
  have hmk' : M*k ≤ M^4*k^2*(s/a) := by
    simpa only [mul_one] using
      (mul_le_mul hmk ht zero_le_one (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h1]
  · rw [show 4*k*s/a = 4*(k*(s/a)) by ring]
    linarith only [h1, hkt]
  · linarith only [h1, hmkt]
  · linarith only [h1, hmk']
  · apply (le_div_iff₀ hs0).2
    rw [show M^3/a*s = M^3*(s/a) by ring]
    linarith only [h1, h3t]
  · apply (le_div_iff₀ hs0).2
    rw [show 4/a*s = 4*(s/a) by ring]
    linarith only [h1, hratio]
  · linarith only [h1, hkM, hmk']

end Slab

end TwistBand
