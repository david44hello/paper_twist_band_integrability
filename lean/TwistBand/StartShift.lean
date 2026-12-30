-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartMoves
public import TwistBand.StartChanges
public import TwistBand.StageInitial

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma shift_strip_convex : Convex ℝ (strip 1) := by
  intro x hx y hy a b ha hb hab
  change |x.im| ≤ 1 at hx
  change |y.im| ≤ 1 at hy
  change |Complex.imCLM (a • x + b • y)| ≤ 1
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change |a * x.im + b * y.im| ≤ 1
  calc
    _ ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa only [mul_one] using hab

private lemma shift_variation (h : Prepared L Ω V A R Z α M B S e)
    {x z : ℂ} (hx : x ∈ strip 1) (hz : z ∈ strip 1) :
    ‖Z z - Z x‖ ≤ B * ‖z - x‖ := by
  have hd : ∀ w ∈ strip 1, DifferentiableAt ℂ Z w :=
    fun w _ => (h.an w (mem_univ w)).differentiableAt
  have hb : ∀ w ∈ strip 1, ‖deriv Z w‖ ≤ B :=
    fun w hw => (h.bounded w hw).2
  apply shift_strip_convex.norm_image_sub_le_of_norm_deriv_le hd hb <;>
    assumption

private lemma shift_size (h : Prepared L Ω V A R Z α M B S e)
    (ht : ‖t - (α:ℂ)‖ ≤ S^2*e/16) :
    ‖t - (α:ℂ)‖ ≤ S/16 := by
  have he1 : e ≤ 1 := by
    calc
      e ≤ B * e := le_mul_of_one_le_left h.he.le h.hb
      _ ≤ 1/64 := h.fit
      _ ≤ 1 := by norm_num
  have hs2 : S^2 ≤ S := by
    simpa only [pow_two, one_mul] using
      mul_le_mul_of_nonneg_right h.hs1 h.hs.le
  have hse : S^2 * e ≤ S :=
    (mul_le_of_le_one_right (sq_nonneg S) he1).trans hs2
  linarith only [ht, hse]

private lemma shift_three_terms {u u₀ x x₀ w c : ℂ} {ε : ℝ}
    (h₁ : ‖u * (x - x₀)‖ ≤ ε/3)
    (h₂ : ‖(u - u₀) * (1 + (x₀ - w))‖ ≤ ε/3)
    (h₃ : ‖u₀ * (1 + (x₀ - w)) - c‖ ≤ ε/3) :
    ‖u * (1 + (x - w)) - c‖ ≤ ε := by
  have hid : u * (1 + (x - w)) - c =
      u * (x - x₀) +
        ((u - u₀) * (1 + (x₀ - w)) +
          (u₀ * (1 + (x₀ - w)) - c)) := by
    ring
  rw [hid]
  calc
    _ ≤ ε/3 + (ε/3 + ε/3) :=
      (norm_add_le _ _).trans
        (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃)))
    _ = ε := by ring

set_option maxHeartbeats 600000 in
theorem shifted_coefficient (h : Prepared L Ω V A R Z α M B S e) {a : ℝ → ℝ} {C ε : ℝ} (he : 0 < ε)
    (horig : ∀ y ∈ strip S, ‖(a y.re:ℂ) * (1 + Phase.delta α Z y) - C‖ ≤ ε/3)
    (hnear : ∀ y ∈ strip S, ‖coeff L V α y - Complex.ofReal (a y.re)‖ ≤ ε/(3*(1+2*B)))
    (hsm : M*B*S ≤ ε/3) (ht : ‖t - (α:ℂ)‖ ≤ S^2*e/16) :
    ∀ y ∈ strip (S/4), ‖coeff L V α y * (1 + Phase.delta t Z y) - C‖ ≤ ε := by
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one h.hb
  have hM : 0 ≤ M := zero_le_one.trans h.hm
  have htS := shift_size h ht
  have htim : |t.im| ≤ S/16 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α:ℂ))).trans htS
  intro y hy
  change |y.im| ≤ S/4 at hy
  have hyS : y ∈ strip S := by
    change |y.im| ≤ S
    linarith only [hy, h.hs]
  have hy1 : y ∈ strip 1 := by
    change |y.im| ≤ 1
    linarith only [hy, h.hs1]
  have hya : y + (α:ℂ) ∈ strip 1 := by
    change |(y + (α:ℂ)).im| ≤ 1
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hy1
  have hyt : y + t ∈ strip 1 := by
    change |(y + t).im| ≤ 1
    rw [Complex.add_im]
    calc
      _ ≤ |y.im| + |t.im| := abs_add_le _ _
      _ ≤ 1 := by linarith only [hy, htim, h.hs1]
  have hZ : ‖Z (y+t) - Z (y+(α:ℂ))‖ ≤ B * S := by
    have hv := shift_variation h hya hyt
    rw [show (y+t) - (y+(α:ℂ)) = t - (α:ℂ) by ring] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left
      (by linarith only [htS, h.hs]) hB.le)
  have hδ : ‖1 + Phase.delta α Z y‖ ≤ 1 + 2*B := by
    unfold Phase.delta
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖Z (y+α) - Z y‖ := norm_add_le _ _
      _ ≤ ‖(1:ℂ)‖ + (‖Z (y+α)‖ + ‖Z y‖) :=
        add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ 1 + 2*B := by
        rw [norm_one, two_mul]
        exact add_le_add le_rfl
          (add_le_add (h.bounded _ hya).1 (h.bounded _ hy1).1)
  have h₁ : ‖coeff L V α y * (Z (y+t) - Z (y+(α:ℂ)))‖ ≤ ε/3 := by
    rw [norm_mul]
    calc
      _ ≤ M * (B * S) :=
        mul_le_mul (h.bounds.coef y hyS).2.1 hZ (norm_nonneg _) hM
      _ = M * B * S := (mul_assoc _ _ _).symm
      _ ≤ ε/3 := hsm
  have h₂ : ‖(coeff L V α y - Complex.ofReal (a y.re)) *
      (1 + Phase.delta α Z y)‖ ≤ ε/3 := by
    rw [norm_mul]
    have hd : 0 < 1 + 2*B := by positivity
    calc
      _ ≤ ε/(3*(1+2*B)) * (1+2*B) :=
        mul_le_mul (hnear y hyS) hδ (norm_nonneg _) (by positivity)
      _ = ε/3 := by
        rw [← div_div, div_mul_cancel₀ _ hd.ne']
  exact shift_three_terms
    (u := coeff L V α y) (u₀ := Complex.ofReal (a y.re))
    (x := Z (y+t)) (x₀ := Z (y+(α:ℂ))) (w := Z y)
    (c := (C:ℂ)) (ε := ε) h₁ h₂ (horig y hyS)

end Origin

end TwistBand
