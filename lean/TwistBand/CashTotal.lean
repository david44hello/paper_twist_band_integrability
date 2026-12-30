-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges
public import TwistBand.DyadicAdd
public import TwistBand.DyadicMul
public import TwistBand.DyadicPow
public import TwistBand.DyadicScalar
public import TwistBand.DyadicParams

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}

private theorem cash_multiplier_nonneg (hM : 1 ≤ M) :
    0 ≤ Chain.multiplier M := by
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hn : 1 ≤ Node.node_constant M 1 1 :=
    (Node.choose_nodes hM (N := 1) (S := 1) le_rfl le_rfl).1
  unfold Node.node_constant at hn
  by_contra! hneg
  have ht : 2 * Chain.multiplier M < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hneg
  apply not_lt_of_ge hn
  apply add_lt_of_neg_left
  exact mul_neg_of_neg_of_pos ht (by positivity)

private theorem cash_node_growth {L : ℕ → ℝ} (hM : 1 ≤ M)
    (hl : Dyadic.controlled L) :
    Dyadic.controlled (fun n => node M (L n)) := by
  have hm : 0 ≤ M := le_trans zero_le_one hM
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h16 := Dyadic.scalar (c := 16) (by norm_num)
  have h10000 := Dyadic.scalar (c := 10000) (by norm_num)
  have ha := Dyadic.scalar (c := 2 * Chain.multiplier M)
    (mul_nonneg (by norm_num) (cash_multiplier_nonneg hM))
  have hb := Dyadic.scalar (c := 16 * M * 2) (by positivity)
  have hc := Dyadic.scalar (c := 32 * (M + M ^ 3)) (by positivity)
  have hS := h10000.mul (hl.pow 3)
  have hinner := (hS.add (h16.mul hS)).add hc
  have hsum := (hS.add hb).add (h2.mul hinner)
  unfold node Node.node_constant
  exact (ha.mul hsum).add h1

private theorem cash_local_growth {L N : ℕ → ℝ}
    (hM : 1 ≤ M) (hl : Dyadic.controlled L)
    (hK : Dyadic.controlled N) :
    Dyadic.controlled (fun n => localK M (L n) (N n)) := by
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h100 := Dyadic.scalar (c := 100) (by norm_num)
  have hP := cash_node_growth hM hl
  unfold localK
  exact ((h100.mul (hK.add h1)).mul hP).mul (hl.pow 3)

private theorem cash_phase_growth (M : ℝ) {L T : ℕ → ℝ}
    (hl : Dyadic.controlled L) (ht : Dyadic.controlled T) :
    Dyadic.controlled (fun n => phaseCost M (L n) (T n)) := by
  have ha := Dyadic.scalar (c := 100 * M ^ 4) (by positivity)
  unfold phaseCost
  exact (ha.mul (ht.pow 2)).mul hl

private theorem cash_cubic_growth {T : ℕ → ℝ}
    (ht : Dyadic.controlled T) :
    Dyadic.controlled (fun n => cubic (T n)) := by
  have h3 := Dyadic.scalar (c := 3) (by norm_num)
  unfold cubic
  exact ((h3.mul (ht.pow 4)).add (ht.pow 3)).add (h3.mul (ht.pow 2))

private theorem cash_loss_growth {T : ℕ → ℝ}
    (ht : Dyadic.controlled T) :
    Dyadic.controlled (fun n => Phase.Step.loss (T n)) := by
  unfold Phase.Step.loss
  exact (cash_cubic_growth ht).add ht

private theorem cash_output_growth {L N : ℕ → ℝ}
    (hl : Dyadic.controlled L) (hK : Dyadic.controlled N) :
    Dyadic.controlled (fun n => output (L n) (N n)) := by
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h16 := Dyadic.scalar (c := 16) (by norm_num)
  have h64 := Dyadic.scalar (c := 64) (by norm_num)
  have ha := (h16.mul hK).add h1
  have hb := (h2.mul hK).add h2
  unfold output
  exact (ha.mul hb).mul (h64.mul hl)

private theorem cash_poles_growth {N : ℕ → ℝ}
    (hK : Dyadic.controlled N) :
    Dyadic.controlled (fun n => poles (N n)) := by
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h16 := Dyadic.scalar (c := 16) (by norm_num)
  unfold poles
  exact ((h16.mul hK).add h1).mul ((h2.mul hK).add h1)

private theorem cash_compared_growth {L N X Y G : ℕ → ℝ}
    (hM : 0 ≤ M) (hl : Dyadic.controlled L)
    (hK : Dyadic.controlled N) (hx : Dyadic.controlled X)
    (hb : Dyadic.controlled Y) (hg : Dyadic.controlled G) :
    Dyadic.controlled (fun n =>
      compared M (L n) (N n) (X n) (Y n) (G n)) := by
  have hm := Dyadic.scalar hM
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h3 := Dyadic.scalar (c := 3) (by norm_num)
  have h1000 := Dyadic.scalar (c := 1000) (by norm_num)
  have hd : Dyadic.controlled (fun n => divisor (L n) (N n)) :=
    (h1000.mul ((hK.add h1).pow 2)).mul hl
  have ha := h2.mul (hx.add (hd.mul hb))
  have hc := h3.mul (h2.mul hg)
  unfold compared
  exact hm.mul (h2.mul (ha.add hc))

private theorem cash_global_growth {L N : ℕ → ℝ}
    (hM : 1 ≤ M) (hl : Dyadic.controlled L)
    (hK : Dyadic.controlled N) :
    Dyadic.controlled (fun n => globalCost M (L n) (N n)) := by
  have hm0 : 0 ≤ M := le_trans zero_le_one hM
  have hm := Dyadic.scalar hm0
  have h1 := Dyadic.scalar (c := 1) zero_le_one
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h3 := Dyadic.scalar (c := 3) (by norm_num)
  have hk := cash_local_growth hM hl hK
  have hC := cash_phase_growth M hl hk
  have hh := cash_output_growth hl hK
  have hp := cash_poles_growth hK
  have hB := hm.mul (h2.mul (hh.add h1))
  have hx := (h2.mul (hC.pow 2)).add hC
  have hb := cash_cubic_growth hC
  have hg := h2.mul (h1.add (hm.mul hk))
  have hz := cash_compared_growth hm0 hl hK hx hb hg
  have hi := h3.add (hp.mul hb)
  have hj := h2.mul ((h3.mul hB).add (hp.mul hz))
  have ha := ((h1.add (hh.mul hB)).add hi).add hj
  have hc := h2.mul (hB.add hj)
  unfold globalCost
  exact ha.add hc

theorem total_growth (hM : 1 ≤ M) :
    Dyadic.controlled (fun n => total M (Dyadic.mesh n)⁻¹ (Dyadic.count n)) := by
  have hK := Dyadic.parameters.1
  have hl := Dyadic.parameters.2
  have hm := Dyadic.scalar (le_trans zero_le_one hM)
  have h2 := Dyadic.scalar (c := 2) (by norm_num)
  have h16 := Dyadic.scalar (c := 16) (by norm_num)
  have h32 := Dyadic.scalar (c := 32) (by norm_num)
  have h100 := Dyadic.scalar (c := 100) (by norm_num)
  have hP := cash_node_growth hM hl
  have hk := cash_local_growth hM hl hK
  have hj := cash_global_growth hM hl hK
  have hC := cash_phase_growth M hl hj
  have hloss := cash_loss_growth hC
  have ha := (h100.mul (hl.pow 3)).add hK
  have hb := ((hP.pow 2).add (h32.mul hP)).mul (hl.pow 9)
  have hc := (h16.mul hl).mul (hk.add hj)
  have hd := hm.mul hj
  have he := ((h2.mul hm).mul hj).mul hl
  have htotal := ((((ha.add hb).add hc).add hd).add he).add hloss
  unfold total
  exact htotal

end Joint.Charges

end TwistBand
