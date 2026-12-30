-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PricePoly
public import TwistBand.CashTotal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}

private theorem controlled.add (hf : controlled f) (hg : controlled g) :
    controlled (fun P => f P + g P) :=
  algebra.2.2.1 f g hf hg

private theorem controlled.mul (hf : controlled f) (hg : controlled g) :
    controlled (fun P => f P * g P) :=
  algebra.2.2.2.1 f g hf hg

private theorem controlled.pow (hf : controlled f) (n : ℕ) :
    controlled (fun P => f P ^ n) :=
  algebra.2.2.2.2 f hf n

private theorem price_multiplier_nonneg (hM : 1 ≤ M) :
    0 ≤ Chain.multiplier M := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hnode : 1 ≤ Node.node_constant M 2 1 :=
    (Node.choose_nodes hM (N := 2) (S := 1) (by norm_num) (by norm_num)).1
  by_contra! hn
  have hlt : Node.node_constant M 2 1 < (0 : ℝ) + 1 := by
    unfold Node.node_constant
    refine add_lt_add_of_lt_of_le ?_ le_rfl
    refine mul_neg_of_neg_of_pos ?_ (by positivity)
    exact mul_neg_of_pos_of_neg (by norm_num) hn
  rw [zero_add] at hlt
  exact (not_lt_of_ge hnode) hlt

private theorem price_point_growth (hM : 1 ≤ M) :
    controlled (fun P => point M P) := by
  have c := algebra.2.1
  have cP := algebra.1
  have cM := c M (zero_le_one.trans hM)
  have c1 := c 1 zero_le_one
  have c2 := c 2 (by norm_num)
  have c16 := c 16 (by norm_num)
  have c32 := c 32 (by norm_num)
  have cS := (c 10000 (by norm_num)).mul (cP.pow 2)
  have cK := c (Chain.multiplier M) (price_multiplier_nonneg hM)
  have cA := (c16.mul cM).mul c2
  have cB := (cS.add (c16.mul cS)).add (c32.mul (cM.add (cM.pow 3)))
  exact ((c2.mul cK).mul ((cS.add cA).add (c2.mul cB))).add c1

private theorem price_corrections (hM : 0 ≤ M) (p : ℕ)
    (ck : controlled (fun P => step M P)) :
    controlled (fun P => one p M P) ∧
    controlled (fun P => two p M P) := by
  have c := algebra.2.1
  have cP := algebra.1
  have cM := c M hM
  have c1 := c 1 zero_le_one
  have c2 := c 2 (by norm_num)
  have c3 := c 3 (by norm_num)
  have c8 := c 8 (by norm_num)
  have c100 := c 100 (by norm_num)
  have c128 := c 128 (by norm_num)
  have cC : controlled (fun P => phase M P) :=
    (c100.mul (cM.pow 4)).mul (ck.pow 2)
  have cs : controlled (fun P => second M P) :=
    ((c2.mul (cC.pow 2)).add cC).mul (cP.pow 8)
  have ct : controlled (fun P => third M P) :=
    (((c3.mul (cC.pow 4)).add (cC.pow 3)).add
      (c3.mul (cC.pow 2))).mul (cP.pow 6)
  have cf : controlled (fun P => flux M P) :=
    (c2.mul (c1.add (cM.mul ck))).mul (cP.pow 2)
  have ch : controlled (fun P => one p M P) :=
    (cP.pow p).mul (c1.add ct)
  have cmid : controlled (fun P => mid M (one p M P)) :=
    (ch.add ((cM.pow 2).mul ch)).mul cM
  have cy := ct.add ch
  have cgrid : controlled (fun P => grid P (third M P + one p M P)) :=
    ((c2.mul cP).add c1).mul
      (((c8.mul cP).mul cy).add ((c128.mul (cP.pow 4)).mul cy))
  have ca := c2.mul (cs.add cgrid)
  have cb := c3.mul (c2.mul (c2.mul (ch.add cf)))
  have ccomp : controlled (fun P => compare M P (one p M P)) :=
    cM.mul (c2.mul (ca.add cb))
  exact ⟨ch, (cP.pow p).mul (cmid.add ccomp)⟩

private theorem price_error_growth (hM : 0 ≤ M)
    (hf : controlled f) (hg : controlled g) :
    controlled (fun P => error M P (f P) (g P)) := by
  have c := algebra.2.1
  have cP := algebra.1
  have cM := c M hM
  have c2 := c 2 (by norm_num)
  have c4 := c 4 (by norm_num)
  have c8 := c 8 (by norm_num)
  have ca := (hf.add ((c2.mul cM).mul hg)).add (cP.mul hg)
  have cb := (c4.mul (cM.mul cP)).mul (hg.pow 2)
  have cc := (c8.mul ((cM.pow 3).mul cP)).mul (hg.pow 2)
  exact c2.mul ((ca.add cb).add cc)

theorem total_polynomial (hM : 1 ≤ M) (p : ℕ) :
    controlled (fun P => total p M P) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have c := algebra.2.1
  have cP := algebra.1
  have cM := c M hM0
  have c1 := c 1 zero_le_one
  have c2 := c 2 (by norm_num)
  have c8 := c 8 (by norm_num)
  have c16 := c 16 (by norm_num)
  have c32 := c 32 (by norm_num)
  have cJ := price_point_growth hM
  have ck : controlled (fun P => step M P) := c8.mul cJ
  obtain ⟨ch, cu⟩ := price_corrections hM0 p ck
  have ce := price_error_growth hM0 ch cu
  have ca := ((cJ.pow 2).add (c32.mul cJ)).add (c16.mul ck)
  have cb := (c1.add (ca.mul (cP.pow 6))).add ((c2.mul cP).mul cu)
  have cc := ((c2.mul cM).mul cP).mul cu
  exact (cb.add cc).add ce

end Tilt.Price

end TwistBand
