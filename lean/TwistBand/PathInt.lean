-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma simultaneous_period_sub (gen : Generating F U Ω p.L)
    {a b : ℂ} (h : (a,b) ∈ Ω) :
    (a-period,b-period) ∈ Ω ∧
      L₁ p.L (a-period) (b-period) = L₁ p.L a b := by
  have hneg : (a-period,b-period) ∈ Ω := (gen.periodic (a,b) h).2.1
  refine ⟨hneg, ?_⟩
  simpa only [sub_add_cancel] using (euler_partial_laws gen hneg).1.1.symm

theorem simultaneous_period (gen : Generating F U Ω p.L)
    {x X : ℂ} (hm : (x,X) ∈ Ω) (i : ℤ) :
    (x+i*(period:ℂ),X+i*(period:ℂ)) ∈ Ω ∧
      L₁ p.L (x+i*(period:ℂ)) (X+i*(period:ℂ)) = L₁ p.L x X := by
  induction i using Int.induction_on
  · simpa using hm
  · rename_i n ih
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
    exact ⟨(gen.periodic _ ih.1).1,
      (euler_partial_laws gen ih.1).1.1.trans ih.2⟩
  · rename_i n ih
    simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
    have hneg := simultaneous_period_sub gen ih.1
    exact ⟨hneg.1, hneg.2.trans ih.2⟩

end Node

end TwistBand
