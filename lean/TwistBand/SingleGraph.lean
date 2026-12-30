-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.OneStep
public import TwistBand.Generator
public import TwistBand.FixedDomain
public import TwistBand.EulerLimit
public import TwistBand.StageInitial
public import TwistBand.StageRun
public import TwistBand.StageConverge
public import TwistBand.LoopRule

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Choose the smallness budget before selecting a denominator.
The geometric estimates are independent of the resulting initial width. -/
theorem fixed_iteration : FixedIteration := by
  intro α had F U γ u Ω L tw hu hg hv gen he smooth
  have hi := admissible_irrational had
  have hR := lemma_2_1 F U γ u α tw hu hg hi hv
  obtain ⟨hc,hl,_⟩ := increasing_successor tw hu hg
  obtain ⟨M,δ,hM,hd,hstable⟩ := stable_domain gen he hc hl hR.2.2 hv
  obtain ⟨C,B,hC,scales⟩ := exact_division_scales had
  obtain ⟨D,A,hD,hA,convert⟩ := convert_step hM hC B
  obtain ⟨eps0,heps,hsmall,ht⟩ :=
    StepSchedule.exists_smallness (A := A) (zero_le_one.trans hD)
      (by linarith only [hA]) zero_lt_one (half_pos hd)
  obtain ⟨s,hs,hsM,hs1,hinv,V₀,X₀,Y₀,hpair,hnear⟩ :=
    choose_initial smooth hd hM heps scales
  have hstep := convert L Ω α s hs hsM (Fixed.fixed_basic_step gen hM hC hs hs1 hinv)
  obtain ⟨V,X,Y,h0,hp,hc'⟩ :=
    fixed_sequence hs hs1 hD hA heps hsmall ht hstable hstep hpair hnear
  have hn : Fixed.near u s (δ/2) (V 0) := h0.symm ▸ hnear
  obtain ⟨W,hw,hb,heuler⟩ :=
    fixed_convergence gen hM hs hs1 hD hA heps hsmall ht hstable hn hp hc'
  exact analytic_real_solution (by positivity) hM hw hb heuler

/-- The single-graph theorem, including the exceptional-set bound. -/
theorem theorem_1_3 : Theorem13 := single_of_iteration fixed_iteration

end TwistBand
