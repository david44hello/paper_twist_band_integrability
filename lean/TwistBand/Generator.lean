-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchConj
public import TwistBand.BranchExtension
public import TwistBand.RealGenerator
public import TwistBand.Reductions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- The positive twist gives real coordinates (x,X) on a tube about the
chosen graph. Complexify the exact primitive there and glue all real-centered
patches, so simultaneous periods and real symmetry persist. -/
theorem local_generator : LocalGenerator := by
  intro F U γ h hu hg
  obtain ⟨W,hs,tw,hin,hvert⟩ := smaller_twist h hu hg
  obtain ⟨A,f,hf⟩ := real_generator tw hvert
  obtain ⟨L,he⟩ := extend_generator hf patch_conjugate
  exact ⟨W,Branch.extended A f,L,hs,hin,hvert,real_to_generating hf he,real_to_graph hf he hin⟩

theorem integrability_of_iterations (scaled : ScaledIteration)
    (interior : InteriorIteration) : Theorem11 :=
  chart_reduction local_generator (scaled_reduction scaled) interior

theorem band_of_iterations (scaled : ScaledIteration)
    (interior : InteriorIteration) (chen : ChenRational) : Corollary12 :=
  corollary_1_2 (integrability_of_iterations scaled interior) chen

theorem single_of_iteration (step : FixedIteration) : Theorem13 :=
  fixed_reduction local_generator step

end TwistBand
