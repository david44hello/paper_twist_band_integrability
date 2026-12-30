-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Regularity
public import TwistBand.RotationSums
public import TwistBand.UniformTaylor

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Lemma 2.1. The graph and its base successor have square-integrable
second derivatives. The given conjugacy has continuous strictly positive speed. -/
theorem lemma_2_1 : Lemma21 :=
  graph_regularity_of_calculus periodic_transfer compact_taylor

end TwistBand
