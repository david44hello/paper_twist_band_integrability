-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GridModes
public import TwistBand.GridL1
public import TwistBand.GridL2
public import TwistBand.GridSubtraction
public import TwistBand.RowParseval
public import TwistBand.PoissonModuli
public import TwistBand.JetCoeff

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Spectral Disk Joint

def factor (w : ℝ) (N : ℕ) (n : ℤ) : ℂ := Poisson.low w N n

def polynomial (N : ℕ) (a : ℤ → ℂ) (z : ℂ) :=
  ∑ n ∈ support N, a n * wave n z

def out (w : ℝ) (N : ℕ) (H : Modes) : Trial :=
  fun z t => polynomial N (fun n => factor w N n * H n t) z

def values (w : ℝ) (N : ℕ) (I : ℤ → ℂ) : Fn :=
  polynomial N (fun n => factor w N n * I n)

def outputCost (K Q : ℕ) (η : ℝ) : ℝ :=
  (16*(K:ℝ)+1)*(2*K+2)*(64*Q/η)

def reflection (A : Trial) : Trial := fun z t => A (-z) t

structure DivisionData (A : Trial) (H : Modes) (I : ℤ → ℂ)
    (α d η : ℝ) (K Q : ℕ) : Prop where
  scale : Scale α Q
  cutoff : K ≤ Q
  top : d ≤ Disk.width Q
  margin : 0 < η
  small : η ≤ 1
  modes : ∀ n ∈ support (K*Q), Mode α d η Q n (coeffs A n) (H n) (I n)

end Projected

end TwistBand
