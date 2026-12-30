-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace CF

/-- A finite continued-fraction word acts on the remaining tail by a fractional linear map. -/
structure Columns where
  p : ℕ
  prevP : ℕ
  q : ℕ
  prevQ : ℕ

def start : Columns := ⟨0,1,1,0⟩

def appendDigit (v : Columns) (d : ℕ) : Columns :=
  ⟨(d+1)*v.p+v.prevP, v.p, (d+1)*v.q+v.prevQ, v.q⟩

def prefixCols : (j : ℕ) → (Fin j → ℕ) → Columns
  | 0, _ => start
  | j+1, d => appendDigit (prefixCols j (fun i => d i.castSucc)) (d (Fin.last j))

def cols (a : ℕ → ℕ) (j : ℕ) := prefixCols j (fun i => a i.val)

def eval (v : Columns) (x : ℝ) :=
  ((v.p : ℝ) + x * v.prevP) / (v.q + x * v.prevQ)

def wordDen (j : ℕ) (d : Fin j → ℕ) := (prefixCols j d).q

def cyl (j : ℕ) (d : Fin j → ℕ) : Set ℝ := eval (prefixCols j d) '' Icc 0 1

def unitDet (v : Columns) : Prop :=
  |(v.p : ℤ) * v.prevQ - (v.prevP : ℤ) * v.q| = 1

theorem cols_zero (a : ℕ → ℕ) : cols a 0 = start := rfl

theorem cols_succ (a : ℕ → ℕ) (j : ℕ) :
    cols a (j+1) = appendDigit (cols a j) (a j) := rfl

end CF
end TwistBand
