-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint

/-- The scaled widths decrease from 1/16 to 1/32. -/
def width (n : ℕ) : ℝ := (1 + (1/2:ℝ)^n) / 32

def tol (n : ℕ) : ℝ := (1/2:ℝ)^(n^2)

def cost (B n : ℕ) : ℝ := (2:ℝ)^(B*(n+1))

/-- Each restriction in a scaled step has size comparable to 2^(-n).
A cutoff of 4^(n+1) times Q gives a polynomial loss bounded by cost B n. -/
def ScaledStep (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α δ : ℝ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, B ≤ n → ∀ Q : ℕ, Disk.Scale α Q →
    let s := 1/(Q:ℝ)
    let r := width n * s
    let d := width n * s^2
    let r' := width (n+1) * s
    let d' := width (n+1) * s^2
    s * cost B n ≤ 1 → cost B n * tol n ≤ 1 →
    ∀ V A R : Trial, close u α r d δ V → Errors L α r d s (tol n) V A R →
      ∃ W X Y : Trial, change α r' d' (cost B n * tol n) V W ∧
        Errors L α r' d' s (cost B n * (tol n)^2) W X Y

/-- Starting the parameter disk at the original irrational step. -/
def Seed (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ δ e : ℝ, 0 < δ → 0 < e → ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∃ V A R : Trial, close u α (s/16) (s^2/16) δ V ∧
      Errors L α (s/16) (s^2/16) s e V A R

/-- Initial lifts with polynomially small residual, retaining the same reference. -/
def Seeds (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α δ : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ j : ℕ, let Q := (Real.convergent (α/period) j).den
                     let s := 1/(Q:ℝ)
                     N < Q ∧ ∃ V : Trial, Shape α (s/64) (s^2/64) V ∧
                       close u α (s/64) (s^2/64) δ V ∧ small L α (s/64) (s^2/64) (s^m) V

def inner (s : ℝ) (j : ℕ) := s * (1+(1/2:ℝ)^j) / 128

def goal (s : ℝ) (B j : ℕ) := s^(B*(j+4)^2)

def loss (s : ℝ) (B j : ℕ) := (s⁻¹)^(B*(j+1))

/-- The unscaled analytic correction at one stage on the interior domains. -/
def InteriorStep (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α δ : ℝ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j : ℕ, ∀ V : Trial,
    Shape α (inner s j) (inner (s^2) j) V →
    close u α (inner s j) (inner (s^2) j) δ V →
    small L α (inner s j) (inner (s^2) j) (goal s B j) V →
    ∃ W : Trial,
      Shape α (inner s (j+1)) (inner (s^2) (j+1)) W ∧
      change α (inner s (j+1)) (inner (s^2) (j+1)) (loss s B j * goal s B j) V W ∧
      small L α (inner s (j+1)) (inner (s^2) (j+1)) (loss s B j * (goal s B j)^2) W

end Joint

end TwistBand
