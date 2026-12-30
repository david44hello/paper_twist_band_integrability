-- Adapted from https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Analysis/Analytic/PartialDeriv.lean
-- Google DeepMind formal-papers, PaperLib/Analysis/Analytic/PartialDeriv.lean.
-- Apache License 2.0, see licenses/Apache-PaperLib.txt. Extracted real-slice and complexification results.
-- The imports and section boundaries are adjusted for Lean 4.37.1.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
@[expose] public section

open Filter Finset Function Metric Set Topology
section RealSlice

/-- Canonical real-slice inclusion $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$ sending
$x \mapsto (i \mapsto (x_i : \mathbb{C}))$. -/
@[expose] def ofRealPi {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i ↦ (x i : ℂ)

/-- Continuous `ℝ`-linear map realizing `ofRealPi`. -/
@[expose] noncomputable def ofRealPiCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.piMap fun _ : Fin d ↦ Complex.ofRealCLM

@[simp] theorem ofRealPi_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    ofRealPi x i = (x i : ℂ) := rfl

@[simp] theorem ofRealPiCLM_apply {d : ℕ} (x : Fin d → ℝ) : ofRealPiCLM d x = ofRealPi x := rfl

@[simp] theorem ofRealPi_zero {d : ℕ} : ofRealPi (0 : Fin d → ℝ) = 0 := by ext; simp

@[simp] theorem ofRealPi_add {d : ℕ} (x y : Fin d → ℝ) :
    ofRealPi (x + y) = ofRealPi x + ofRealPi y := by ext i; simp

@[simp] theorem ofRealPi_sub {d : ℕ} (x y : Fin d → ℝ) :
    ofRealPi (x - y) = ofRealPi x - ofRealPi y := by ext i; simp

@[simp] theorem ofRealPi_smul {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    ofRealPi (r • x) = r • ofRealPi x := by ext i; simp [Complex.real_smul]

@[simp] theorem ofRealPi_single {d : ℕ} (i : Fin d) (r : ℝ) :
    ofRealPi (Pi.single i r) = Pi.single i (r : ℂ) := by
  ext j; by_cases h : j = i <;> simp [h]

@[simp] theorem norm_ofRealPi {d : ℕ} (x : Fin d → ℝ) : ‖ofRealPi x‖ = ‖x‖ := by
  simp only [Pi.norm_def, ofRealPi_apply, Complex.nnNorm_real]

@[simp] theorem dist_ofRealPi {d : ℕ} (x y : Fin d → ℝ) :
    dist (ofRealPi x) (ofRealPi y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← ofRealPi_sub, norm_ofRealPi]

end RealSlice

namespace PaperLib.Analysis.Analytic

open scoped BigOperators NNReal ENNReal

section Complexification

private def rePi {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).re

private def imPi {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).im

private lemma norm_rePi_le {d : ℕ} (z : Fin d → ℂ) : ‖rePi z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  exact (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)

private lemma norm_imPi_le {d : ℕ} (z : Fin d → ℂ) : ‖imPi z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  exact (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

private noncomputable def complexifyCLM {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) : (Fin d → ℂ) →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ T (rePi z) + Complex.I • T (imPi z)
      map_add' := fun z w ↦ by
        have hre : rePi (z + w) = rePi z + rePi w := by ext i; simp [rePi]
        have him : imPi (z + w) = imPi z + imPi w := by ext i; simp [imPi]
        rw [hre, him, T.map_add, T.map_add, smul_add]
        abel
      map_smul' := fun c z ↦ by
        have hre : rePi (c • z) = c.re • rePi z - c.im • imPi z := by
          ext i; simp [rePi, imPi, sub_eq_add_neg]
        have him : imPi (c • z) = c.re • imPi z + c.im • rePi z := by
          ext i; simp [rePi, imPi]
        rw [hre, him, T.map_sub, T.map_add, T.map_smul, T.map_smul, T.map_smul, T.map_smul]
        simp only [RingHom.id_apply, ← Complex.coe_smul]
        set u := T (rePi z)
        set v := T (imPi z)
        have hc1 : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
          rw [mul_comm]; exact Complex.re_add_im c
        have hc2 : -(c.im : ℂ) + Complex.I * (c.re : ℂ) = c * Complex.I := by
          calc -(c.im : ℂ) + Complex.I * (c.re : ℂ)
              = Complex.I * (c.re : ℂ) + (Complex.I * Complex.I) * (c.im : ℂ) := by
                  rw [Complex.I_mul_I]; ring
            _ = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * Complex.I := by ring
            _ = c * Complex.I := by rw [hc1]
        calc (c.re : ℂ) • u - (c.im : ℂ) • v + Complex.I • ((c.re : ℂ) • v + (c.im : ℂ) • u)
            = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u +
                (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
              rw [sub_eq_add_neg]; simp only [add_smul, neg_smul, smul_add, smul_smul]; abel
          _ = c • u + (c * Complex.I) • v := by rw [hc1, hc2]
          _ = c • (u + Complex.I • v) := by rw [smul_add, mul_smul] }
    (2 * ‖T‖)
    (fun z ↦ by
      calc ‖T (rePi z) + Complex.I • T (imPi z)‖
          ≤ ‖T (rePi z)‖ + ‖Complex.I • T (imPi z)‖ := norm_add_le _ _
        _ = ‖T (rePi z)‖ + ‖T (imPi z)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖T‖ * ‖rePi z‖ + ‖T‖ * ‖imPi z‖ := add_le_add (T.le_opNorm _) (T.le_opNorm _)
        _ ≤ ‖T‖ * ‖z‖ + ‖T‖ * ‖z‖ := add_le_add
            (mul_le_mul_of_nonneg_left (norm_rePi_le z) (norm_nonneg T))
            (mul_le_mul_of_nonneg_left (norm_imPi_le z) (norm_nonneg T))
        _ = 2 * ‖T‖ * ‖z‖ := by ring)

private lemma complexifyCLM_apply {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) (z : Fin d → ℂ) :
    complexifyCLM T z = T (rePi z) + Complex.I • T (imPi z) := rfl

private lemma complexifyCLM_ofRealPi {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) (x : Fin d → ℝ) :
    complexifyCLM T (ofRealPi x) = T x := by
  have hre : rePi (ofRealPi x) = x := by ext i; simp [rePi]
  have him : imPi (ofRealPi x) = 0 := by ext; simp [imPi]
  rw [complexifyCLM_apply, hre, him, T.map_zero, smul_zero, add_zero]

private lemma norm_complexifyCLM_le {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) :
    ‖complexifyCLM T‖ ≤ 2 * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Complex-multilinear extension of a real continuous `k`-multilinear map into a complex
normed space `F`, defined recursively on `k` by splitting each argument via `rePi` and `imPi`. -/
private noncomputable def complexifyMultilinearMap (d : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin d → ℂ) F
  | 0 =>
    LinearMap.mkContinuous
      { toFun := fun M ↦
          ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ Fin d → ℂ) (M 0)
        map_add' := fun _ _ ↦ by ext v; simp
        map_smul' := fun _ _ ↦ by ext v; simp }
      1
      (fun M ↦ by
        change ‖ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ Fin d → ℂ) (M 0)‖ ≤
          1 * ‖M‖
        rw [ContinuousMultilinearMap.norm_constOfIsEmpty, one_mul]
        exact (M.le_opNorm 0).trans_eq (by simp))
  | k + 1 =>
    let L := complexifyMultilinearMap d F k
    LinearMap.mkContinuous
      { toFun := fun M ↦
          (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp M.curryLeft))
        map_add' := fun M₁ M₂ ↦ by
          ext v
          have hadd : ∀ x : Fin d → ℝ,
              (M₁ + M₂).curryLeft x = M₁.curryLeft x + M₂.curryLeft x := fun x ↦ by
            ext m; simp [ContinuousMultilinearMap.curryLeft_apply]
          change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp (M₁ + M₂).curryLeft))) v =
            ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
              (complexifyCLM (L.comp M₁.curryLeft)) +
              (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
                (complexifyCLM (L.comp M₂.curryLeft))) v
          rw [add_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            complexifyCLM_apply, complexifyCLM_apply, complexifyCLM_apply]
          simp only [ContinuousLinearMap.comp_apply, hadd, L.map_add, add_apply, smul_add]
          abel
        map_smul' := fun r M ↦ by
          ext v
          have hsmul : ∀ x : Fin d → ℝ, (r • M).curryLeft x = r • M.curryLeft x := fun x ↦ by
            ext m; simp [ContinuousMultilinearMap.curryLeft_apply]
          change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp (r • M).curryLeft))) v =
            (r • (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
              (complexifyCLM (L.comp M.curryLeft))) v
          rw [smul_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            complexifyCLM_apply, complexifyCLM_apply]
          simp only [ContinuousLinearMap.comp_apply, hsmul, L.map_smul, add_apply, smul_apply,
            smul_add, smul_comm r Complex.I] }
      (2 * ‖L‖)
      (fun M ↦ by
        change ‖(continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
          (complexifyCLM (L.comp M.curryLeft))‖ ≤ 2 * ‖L‖ * ‖M‖
        rw [LinearIsometryEquiv.norm_map]
        refine (norm_complexifyCLM_le _).trans ?_
        calc 2 * ‖L.comp M.curryLeft‖
            ≤ 2 * (‖L‖ * ‖M.curryLeft‖) :=
              mul_le_mul_of_nonneg_left (L.opNorm_comp_le M.curryLeft) (by norm_num)
          _ = 2 * ‖L‖ * ‖M‖ := by rw [M.curryLeft_norm]; ring)

private noncomputable abbrev complexifyMultilinear {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin d → ℂ) F :=
  complexifyMultilinearMap d F k M

private lemma complexifyMultilinear_ofRealPi {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F)
    (x : Fin k → Fin d → ℝ) :
    complexifyMultilinear M (fun m ↦ ofRealPi (x m)) = M x := by
  induction k with
  | zero =>
    simp [complexifyMultilinear, complexifyMultilinearMap, Subsingleton.elim x 0]
  | succ k ih =>
    change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
      (complexifyCLM ((complexifyMultilinearMap d F k).comp M.curryLeft)))
      (fun m ↦ ofRealPi (x m)) = M x
    rw [continuousMultilinearCurryLeftEquiv_symm_apply, complexifyCLM_ofRealPi]
    change complexifyMultilinear (M.curryLeft (x 0)) (fun m ↦ ofRealPi (x m.succ)) = M x
    have ih' := ih (M.curryLeft (x 0)) (Fin.tail x)
    dsimp only [Fin.tail] at ih'
    rw [ih', ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]

private lemma norm_complexifyMultilinear_le {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F) :
    ‖complexifyMultilinear M‖ ≤ (2 : ℝ) ^ k * ‖M‖ := by
  have hL : ∀ n : ℕ, ‖complexifyMultilinearMap d F n‖ ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simpa [complexifyMultilinearMap] using LinearMap.mkContinuous_norm_le _ zero_le_one _
    | succ n ih =>
      dsimp only [complexifyMultilinearMap]
      refine (LinearMap.mkContinuous_norm_le _
        (mul_nonneg zero_le_two (norm_nonneg (complexifyMultilinearMap d F n))) _).trans ?_
      calc 2 * ‖complexifyMultilinearMap d F n‖ ≤ 2 * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (n + 1) := by ring
  exact (ContinuousLinearMap.le_opNorm _ M).trans
    (mul_le_mul_of_nonneg_right (hL k) (norm_nonneg M))

/-- Complexification of a real-analytic map `f : (Fin d → ℝ) → F` into a complex Banach space `F`:
there exist `r > 0` and a map `fℂ : (Fin d → ℂ) → F` that is `ℂ`-analytic on
`ball (ofRealPi x₀) r` and agrees with `f` on `ball x₀ r`. -/
theorem exists_complexification_of_analyticAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : (Fin d → ℝ) → F} {x₀ : Fin d → ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ (r : ℝ) (fℂ : (Fin d → ℂ) → F), 0 < r ∧
      AnalyticOnNhd ℂ fℂ (ball (ofRealPi x₀) r) ∧
      ∀ x ∈ ball x₀ r, fℂ (ofRealPi x) = f x := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < R := by
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨r₀, hr₀_pos, hr₀_lt⟩
    exact ⟨r₀, by exact_mod_cast hr₀_pos, hr₀_lt⟩
  let pℂ : FormalMultilinearSeries ℂ (Fin d → ℂ) F := fun k ↦ complexifyMultilinear (p k)
  have hbound : ∃ C : ℝ, ∀ k : ℕ, ‖p k‖ * (r₀ : ℝ) ^ k ≤ C := by
    have hsum : Summable fun k : ℕ ↦ ‖p k‖ * (r₀ : ℝ) ^ k := by
      have hlt : (r₀ : ℝ≥0∞) < p.radius := hr₀_lt.trans_le hp.r_le
      simpa only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_pow] using
        NNReal.summable_coe.mpr (p.summable_nnNorm_mul_pow hlt)
    obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range
    exact ⟨max C 0, fun k ↦ (hC ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C, hC⟩ := hbound
  let r₁ : ℝ≥0 := r₀ / 2
  have hr₁_pos : 0 < (r₁ : ℝ) := half_pos hr₀_pos
  have hr₁_le : (r₁ : ℝ≥0∞) ≤ pℂ.radius := by
    refine pℂ.le_radius_of_bound C fun k ↦ ?_
    calc ‖pℂ k‖ * (r₁ : ℝ) ^ k
        ≤ ((2 : ℝ) ^ k * ‖p k‖) * ((r₀ : ℝ) / 2) ^ k :=
          mul_le_mul_of_nonneg_right (norm_complexifyMultilinear_le (p k)) (by positivity)
      _ = ‖p k‖ * (r₀ : ℝ) ^ k := by rw [div_pow]; field_simp
      _ ≤ C := hC k
  let fℂ : (Fin d → ℂ) → F := fun z ↦ pℂ.sum (z - ofRealPi x₀)
  refine ⟨(r₁ : ℝ), fℂ, hr₁_pos, ?_, ?_⟩
  · intro z hz
    have hz_eball : z - ofRealPi x₀ ∈ Metric.eball (0 : Fin d → ℂ) pℂ.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have hdist : ‖z - ofRealPi x₀‖ < (r₁ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : ‖z - ofRealPi x₀‖ₑ < (r₁ : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hdist
      exact h1.trans_le hr₁_le
    exact AnalyticAt.comp (g := pℂ.sum) (f := fun w : Fin d → ℂ ↦ w - ofRealPi x₀)
      (pℂ.analyticOnNhd _ hz_eball) (analyticAt_id.sub analyticAt_const)
  · intro x hx
    have hx_sub : x - x₀ ∈ Metric.eball (0 : Fin d → ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      have hdist : ‖x - x₀‖ < (r₁ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h1 : ‖x - x₀‖ₑ < (r₀ : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr₀_pos)).mpr
          (hdist.trans (half_lt_self hr₀_pos))
      exact h1.trans hr₀_lt
    have hfx : f x = p.sum (x - x₀) := by
      have := hp.sum hx_sub
      rwa [add_sub_cancel] at this
    rw [hfx]
    dsimp only [fℂ, FormalMultilinearSeries.sum]
    rw [← ofRealPi_sub]
    congr 1
    ext k
    exact complexifyMultilinear_ofRealPi (p k) (fun _ ↦ x - x₀)

end Complexification

section RealSliceIdentity

/-- Multivariable identity theorem from the totally real slice `ℝ^d ⊂ ℂ^d`: a complex-analytic
map on a polydisc centered at a real point `ofRealPi x₀` that vanishes on the real ball
`ball x₀ r` vanishes identically on `ball (ofRealPi x₀) r`. -/
theorem analyticOnNhd_eqOn_zero_of_realSlice {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (ofRealPi x₀) r))
    (hreal : ∀ x ∈ ball x₀ r, F (ofRealPi x) = 0) :
    ∀ z ∈ ball (ofRealPi x₀) r, F z = 0 := by
  induction d with
  | zero =>
    intro z _
    rw [Subsingleton.elim z (ofRealPi x₀)]
    exact hreal x₀ (mem_ball_self hr)
  | succ d ih =>
    have hsplit : ∀ (z : Fin (d + 1) → ℂ) (x : Fin (d + 1) → ℝ),
        z ∈ ball (ofRealPi x) r ↔
          z 0 ∈ ball (x 0 : ℂ) r ∧ (fun i : Fin d ↦ z i.succ) ∈
            ball (ofRealPi (fun i : Fin d ↦ x i.succ)) r := by
      intro z x
      simp only [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ, ofRealPi_apply]
    have hstep1 : ∀ (y : Fin d → ℝ), y ∈ ball (fun i : Fin d ↦ x₀ i.succ) r →
        ∀ ζ ∈ ball (x₀ 0 : ℂ) r, F (Fin.cons ζ (ofRealPi y)) = 0 := by
      intro y hy ζ hζ
      let g : ℂ → E := fun w ↦ F (Fin.cons w (ofRealPi y))
      let emb : ℂ → (Fin (d + 1) → ℂ) := fun w ↦ Fin.cons w (ofRealPi y)
      have hemb_mem : ∀ w ∈ ball (x₀ 0 : ℂ) r, emb w ∈ ball (ofRealPi x₀) r := fun w hw ↦ by
        rw [hsplit]
        refine ⟨by simpa [emb] using hw, ?_⟩
        rw [Metric.mem_ball, ← dist_ofRealPi] at hy
        exact hy
      have hemb_an : ∀ w : ℂ, AnalyticAt ℂ emb w := fun w ↦ by
        have heq : emb = fun u : ℂ ↦
            Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) (ofRealPi y) +
              u • Pi.single (0 : Fin (d + 1)) (1 : ℂ) := by
          ext u j
          refine Fin.cases (by simp [emb]) (fun i ↦ by simp [emb]) j
        rw [heq]
        exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hg_an : AnalyticOnNhd ℂ g (ball (x₀ 0 : ℂ) r) := fun w hw ↦
        (hF _ (hemb_mem w hw)).comp (hemb_an w)
      have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ 0 : ℂ), g w = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨V, hV_open, hx₀V, hVU⟩ := mem_nhdsWithin.mp hU
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (x₀ 0 : ℂ) hx₀V
        let ε : ℝ := min (r / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
        refine ⟨((x₀ 0 + ε : ℝ) : ℂ), hVU ⟨hδ_sub ?_, ?_⟩, ?_⟩
        · simp only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
          rw [show ‖x₀ 0 + ε - x₀ 0‖ = ε by rw [add_sub_cancel_left, Real.norm_of_nonneg hε_pos.le]]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
        · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
          linarith
        · have hx_mem : Fin.cons (x₀ 0 + ε) y ∈ ball x₀ r := by
            rw [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ]
            refine ⟨?_, fun i ↦ by simpa using (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy) i⟩
            simp only [Fin.cons_zero, dist_eq_norm, add_sub_cancel_left,
              Real.norm_of_nonneg hε_pos.le]
            exact (min_le_left _ _).trans_lt (half_lt_self hr)
          have hcons : emb ((x₀ 0 + ε : ℝ) : ℂ) = ofRealPi (Fin.cons (x₀ 0 + ε) y) := by
            ext j; refine Fin.cases (by simp [emb]) (fun i ↦ by simp [emb]) j
          change F (emb ((x₀ 0 + ε : ℝ) : ℂ)) = 0
          rw [hcons]
          exact hreal _ hx_mem
      exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball _ _).isPreconnected (mem_ball_self hr) hfreq hζ
    intro z hz
    obtain ⟨hz0, hz_tail⟩ := (hsplit z x₀).mp hz
    let H : (Fin d → ℂ) → E := fun w ↦ F (Fin.cons (α := fun _ ↦ ℂ) (z 0) w)
    have hH_an : AnalyticOnNhd ℂ H (ball (ofRealPi (fun i : Fin d ↦ x₀ i.succ)) r) := by
      intro w hw
      have hmem : Fin.cons (α := fun _ ↦ ℂ) (z 0) w ∈ ball (ofRealPi x₀) r := by
        rw [hsplit]
        exact ⟨by simpa using hz0, by simpa using hw⟩
      let Ltail : (Fin d → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
        ContinuousLinearMap.pi fun j ↦
          Fin.cases (0 : (Fin d → ℂ) →L[ℂ] ℂ)
            (fun i ↦ ContinuousLinearMap.proj (R := ℂ) i) j
      have hcons_an : AnalyticAt ℂ (fun u : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) u) w := by
        have heq : (fun u : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) u) =
            fun u ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) (0 : Fin d → ℂ) + Ltail u := by
          ext u j; refine Fin.cases (by simp [Ltail]) (fun i ↦ by simp [Ltail]) j
        rw [heq]
        exact analyticAt_const.add (Ltail.analyticAt w)
      exact (hF _ hmem).fun_comp hcons_an
    have hH_real : ∀ y ∈ ball (fun i : Fin d ↦ x₀ i.succ) r, H (ofRealPi y) = 0 := fun y hy ↦
      hstep1 y hy (z 0) hz0
    have hres := ih hH_an hH_real (fun i : Fin d ↦ z i.succ) hz_tail
    have hz_eq : Fin.cons (α := fun _ ↦ ℂ) (z 0) (fun i : Fin d ↦ z i.succ) = z := by
      ext j; refine Fin.cases (by simp) (fun i ↦ by simp) j
    simpa only [H, hz_eq] using hres

end RealSliceIdentity

end PaperLib.Analysis.Analytic
