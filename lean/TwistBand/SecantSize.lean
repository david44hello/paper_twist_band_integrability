-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem periodic_positive_bounds {f : ℝ → ℝ}
    (hc : Continuous f) (hper : Function.Periodic f period)
    (hp : ∀ x, 0 < f x) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x, a ≤ f x ∧ f x ≤ A := by
  have hT : 0 < period := by
    unfold period
    positivity
  have hne : (Icc (0 : ℝ) period).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨A, _, hA⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨f a, f A, hp a, hp A, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have hn₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hT).mp (Int.floor_le (x / period))
  have hn₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / period))
  have hy : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor
    · exact sub_nonneg.mpr hn₁
    · linarith
  have he : f (x - n • period) = f x := by
    simpa only [sub_add_cancel] using
      ((hper.zsmul n) (x - n • period)).symm
  rw [← he]
  exact ⟨ha hy, hA hy⟩

private theorem periodic_deriv_of_shift {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ)
    (he : ∀ x, f (x + period) = f x + c) :
    Function.Periodic (deriv f) period := by
  intro x
  have hd : HasDerivAt (fun t => f (t + period)) (deriv f (x + period)) x := by
    simpa only [Function.comp_def, mul_one, one_mul] using
      (hf (x + period)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const period)
  have heq : (fun t => f (t + period)) = fun t => f t + c := funext he
  rw [heq] at hd
  exact hd.unique ((hf x).hasDerivAt.add_const c)

private theorem graph_deriv_bound {γ : ℝ → ℝ}
    (hc : ContDiff ℝ 1 γ) (hper : Function.Periodic γ period) :
    ∃ G : ℝ, 0 < G ∧ ∀ x, |deriv γ x| ≤ G := by
  have hd : Function.Periodic (deriv γ) period := by
    apply periodic_deriv_of_shift (hc.differentiable (by simp)) 0
    intro x
    rw [hper x, add_zero]
  have hcont : Continuous (fun x => |deriv γ x| + 1) :=
    (hc.continuous_deriv le_rfl).abs.add continuous_const
  have hperiod : Function.Periodic (fun x => |deriv γ x| + 1) period := by
    intro x
    change |deriv γ (x + period)| + 1 = |deriv γ x| + 1
    rw [hd x]
  obtain ⟨_, G, _, hG, hbounds⟩ :=
    periodic_positive_bounds hcont hperiod (fun x => by positivity)
  refine ⟨G, hG, fun x => ?_⟩
  exact le_trans (le_add_of_nonneg_right zero_le_one) (hbounds x).2

private theorem twist_dp_shift {F : Plane → Plane} {U : Set Plane}
    (h : Twist F U) (x p : ℝ) (hz : (x, p) ∈ U) :
    dp (Prod.fst ∘ F) (x + period, p) = dp (Prod.fst ∘ F) (x, p) := by
  have ht : Tendsto (fun t : ℝ => (x, t)) (𝓝 p) (𝓝 (x, p)) := by
    have hc : Continuous (fun t : ℝ => (x, t)) := by fun_prop
    exact hc.continuousAt
  have hm : ∀ᶠ z in 𝓝 (x, p), z ∈ U := h.domain.mem_nhds hz
  have he : (fun t : ℝ => (F (x + period, t)).1) =ᶠ[𝓝 p]
      (fun t : ℝ => (F (x, t)).1 + period) := by
    filter_upwards [ht.eventually hm] with t hmem
    exact congrArg Prod.fst (h.equivariant (x, t) hmem)
  change deriv (fun t : ℝ => (F (x + period, t)).1) p =
    deriv (fun t : ℝ => (F (x, t)).1) p
  rw [he.deriv_eq, deriv_add_const]

private theorem twist_coefficient_bounds {F : Plane → Plane} {U : Set Plane}
    {γ V : ℝ → ℝ} {α : ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hp : PositiveSpeed V)
    (hk : Continuous (speed V)) (hkp : Function.Periodic (speed V) period) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ y,
      b ≤ twistB F γ V α y ∧ twistB F γ V α y ≤ B := by
  let D : ℝ → ℝ := fun y => dp (Prod.fst ∘ F) (point γ V y)
  have ha : AnalyticOnNhd ℝ (Prod.fst ∘ F) U := by
    intro z hz
    have hf : AnalyticAt ℝ (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) (F z) := by
      apply ContinuousLinearMap.analyticAt
    exact hf.comp (h.analytic z hz)
  have hda := (partials_analytic h.domain ha).2
  have hpoint : Continuous (point γ V) := by
    exact hp.1.continuous.prodMk (hg.1.comp hp.1.continuous)
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hz : point γ V y ∈ U := hu (V y)
    have hd : ContinuousAt (dp (Prod.fst ∘ F)) (point γ V y) :=
      (hda (point γ V y) hz).continuousAt
    exact hd.comp (hpoint.continuousAt (x := y))
  have hDp : Function.Periodic D period := by
    intro y
    change dp (Prod.fst ∘ F) (V (y + period), γ (V (y + period))) =
      dp (Prod.fst ∘ F) (V y, γ (V y))
    rw [hv.1 y, hg.2.1 (V y)]
    exact twist_dp_shift h (V y) (γ (V y)) (hu (V y))
  have hpos : ∀ y, 0 < speed V y := hp.2
  have htrans : Continuous (fun y : ℝ => y + α) := by fun_prop
  have hb : Continuous (twistB F γ V α) := by
    exact hD.div (hk.mul (hk.comp htrans))
      (fun y => (mul_pos (hpos y) (hpos (y + α))).ne')
  have hbp : Function.Periodic (twistB F γ V α) period := by
    intro y
    change D (y + period) / (speed V (y + period) * speed V (y + period + α)) =
      D y / (speed V y * speed V (y + α))
    rw [hDp y, hkp y, show y + period + α = y + α + period by ring,
      hkp (y + α)]
  apply periodic_positive_bounds hb hbp
  intro y
  exact div_pos (h.positive (point γ V y) (hu (V y)))
    (mul_pos (hpos y) (hpos (y + α)))

private theorem increment_bounds {V : ℝ → ℝ} {a A : ℝ}
    (ha : 0 < a)
    (hs : ∀ x y : ℝ, x ≤ y →
      a * (y - x) ≤ V y - V x ∧ V y - V x ≤ A * (y - x))
    (t y : ℝ) :
    a * |t| ≤ |V (y + t) - V y| ∧
    |V (y + t) - V y| ≤ A * |t| ∧
    0 ≤ t * (V (y + t) - V y) := by
  rcases le_total 0 t with ht | ht
  · obtain ⟨hl, hu⟩ := hs y (y + t) (by linarith)
    rw [add_sub_cancel_left] at hl hu
    have hd : 0 ≤ V (y + t) - V y :=
      le_trans (mul_nonneg ha.le ht) hl
    rw [abs_of_nonneg ht, abs_of_nonneg hd]
    exact ⟨hl, hu, mul_nonneg ht hd⟩
  · obtain ⟨hl, hu⟩ := hs (y + t) y (by linarith)
    rw [show y - (y + t) = -t by ring] at hl hu
    have hd : V (y + t) - V y ≤ 0 := by
      have hnonneg : 0 ≤ a * (-t) := mul_nonneg ha.le (neg_nonneg.mpr ht)
      linarith
    rw [abs_of_nonpos ht, abs_of_nonpos hd]
    exact ⟨by linarith, by linarith, mul_nonneg_of_nonpos_of_nonpos ht hd⟩

private theorem graph_error_bound {γ : ℝ → ℝ} {K G : ℝ}
    (hl : ∀ x y, |γ x - γ y| ≤ K * |x - y|)
    (hd : ∀ x, |deriv γ x| ≤ G) (x y : ℝ) :
    |γ x - γ y - deriv γ y * (x - y)| ≤ (K + G) * |x - y| := by
  calc
    _ ≤ |γ x - γ y| + |deriv γ y * (x - y)| := by
      apply abs_le.mpr
      constructor
      · linarith only [neg_le_abs (γ x - γ y),
          le_abs_self (deriv γ y * (x - y))]
      · linarith only [le_abs_self (γ x - γ y),
          neg_le_abs (deriv γ y * (x - y))]
    _ ≤ (K + G) * |x - y| := by
      rw [abs_mul, add_mul]
      exact add_le_add (hl x y)
        (mul_le_mul_of_nonneg_right (hd y) (abs_nonneg _))

private theorem secant_coordinate_bounds {γ V : ℝ → ℝ} {a A s S K G : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hs : 0 < s) (hS : 0 < S)
    (hK : 0 < K) (hG : 0 < G)
    (hinc : ∀ x y : ℝ, x ≤ y →
      a * (y - x) ≤ V y - V x ∧ V y - V x ≤ A * (y - x))
    (hk : ∀ y, s ≤ speed V y ∧ speed V y ≤ S)
    (hl : ∀ x y, |γ x - γ y| ≤ K * |x - y|)
    (hd : ∀ x, |deriv γ x| ≤ G) (t y : ℝ) :
    (a / S) * |t| ≤ |u V t y| ∧
    |u V t y| ≤ (A / s) * |t| ∧
    |v γ V t y| ≤ (S * ((K + G) * A)) * |t| ∧
    0 ≤ t * u V t y := by
  obtain ⟨hlo, hhi, hsign⟩ := increment_bounds ha hinc t y
  have hky : 0 < speed V y := lt_of_lt_of_le hs (hk y).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u, abs_div, abs_of_pos hky, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hS hky).2
    exact mul_le_mul hlo (hk y).2 hky.le (abs_nonneg _)
  · rw [u, abs_div, abs_of_pos hky, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hky hs).2
    exact mul_le_mul hhi (hk y).1 hs.le (mul_nonneg hA.le (abs_nonneg _))
  · have herr :
        |γ (V (y + t)) - γ (V y) - slope γ V y * (V (y + t) - V y)| ≤
          (K + G) * (A * |t|) := by
      exact (graph_error_bound hl hd (V (y + t)) (V y)).trans
        (mul_le_mul_of_nonneg_left hhi (add_pos hK hG).le)
    rw [v, abs_mul, abs_of_pos hky]
    calc
      _ ≤ S * ((K + G) * (A * |t|)) :=
        mul_le_mul (hk y).2 herr (abs_nonneg _) hS.le
      _ = (S * ((K + G) * A)) * |t| := by ring
  · rw [u, ← mul_div_assoc]
    exact div_nonneg hsign hky.le

theorem bounded_secants {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hp : PositiveSpeed V)
    (hc : ContDiff ℝ 1 γ)
    (hLip : ∃ K : ℝ, 0 < K ∧ ∀ x y, |γ x - γ y| ≤ K*|x-y|) :
    boundedSecants γ V (twistB F γ V α) := by
  have hkc : Continuous (speed V) := hp.1.continuous_deriv le_rfl
  have hkp : Function.Periodic (speed V) period :=
    periodic_deriv_of_shift (hp.1.differentiable (by simp)) period hv.1
  obtain ⟨s, S, hs, hS, hk⟩ :=
    periodic_positive_bounds hkc hkp hp.2
  obtain ⟨b, B, hb, _, hbounds⟩ :=
    twist_coefficient_bounds h hu hg hv hp hkc hkp
  obtain ⟨G, hG, hd⟩ := graph_deriv_bound hc hg.2.1
  obtain ⟨K, hK, hl⟩ := hLip
  obtain ⟨a, A, ha, hA, hinc⟩ := hv.2.1
  let m := min b (min s (a / S))
  let M := max 1 (max B (max S (max (A / s) (S * ((K + G) * A)))))
  have hm : 0 < m := lt_min hb (lt_min hs (div_pos ha hS))
  have hM : 1 ≤ M := le_max_left _ _
  have hmb : m ≤ b := min_le_left _ _
  have hms : m ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hmu : m ≤ a / S := (min_le_right _ _).trans (min_le_right _ _)
  have hBM : B ≤ M := by simp [M, le_max_iff]
  have hSM : S ≤ M := by simp [M, le_max_iff]
  have huM : A / s ≤ M := by simp [M, le_max_iff]
  have hvM : S * ((K + G) * A) ≤ M := by simp [M, le_max_iff]
  refine ⟨m, M, hm, hM, ?_, ?_⟩
  · intro y
    exact ⟨hmb.trans (hbounds y).1, (hbounds y).2.trans hBM,
      hms.trans (hk y).1, (hk y).2.trans hSM⟩
  · intro t y
    obtain ⟨hlo, hhi, hvhi, hsign⟩ :=
      secant_coordinate_bounds ha hA hs hS hK hG hinc hk hl hd t y
    exact ⟨(mul_le_mul_of_nonneg_right hmu (abs_nonneg t)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right huM (abs_nonneg t)),
      hvhi.trans (mul_le_mul_of_nonneg_right hvM (abs_nonneg t)),
      hsign⟩

end TwistBand
