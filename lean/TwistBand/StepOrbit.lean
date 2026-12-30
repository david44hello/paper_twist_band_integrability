-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma stepOrbit_displacement {V : ℝ → ℝ}
    (hm : StrictMono V) (hl : Lift V) (x : ℝ) :
    |V x - x - V 0| ≤ period := by
  have hp : 0 < period := by
    unfold period
    positivity
  let k : ℤ := ⌊x / period⌋
  have hlo : (k : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hhi : x < ((k : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  let f : ℝ → ℝ := fun u => V u - u
  have hf : Function.Periodic f period := by
    intro u
    dsimp [f]
    rw [hl u]
    ring
  have hshift : V ((k : ℝ) * period) - (k : ℝ) * period = V 0 - 0 := by
    simpa only [f, zsmul_eq_mul, zero_add] using hf.zsmul k (0 : ℝ)
  rw [add_mul, one_mul] at hhi
  have h₁ := hm.monotone hlo
  have h₂ := hm hhi
  rw [hl ((k : ℝ) * period)] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma stepOrbit_le {V W : ℝ → ℝ} {y t x s : ℝ}
    (hmV : StrictMono V) (hlV : Lift V)
    (hmW : StrictMono W) (hlW : Lift W)
    (he : ∀ n : ℕ, V (y + (n : ℝ) * t) = W (x + (n : ℝ) * s)) :
    t ≤ s := by
  by_contra! hst
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((x - y + W 0 - V 0 + 2 * period) / (t - s))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hst)).mp hn
  have h₁ := (abs_le.mp
    (stepOrbit_displacement hmV hlV (y + (n : ℝ) * t))).1
  have h₂ := (abs_le.mp
    (stepOrbit_displacement hmW hlW (x + (n : ℝ) * s))).2
  linarith [he n]

private lemma stepOrbit_lift {T D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    {F Φ : Plane → Plane} (h : Family F D γ T Φ)
    {t : ℝ} (ht : t ∈ T) : Lift (chartBase Φ t) := by
  intro y
  exact congrArg Prod.fst (h.periodic t ht y)

theorem family_injective {T D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    {F Φ : Plane → Plane} (h : Family F D γ T Φ) :
    InjOn Φ (cylinder T) := by
  rintro ⟨y, t⟩ ht ⟨x, s⟩ hs he
  change t ∈ T at ht
  change s ∈ T at hs
  have horbit : ∀ n : ℕ,
      Φ (y + (n : ℝ) * t, t) = Φ (x + (n : ℝ) * s, s) := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      have hnext := congrArg F ih
      rw [h.dynamics t ht, h.dynamics s hs] at hnext
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hnext
  have hb : ∀ n : ℕ,
      chartBase Φ t (y + (n : ℝ) * t) =
        chartBase Φ s (x + (n : ℝ) * s) := by
    intro n
    exact congrArg Prod.fst (horbit n)
  have hmt : StrictMono (chartBase Φ t) :=
    strictMono_of_deriv_pos (h.speed t ht)
  have hms : StrictMono (chartBase Φ s) :=
    strictMono_of_deriv_pos (h.speed s hs)
  have hlt := stepOrbit_lift h ht
  have hls := stepOrbit_lift h hs
  have hts : t = s := by
    apply le_antisymm
    · exact stepOrbit_le (y := y) (x := x) hmt hlt hms hls hb
    · exact stepOrbit_le (y := x) (x := y) hms hls hmt hlt
        (fun n => (hb n).symm)
  subst s
  have hbase : chartBase Φ t y = chartBase Φ t x :=
    congrArg Prod.fst he
  have hyx : y = x := hmt.injective hbase
  subst x
  rfl

end TwistBand
