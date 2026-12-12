/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Young functions

van der Vaart and Wellner (2023), §2.2.1, p. 144. A *Young function* is a convex function
`ψ : [0, ∞) → [0, ∞)` with `ψ(0) = 0` that is not identically zero. Here `ψ : ℝ → ℝ` and only its
values on `[0, ∞)` matter.

## Main declarations

* `IsYoung ψ`; consequences: `IsYoung.monotoneOn` (a Young function is nondecreasing, so the
  "nondecreasing" hypothesis of Lemma 2.2.2 and Theorem 2.2.4 is automatic),
  `IsYoung.continuousOn`, `IsYoung.tendsto_atTop`.
* `youngExt ψ : ℝ≥0∞ → ℝ≥0∞`, the extension with `youngExt ψ ⊤ = ⊤`; monotone and continuous.
* `youngInv ψ : ℝ≥0∞ → ℝ≥0∞`, the generalized inverse `m ↦ sup {x : ψ x ≤ m}`, written `ψ⁻¹`
  in the book.
-/

namespace EmpiricalProcess

open Set Filter Topology
open scoped ENNReal NNReal

/-- A Young function (p. 144): convex on `[0, ∞)`, zero at zero, nonnegative, not identically
zero on `[0, ∞)`. -/
structure IsYoung (ψ : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Ici 0) ψ
  map_zero : ψ 0 = 0
  nonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ ψ x
  exists_ne_zero : ∃ x, 0 ≤ x ∧ ψ x ≠ 0

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

/-- `ψ (t x) ≤ t ψ x` for `t ∈ [0, 1]`, `x ≥ 0`. -/
theorem le_mul_self {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) : ψ (t * x) ≤ t * ψ x := by
  have := hψ.convexOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx) (sub_nonneg.2 ht1) ht0 (by ring)
  simpa [hψ.map_zero] using this

theorem monotoneOn : MonotoneOn ψ (Ici 0) := by
  intro x hx y hy hxy
  rcases (mem_Ici.1 hy).eq_or_lt with h | h
  · have : x = 0 := le_antisymm (h ▸ hxy) hx
    rw [this, ← h]
  · have ht : x / y ≤ 1 := (div_le_one h).2 hxy
    have := hψ.le_mul_self (div_nonneg hx h.le) ht h.le
    rw [div_mul_cancel₀ _ h.ne'] at this
    calc ψ x ≤ x / y * ψ y := this
      _ ≤ 1 * ψ y := mul_le_mul_of_nonneg_right ht (hψ.nonneg h.le)
      _ = ψ y := one_mul _

theorem mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ψ x ≤ ψ y :=
  hψ.monotoneOn hx (hx.trans hxy) hxy

/-- A point where `ψ` is strictly positive. -/
theorem exists_pos : ∃ x₀, 0 < x₀ ∧ 0 < ψ x₀ := by
  obtain ⟨x, hx, hne⟩ := hψ.exists_ne_zero
  have hpos : 0 < ψ x := lt_of_le_of_ne (hψ.nonneg hx) (Ne.symm hne)
  rcases hx.eq_or_lt with h | h
  · rw [← h, hψ.map_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact ⟨x, h, hpos⟩

/-- Linear growth beyond a point: `ψ x ≥ (x / x₀) ψ x₀` for `x ≥ x₀ > 0`. -/
theorem div_mul_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) : x / x₀ * ψ x₀ ≤ ψ x := by
  have hxpos : 0 < x := hx₀.trans_le hx
  have := hψ.le_mul_self (div_nonneg hx₀.le hxpos.le) ((div_le_one hxpos).2 hx) hxpos.le
  rw [div_mul_cancel₀ _ hxpos.ne'] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ hx₀]
  calc x * ψ x₀ ≤ x * (x₀ / x * ψ x) := mul_le_mul_of_nonneg_left this hxpos.le
    _ = ψ x * x₀ := by field_simp

/-- A linear bound by `ψ`: `x ≤ x₀ + (x₀ / ψ x₀) ψ x` for `x ≥ 0`. -/
theorem le_add_mul {x₀ x : ℝ} (hx₀ : 0 < x₀) (hψx₀ : 0 < ψ x₀) (hx : 0 ≤ x) :
    x ≤ x₀ + x₀ / ψ x₀ * ψ x := by
  rcases le_total x x₀ with h | h
  · have := mul_nonneg (div_nonneg hx₀.le hψx₀.le) (hψ.nonneg hx)
    linarith
  · have h1 := hψ.div_mul_le hx₀ h
    have : x ≤ x₀ / ψ x₀ * ψ x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hψx₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ hx₀] at h1
      linarith
    linarith

theorem tendsto_atTop : Tendsto ψ atTop atTop := by
  obtain ⟨x₀, hx₀, hψx₀⟩ := hψ.exists_pos
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_id.atTop_div_const hx₀).atTop_mul_const hψx₀)
  filter_upwards [eventually_ge_atTop x₀] with x hx
  exact hψ.div_mul_le hx₀ hx

theorem continuousOn : ContinuousOn ψ (Ici 0) := by
  intro x hx
  rcases (mem_Ici.1 hx).eq_or_lt with h | h
  · -- continuity at `0` from `0 ≤ ψ y ≤ y ψ 1` for `y ∈ [0, 1]`
    rw [← h]
    have hlim : Tendsto (fun y : ℝ => y * ψ 1) (𝓝[Ici 0] 0) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => y * ψ 1) (𝓝 0) (𝓝 (0 * ψ 1)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ y in 𝓝[Ici 0] (0 : ℝ), ψ y ≤ y * ψ 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with y hy hy1
      simpa using hψ.le_mul_self hy (le_of_lt hy1) zero_le_one
    have hge : ∀ᶠ y in 𝓝[Ici 0] (0 : ℝ), 0 ≤ ψ y := by
      filter_upwards [self_mem_nhdsWithin] with y hy using hψ.nonneg hy
    rw [ContinuousWithinAt, hψ.map_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hge hle
  · have hc := hψ.convexOn.continuousOn_interior
    rw [interior_Ici] at hc
    exact (hc.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

end IsYoung

/-! ### The extension to `[0, ∞]` -/

/-- `ψ` on `[0, ∞]`, with `ψ(∞) = ∞`. -/
noncomputable def youngExt (ψ : ℝ → ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ⊤ then ⊤ else ENNReal.ofReal (ψ y.toReal)

@[simp] theorem youngExt_top (ψ : ℝ → ℝ) : youngExt ψ ⊤ = ⊤ := by simp [youngExt]

theorem youngExt_coe (ψ : ℝ → ℝ) (x : ℝ≥0) : youngExt ψ x = ENNReal.ofReal (ψ x) := by
  simp [youngExt]

theorem youngExt_of_ne_top (ψ : ℝ → ℝ) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    youngExt ψ y = ENNReal.ofReal (ψ y.toReal) := by simp [youngExt, hy]

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

@[simp] theorem youngExt_zero : youngExt ψ 0 = 0 := by
  simp [youngExt, hψ.map_zero]

theorem monotone_youngExt : Monotone (youngExt ψ) := by
  intro y z hyz
  by_cases hz : z = ⊤
  · simp [hz]
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top hz hyz
  rw [youngExt_of_ne_top ψ hy, youngExt_of_ne_top ψ hz]
  exact ENNReal.ofReal_le_ofReal
    (hψ.mono ENNReal.toReal_nonneg (ENNReal.toReal_mono hz hyz))

theorem continuous_youngExt : Continuous (youngExt ψ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = ⊤
  · -- at `⊤`: `ψ` tends to infinity
    subst hy
    rw [ContinuousAt, youngExt_top, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    obtain ⟨x, hx⟩ := (hψ.tendsto_atTop.eventually_gt_atTop (M : ℝ)).exists_forall_of_atTop
    set R := max x 0 with hR
    have hR0 : 0 ≤ R := le_max_right _ _
    have hψR : (M : ℝ) < ψ R := hx R (le_max_left _ _)
    filter_upwards [lt_mem_nhds (ENNReal.ofReal_lt_top (r := R))] with z hz
    by_cases hzt : z = ⊤
    · simp [hzt]
    rw [youngExt_of_ne_top ψ hzt]
    have hle : R ≤ z.toReal := ((ENNReal.ofReal_lt_iff_lt_toReal hR0 hzt).1 hz).le
    have h1 : (M : ℝ) < ψ z.toReal := lt_of_lt_of_le hψR (hψ.mono hR0 hle)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt M.coe_nonneg h1)).2 h1
  · -- at a finite point: continuity of `ψ` on `[0, ∞)`
    have hcont : ContinuousAt (fun z : ℝ≥0∞ => ENNReal.ofReal (ψ z.toReal)) y := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      have h1 : ContinuousAt ENNReal.toReal y := ENNReal.continuousAt_toReal hy
      have h2 : ContinuousWithinAt ψ (Ici 0) y.toReal :=
        hψ.continuousOn _ (mem_Ici.2 ENNReal.toReal_nonneg)
      have h3 : Tendsto ENNReal.toReal (𝓝 y) (𝓝[Ici 0] y.toReal) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
      exact h2.tendsto.comp h3
    refine hcont.congr ?_
    filter_upwards [(ENNReal.isOpen_ne_top.mem_nhds hy)] with z hz
    exact (youngExt_of_ne_top ψ hz).symm

/-- Monotone convergence for `youngExt`. -/
theorem youngExt_iSup {ι : Sort*} (g : ι → ℝ≥0∞) :
    youngExt ψ (⨆ i, g i) = ⨆ i, youngExt ψ (g i) :=
  hψ.monotone_youngExt.map_iSup_of_continuousAt hψ.continuous_youngExt.continuousAt
    hψ.youngExt_zero

/-- `ψ (t y) ≤ t ψ y` on `[0, ∞]` for `t ≤ 1`. -/
theorem youngExt_mul_le {t : ℝ≥0∞} (ht : t ≤ 1) (y : ℝ≥0∞) :
    youngExt ψ (t * y) ≤ t * youngExt ψ y := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hψ.youngExt_zero]
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht
  by_cases hy : y = ⊤
  · simp [hy, ENNReal.mul_top ht0]
  rw [youngExt_of_ne_top ψ hy, youngExt_of_ne_top ψ (ENNReal.mul_ne_top htt hy),
    ENNReal.toReal_mul, ← ENNReal.ofReal_toReal htt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.ofReal_toReal htt]
  exact hψ.le_mul_self ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using ht)) ENNReal.toReal_nonneg

/-- Convexity on `[0, ∞]`: `ψ (a y + b z) ≤ a ψ y + b ψ z` for `a + b = 1`. -/
theorem youngExt_add_le {a b : ℝ≥0∞} (hab : a + b = 1) (y z : ℝ≥0∞) :
    youngExt ψ (a * y + b * z) ≤ a * youngExt ψ y + b * youngExt ψ z := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [zero_add] at hab
    simp [hab]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [add_zero] at hab
    simp [hab]
  by_cases hy : y = ⊤
  · simp [hy, ENNReal.mul_top ha0]
  by_cases hz : z = ⊤
  · simp [hz, ENNReal.mul_top hb0]
  have hsum : a * y + b * z ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ha hy, ENNReal.mul_ne_top hb hz⟩
  rw [youngExt_of_ne_top ψ hsum, youngExt_of_ne_top ψ hy, youngExt_of_ne_top ψ hz,
    ← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hψ.nonneg ENNReal.toReal_nonneg))
      (mul_nonneg ENNReal.toReal_nonneg (hψ.nonneg ENNReal.toReal_nonneg))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha hb, hab, ENNReal.toReal_one]
  have := hψ.convexOn.2 (mem_Ici.2 (ENNReal.toReal_nonneg (a := y)))
    (mem_Ici.2 (ENNReal.toReal_nonneg (a := z))) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab'
  simp only [smul_eq_mul] at this
  rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ENNReal.toReal_add
    (ENNReal.mul_ne_top ha hy) (ENNReal.mul_ne_top hb hz), ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact this

end IsYoung

/-! ### The generalized inverse -/

/-- The generalized inverse `ψ⁻¹(m) = sup {x ≥ 0 : ψ x ≤ m}` on `[0, ∞]`. -/
noncomputable def youngInv (ψ : ℝ → ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : ℝ≥0) (_ : youngExt ψ x ≤ m), (x : ℝ≥0∞)

theorem youngInv_mono (ψ : ℝ → ℝ) : Monotone (youngInv ψ) := fun _ _ hmn =>
  iSup₂_mono' fun x hx => ⟨x, hx.trans hmn, le_rfl⟩

theorem le_youngInv {ψ : ℝ → ℝ} {x : ℝ≥0} {m : ℝ≥0∞} (h : youngExt ψ x ≤ m) :
    (x : ℝ≥0∞) ≤ youngInv ψ m :=
  le_iSup₂ (f := fun (x : ℝ≥0) (_ : youngExt ψ x ≤ m) => (x : ℝ≥0∞)) x h

theorem youngInv_le_iff {ψ : ℝ → ℝ} {m c : ℝ≥0∞} :
    youngInv ψ m ≤ c ↔ ∀ x : ℝ≥0, youngExt ψ x ≤ m → (x : ℝ≥0∞) ≤ c := iSup₂_le_iff

@[simp] theorem youngInv_top (ψ : ℝ → ℝ) : youngInv ψ ⊤ = ⊤ := by
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ⨆ n : ℕ, (n : ℝ≥0∞) := ENNReal.iSup_natCast.symm
    _ ≤ youngInv ψ ⊤ :=
      iSup_le fun n => by exact_mod_cast le_youngInv (ψ := ψ) (x := (n : ℝ≥0)) le_top

end EmpiricalProcess
