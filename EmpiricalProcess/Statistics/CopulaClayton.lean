/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaMap

/-!
# The Clayton copula (Problem 3.10.16)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problem 3.10.16 (p. 547): the Archimedean copula `C(u, v) = ψ⁻¹(ψ(u) + ψ(v))` with generator
`ψ(t) = (t^{−θ} − 1)/θ`, `0 < t ≤ 1`, `θ > 0` (the Clayton copula), satisfies the condition of
Lemma 3.10.30 (p. 535): its partial derivatives `Ċ₁` and `Ċ₂` exist and are continuous on
`(0, 1) × [0, 1]` and `[0, 1] × (0, 1)`.

## Encoding

With `a = u^θ` and `b = v^θ`,
`ψ⁻¹(ψ(u) + ψ(v)) = (u^{−θ} + v^{−θ} − 1)^{−1/θ} = (ab / (a + b − ab))^{1/θ}` for `u, v ∈ (0, 1]`.
The right side is `claytonCopula θ (u, v)`; it is defined for all real `u, v`, and on `[0, 1]²` it
is the continuous extension of the left side to the edges `u = 0` and `v = 0` (where it vanishes).
The partial derivative in the first argument is
`Ċ₁(u, v) = u^{−θ−1} (u^{−θ} + v^{−θ} − 1)^{−1/θ−1} = (b / (a + b − ab))^{1 + 1/θ}`
(`claytonPartial θ (u, v)`); by symmetry `Ċ₂(u, v) = Ċ₁(v, u)`.

A copula is taken in the sense of Nelsen (1999), Definition 2.2.2: a function on `[0, 1]²` with
`C(u, 0) = C(0, v) = 0`, `C(u, 1) = u`, `C(1, v) = v`, and nonnegative rectangle increments
(2-increasing); equivalently, the restriction to `[0, 1]²` of the distribution function of a
probability measure on `[0, 1]²` with uniform marginals.

## Main declarations

* `claytonCopula_eq_rpow_neg` and `claytonGen_claytonCopula`, `eq_claytonCopula_of_claytonGen`:
  on `(0, 1]²` the definition agrees with the book's formula: `C(u, v) ∈ (0, 1]` is the unique
  point of `(0, 1]` with `ψ(C(u, v)) = ψ(u) + ψ(v)`.
* `claytonCopula_isCopula`: `C` is a copula (boundary values and 2-increasing).
* **Problem 3.10.16**: `hasDerivAt_claytonCopula_fst`, `hasDerivAt_claytonCopula_snd` (the
  partial derivatives exist on `(0, 1) × [0, 1]` and `[0, 1] × (0, 1)`),
  `continuousOn_claytonPartial_fst`, `continuousOn_claytonPartial_snd` (they are continuous
  there), together with `continuousOn_claytonCopula` and `abs_claytonPartial_le_one`.
* `hadamardDiff_copulaMap_clayton`: consequently Lemma 3.10.30 (`hadamardDiff_copulaMap`) applies:
  for the distribution on `ℝ̄²` with uniform marginals on `[0, 1]` and Clayton copula, the copula
  map is Hadamard differentiable tangentially to `copulaTangent`. This is also a non-vacuity
  example of `hadamardDiff_copulaMap` with a copula other than the independence copula.

## Deviations

* The book's `ψ⁻¹` is not given a separate definition; the closed form is used, and its
  agreement with `ψ⁻¹(ψ(u) + ψ(v))` is proved on `(0, 1]²`.
* The condition of Lemma 3.10.30 is verified in the form used by `hadamardDiff_copulaMap`: `C`
  continuous on `[0, 1]²`, `HasDerivAt` of the sections, continuity of `Ċ₁`, `Ċ₂` on the two
  sets, and the bound `|Ċᵢ| ≤ 1` (which the book derives for every copula).
-/

namespace EmpiricalProcess

open Set Filter Topology

section Clayton

variable {θ : ℝ}

/-- **The Clayton generator** `ψ(t) = (t^{−θ} − 1)/θ` (Problem 3.10.16, p. 547). -/
noncomputable def claytonGen (θ t : ℝ) : ℝ := (t ^ (-θ) - 1) / θ

/-- **The Clayton copula** (Problem 3.10.16, p. 547) in closed form:
`C(u, v) = (u^θ v^θ / (u^θ + v^θ − u^θ v^θ))^{1/θ}`, which equals `ψ⁻¹(ψ(u) + ψ(v))` on
`(0, 1]²` (`claytonCopula_eq_rpow_neg`, `claytonGen_claytonCopula`) and vanishes on the edges
`u = 0`, `v = 0` of the unit square. -/
noncomputable def claytonCopula (θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 ^ θ * z.2 ^ θ / (z.1 ^ θ + z.2 ^ θ - z.1 ^ θ * z.2 ^ θ)) ^ θ⁻¹

/-- **The first partial derivative of the Clayton copula**:
`Ċ₁(u, v) = (v^θ / (u^θ + v^θ − u^θ v^θ))^{1 + 1/θ}`, which equals
`u^{−θ−1} (u^{−θ} + v^{−θ} − 1)^{−1/θ−1}` for `u, v ∈ (0, 1]`. -/
noncomputable def claytonPartial (θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.2 ^ θ / (z.1 ^ θ + z.2 ^ θ - z.1 ^ θ * z.2 ^ θ)) ^ (1 + θ⁻¹)

theorem claytonCopula_comm (u v : ℝ) : claytonCopula θ (u, v) = claytonCopula θ (v, u) := by
  simp only [claytonCopula]
  ring_nf

private theorem rpow_mem_Icc (hθ : 0 < θ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u ^ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hu.1 θ, Real.rpow_le_one hu.1 hu.2 hθ.le⟩

private theorem denom_pos {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < a + b - a * b := by
  rcases hb0.eq_or_lt with h | h
  · rw [← h]; simpa using ha
  · nlinarith [mul_nonneg ha.le (sub_nonneg.2 hb1)]

private theorem denom_nonneg {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ a + b - a * b := by
  nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- On `(0, 1]²`, `C(u, v) = (u^{−θ} + v^{−θ} − 1)^{−1/θ}`, the book's `ψ⁻¹(ψ(u) + ψ(v))` with
`ψ⁻¹(s) = (1 + θ s)^{−1/θ}`. -/
theorem claytonCopula_eq_rpow_neg (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    claytonCopula θ (u, v) = (u ^ (-θ) + v ^ (-θ) - 1) ^ (-θ⁻¹) := by
  have ha : 0 < u ^ θ := Real.rpow_pos_of_pos hu.1 θ
  have hb : 0 < v ^ θ := Real.rpow_pos_of_pos hv.1 θ
  have hb1 : v ^ θ ≤ 1 := Real.rpow_le_one hv.1.le hv.2 hθ.le
  have hD := denom_pos ha hb.le hb1
  have hx : u ^ (-θ) + v ^ (-θ) - 1 = (u ^ θ + v ^ θ - u ^ θ * v ^ θ) / (u ^ θ * v ^ θ) := by
    rw [Real.rpow_neg hu.1.le, Real.rpow_neg hv.1.le]
    field_simp
    ring
  rw [hx, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rfl

/-- `C(u, v) ∈ (0, 1]` for `u, v ∈ (0, 1]`. -/
theorem claytonCopula_mem_Ioc (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) : claytonCopula θ (u, v) ∈ Ioc (0 : ℝ) 1 := by
  have ha : 0 < u ^ θ := Real.rpow_pos_of_pos hu.1 θ
  have hb : 0 < v ^ θ := Real.rpow_pos_of_pos hv.1 θ
  have ha1 : u ^ θ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hθ.le
  have hb1 : v ^ θ ≤ 1 := Real.rpow_le_one hv.1.le hv.2 hθ.le
  have hD := denom_pos ha hb.le hb1
  have hr : u ^ θ * v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) ≤ 1 := by
    rw [div_le_one hD]; nlinarith
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    Real.rpow_le_one (by positivity) hr (inv_nonneg.2 hθ.le)⟩

/-- **The defining relation** `ψ(C(u, v)) = ψ(u) + ψ(v)` on `(0, 1]²`. -/
theorem claytonGen_claytonCopula (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    claytonGen θ (claytonCopula θ (u, v)) = claytonGen θ u + claytonGen θ v := by
  have ha : 0 < u ^ θ := Real.rpow_pos_of_pos hu.1 θ
  have hb : 0 < v ^ θ := Real.rpow_pos_of_pos hv.1 θ
  have hb1 : v ^ θ ≤ 1 := Real.rpow_le_one hv.1.le hv.2 hθ.le
  have hD := denom_pos ha hb.le hb1
  have hC : claytonCopula θ (u, v) ^ θ =
      u ^ θ * v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) :=
    Real.rpow_inv_rpow (by positivity) hθ.ne'
  simp only [claytonGen]
  rw [Real.rpow_neg (claytonCopula_mem_Ioc hθ hu hv).1.le, hC, Real.rpow_neg hu.1.le,
    Real.rpow_neg hv.1.le]
  field_simp
  ring

/-- `ψ` is injective on `(0, ∞)`, so `C(u, v)` is the only point of `(0, 1]` with
`ψ(c) = ψ(u) + ψ(v)`: the book's `ψ⁻¹(ψ(u) + ψ(v))` is `C(u, v)`. -/
theorem eq_claytonCopula_of_claytonGen (hθ : 0 < θ) {u v c : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) (hc : 0 < c)
    (h : claytonGen θ c = claytonGen θ u + claytonGen θ v) : c = claytonCopula θ (u, v) := by
  rw [← claytonGen_claytonCopula hθ hu hv] at h
  have h' : c ^ (-θ) = claytonCopula θ (u, v) ^ (-θ) := by
    simp only [claytonGen] at h
    field_simp at h
    linarith
  have hC := (claytonCopula_mem_Ioc hθ hu hv).1
  rw [← Real.rpow_rpow_inv hc.le (neg_ne_zero.2 hθ.ne'), h',
    Real.rpow_rpow_inv hC.le (neg_ne_zero.2 hθ.ne')]

theorem claytonCopula_zero_right (hθ : 0 < θ) (u : ℝ) : claytonCopula θ (u, 0) = 0 := by
  simp [claytonCopula, Real.zero_rpow hθ.ne', Real.zero_rpow (inv_ne_zero hθ.ne')]

theorem claytonCopula_zero_left (hθ : 0 < θ) (v : ℝ) : claytonCopula θ (0, v) = 0 := by
  rw [claytonCopula_comm, claytonCopula_zero_right hθ]

theorem claytonCopula_one_right (hθ : 0 < θ) {u : ℝ} (hu : 0 ≤ u) :
    claytonCopula θ (u, 1) = u := by
  simp only [claytonCopula, Real.one_rpow, mul_one, add_sub_cancel_left, div_one]
  exact Real.rpow_rpow_inv hu hθ.ne'

theorem claytonCopula_one_left (hθ : 0 < θ) {v : ℝ} (hv : 0 ≤ v) :
    claytonCopula θ (1, v) = v := by
  rw [claytonCopula_comm, claytonCopula_one_right hθ hv]

theorem claytonPartial_zero_right (hθ : 0 < θ) (u : ℝ) : claytonPartial θ (u, 0) = 0 := by
  have : (1 + θ⁻¹) ≠ 0 := by positivity
  simp [claytonPartial, Real.zero_rpow hθ.ne', Real.zero_rpow this]

/-- `0 ≤ C(u, v) ≤ u` on `[0, 1]²`. -/
theorem claytonCopula_mem_Icc_fst (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : claytonCopula θ (u, v) ∈ Icc 0 u := by
  have ha := rpow_mem_Icc hθ hu
  have hb := rpow_mem_Icc hθ hv
  have hD := denom_nonneg ha hb
  have hr0 : 0 ≤ u ^ θ * v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) :=
    div_nonneg (mul_nonneg ha.1 hb.1) hD
  have hra : u ^ θ * v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) ≤ u ^ θ := by
    rcases hD.eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact ha.1
    · rw [div_le_iff₀ h0]; nlinarith [mul_nonneg (mul_nonneg ha.1 ha.1) (sub_nonneg.2 hb.2)]
  refine ⟨Real.rpow_nonneg hr0 _, ?_⟩
  calc claytonCopula θ (u, v) ≤ (u ^ θ) ^ θ⁻¹ :=
        Real.rpow_le_rpow hr0 hra (inv_nonneg.2 hθ.le)
    _ = u := Real.rpow_rpow_inv hu.1 hθ.ne'

/-- `0 ≤ Ċ₁ ≤ 1` on `(0, 1] × [0, 1]`. -/
theorem claytonPartial_mem_Icc (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : claytonPartial θ (u, v) ∈ Icc (0 : ℝ) 1 := by
  have ha : 0 < u ^ θ := Real.rpow_pos_of_pos hu.1 θ
  have ha1 : u ^ θ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hθ.le
  have hb := rpow_mem_Icc hθ hv
  have hD := denom_pos ha hb.1 hb.2
  have hr0 : 0 ≤ v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) := div_nonneg hb.1 hD.le
  have hr1 : v ^ θ / (u ^ θ + v ^ θ - u ^ θ * v ^ θ) ≤ 1 := by
    rw [div_le_one hD]; nlinarith [hb.2]
  exact ⟨Real.rpow_nonneg hr0 _, Real.rpow_le_one hr0 hr1 (by positivity)⟩

theorem abs_claytonPartial_le_one (hθ : 0 < θ) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : |claytonPartial θ (u, v)| ≤ 1 := by
  have h := claytonPartial_mem_Icc hθ hu hv
  rw [abs_of_nonneg h.1]; exact h.2

/-- `Ċ₁(u, ·)` is nondecreasing on `[0, 1]`. -/
theorem claytonPartial_mono (hθ : 0 < θ) {u v₁ v₂ : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1) (hv : v₁ ≤ v₂) :
    claytonPartial θ (u, v₁) ≤ claytonPartial θ (u, v₂) := by
  have ha : 0 < u ^ θ := Real.rpow_pos_of_pos hu.1 θ
  have ha1 : u ^ θ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hθ.le
  have hb₁ := rpow_mem_Icc hθ hv₁
  have hb₂ := rpow_mem_Icc hθ hv₂
  have hb : v₁ ^ θ ≤ v₂ ^ θ := Real.rpow_le_rpow hv₁.1 hv hθ.le
  have hD₁ := denom_pos ha hb₁.1 hb₁.2
  have hD₂ := denom_pos ha hb₂.1 hb₂.2
  refine Real.rpow_le_rpow (div_nonneg hb₁.1 hD₁.le) ?_ (by positivity)
  rw [div_le_div_iff₀ hD₁ hD₂]
  nlinarith

/-- **The partial derivative in the first argument** (Problem 3.10.16): for `u ∈ (0, 1)` and
`v ∈ [0, 1]`, `∂C/∂u (u, v) = Ċ₁(u, v)`. -/
theorem hasDerivAt_claytonCopula_fst (hθ : 0 < θ) {s w : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => claytonCopula θ (s, w)) (claytonPartial θ (s, w)) s := by
  rcases hw.1.eq_or_lt with hw0 | hw0
  · subst hw0
    have h1 : (fun s => claytonCopula θ (s, 0)) = fun _ => 0 :=
      funext fun s => claytonCopula_zero_right hθ s
    rw [h1, claytonPartial_zero_right hθ]
    exact hasDerivAt_const _ _
  set c := w ^ (-θ) - 1 with hc
  have hc0 : 0 ≤ c := by
    rw [hc, Real.rpow_neg hw0.le, sub_nonneg]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hw0 θ) |>.2 (Real.rpow_le_one hw0.le hw.2 hθ.le)
  have hg : HasDerivAt (fun t => t ^ (-θ) + c) (-θ * s ^ (-θ - 1)) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).add_const c
  have hgpos : 0 < s ^ (-θ) + c := by
    have := Real.rpow_pos_of_pos hs.1 (-θ); linarith
  have hf := hg.rpow_const (p := -θ⁻¹) (Or.inl hgpos.ne')
  have heq : (fun t => claytonCopula θ (t, w)) =ᶠ[𝓝 s] fun t => (t ^ (-θ) + c) ^ (-θ⁻¹) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [claytonCopula_eq_rpow_neg hθ ⟨ht.1, ht.2.le⟩ ⟨hw0, hw.2⟩, hc]
    ring_nf
  refine (hf.congr_of_eventuallyEq heq).congr_deriv ?_
  have ha : 0 < s ^ θ := Real.rpow_pos_of_pos hs.1 θ
  have hb : 0 < w ^ θ := Real.rpow_pos_of_pos hw0 θ
  have hb1 : w ^ θ ≤ 1 := Real.rpow_le_one hw0.le hw.2 hθ.le
  have hD := denom_pos ha hb.le hb1
  have e1 : s ^ (-θ - 1) = (s ^ θ) ^ (-(1 + θ⁻¹)) := by
    rw [← Real.rpow_mul hs.1.le]
    congr 1
    field_simp
    ring
  have e2 : s ^ (-θ) + c = (s ^ θ + w ^ θ - s ^ θ * w ^ θ) / (s ^ θ * w ^ θ) := by
    rw [hc, Real.rpow_neg hs.1.le, Real.rpow_neg hw0.le]
    field_simp
    ring
  rw [e1, e2, show -θ⁻¹ - 1 = -(1 + θ⁻¹) by ring]
  simp only [claytonPartial]
  set a := s ^ θ
  set b := w ^ θ
  set D := a + b - a * b
  set p := 1 + θ⁻¹
  have e3 : b / D = (a * (D / (a * b)))⁻¹ := by field_simp
  rw [e3, Real.inv_rpow (by positivity), Real.mul_rpow ha.le (by positivity),
    Real.rpow_neg ha.le, Real.rpow_neg (by positivity)]
  have h1 : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha p).ne'
  have h2 : (D / (a * b)) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) p).ne'
  field_simp

/-- **The partial derivative in the second argument**: `∂C/∂v (u, v) = Ċ₁(v, u)` for
`u ∈ [0, 1]`, `v ∈ (0, 1)`, by symmetry. -/
theorem hasDerivAt_claytonCopula_snd (hθ : 0 < θ) {w s : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => claytonCopula θ (w, s)) (claytonPartial θ (s, w)) s := by
  have h : (fun s => claytonCopula θ (w, s)) = fun s => claytonCopula θ (s, w) :=
    funext fun s => claytonCopula_comm w s
  rw [h]
  exact hasDerivAt_claytonCopula_fst hθ hs hw

private theorem continuous_rpow_fst (hθ : 0 < θ) : Continuous fun z : ℝ × ℝ => z.1 ^ θ :=
  continuous_fst.rpow_const fun _ => Or.inr hθ.le

private theorem continuous_rpow_snd (hθ : 0 < θ) : Continuous fun z : ℝ × ℝ => z.2 ^ θ :=
  continuous_snd.rpow_const fun _ => Or.inr hθ.le

/-- **Continuity of `Ċ₁` on `(0, 1) × [0, 1]`** (Problem 3.10.16); in fact on `(0, 1] × [0, 1]`. -/
theorem continuousOn_claytonPartial_fst (hθ : 0 < θ) :
    ContinuousOn (claytonPartial θ) (Ioc 0 1 ×ˢ Icc 0 1) := by
  refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity)
  refine ((continuous_rpow_snd hθ).continuousOn).div ?_ fun z hz => ?_
  · exact (((continuous_rpow_fst hθ).add (continuous_rpow_snd hθ)).sub
      ((continuous_rpow_fst hθ).mul (continuous_rpow_snd hθ))).continuousOn
  · exact (denom_pos (Real.rpow_pos_of_pos hz.1.1 θ) (rpow_mem_Icc hθ hz.2).1
      (rpow_mem_Icc hθ hz.2).2).ne'

/-- **Continuity of `Ċ₂(u, v) = Ċ₁(v, u)` on `[0, 1] × (0, 1)`** (Problem 3.10.16). -/
theorem continuousOn_claytonPartial_snd (hθ : 0 < θ) :
    ContinuousOn (fun z : ℝ × ℝ => claytonPartial θ (z.2, z.1)) (Icc 0 1 ×ˢ Ioc 0 1) :=
  (continuousOn_claytonPartial_fst hθ).comp continuous_swap.continuousOn
    fun _ hz => ⟨hz.2, hz.1⟩

/-- `C` is continuous on `[0, 1]²`. At the corner `(0, 0)`, where the closed form has the
indeterminate value `0/0`, continuity follows from `0 ≤ C(u, v) ≤ u`. -/
theorem continuousOn_claytonCopula (hθ : 0 < θ) :
    ContinuousOn (claytonCopula θ) (Icc 0 1 ×ˢ Icc 0 1) := by
  intro z hz
  by_cases h0 : z.1 = 0 ∧ z.2 = 0
  · have hz0 : claytonCopula θ z = 0 := by
      rw [show z = (z.1, z.2) from rfl, h0.1, claytonCopula_zero_left hθ]
    rw [ContinuousWithinAt, hz0]
    have hfst : Tendsto (fun w : ℝ × ℝ => w.1) (𝓝[Icc 0 1 ×ˢ Icc 0 1] z) (𝓝 0) := by
      rw [← h0.1]; exact continuous_fst.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfst ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (claytonCopula_mem_Icc_fst hθ hw.1 hw.2).1
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (claytonCopula_mem_Icc_fst hθ hw.1 hw.2).2
  · have hD : z.1 ^ θ + z.2 ^ θ - z.1 ^ θ * z.2 ^ θ ≠ 0 := by
      have ha := rpow_mem_Icc hθ hz.1
      have hb := rpow_mem_Icc hθ hz.2
      rcases hz.1.1.eq_or_lt with h1 | h1
      · have h2 : 0 < z.2 := lt_of_le_of_ne hz.2.1 fun h => h0 ⟨h1.symm, h.symm⟩
        rw [← h1, Real.zero_rpow hθ.ne']
        have := Real.rpow_pos_of_pos h2 θ
        simp only [zero_add, zero_mul, sub_zero]
        exact this.ne'
      · exact (denom_pos (Real.rpow_pos_of_pos h1 θ) hb.1 hb.2).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.rpow_const ?_ (Or.inr (inv_nonneg.2 hθ.le))
    refine ContinuousAt.div ?_ ?_ hD
    · exact ((continuous_rpow_fst hθ).mul (continuous_rpow_snd hθ)).continuousAt
    · exact (((continuous_rpow_fst hθ).add (continuous_rpow_snd hθ)).sub
        ((continuous_rpow_fst hθ).mul (continuous_rpow_snd hθ))).continuousAt

/-- **The Clayton copula is a copula** (Nelsen (1999), Definition 2.2.2): `C(u, 0) = C(0, v) = 0`,
`C(u, 1) = u`, `C(1, v) = v` on `[0, 1]`, and every rectangle `[u₁, u₂] × [v₁, v₂] ⊆ [0, 1]²` has
nonnegative `C`-volume. The 2-increasing property follows from the monotonicity of `Ċ₁(u, ·)`. -/
theorem claytonCopula_isCopula (hθ : 0 < θ) :
    (∀ u, claytonCopula θ (u, 0) = 0) ∧ (∀ v, claytonCopula θ (0, v) = 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, claytonCopula θ (u, 1) = u) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, claytonCopula θ (1, v) = v) ∧
    ∀ u₁ u₂ v₁ v₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 → 0 ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ 1 →
      0 ≤ claytonCopula θ (u₂, v₂) - claytonCopula θ (u₁, v₂) - claytonCopula θ (u₂, v₁) +
        claytonCopula θ (u₁, v₁) := by
  refine ⟨claytonCopula_zero_right hθ, claytonCopula_zero_left hθ,
    fun u hu => claytonCopula_one_right hθ hu.1, fun v hv => claytonCopula_one_left hθ hv.1,
    fun u₁ u₂ v₁ v₂ hu₁ hu hu₂ hv₁ hv hv₂ => ?_⟩
  have hv₁' : v₁ ∈ Icc (0 : ℝ) 1 := ⟨hv₁, hv.trans hv₂⟩
  have hv₂' : v₂ ∈ Icc (0 : ℝ) 1 := ⟨hv₁.trans hv, hv₂⟩
  set f : ℝ → ℝ := fun s => claytonCopula θ (s, v₂) - claytonCopula θ (s, v₁) with hf
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (claytonPartial θ (s, v₂) - claytonPartial θ (s, v₁)) s := fun s hs =>
    (hasDerivAt_claytonCopula_fst hθ hs hv₂').sub (hasDerivAt_claytonCopula_fst hθ hs hv₁')
  have hcont : ContinuousOn f (Icc 0 1) := by
    have hC := continuousOn_claytonCopula hθ
    refine (hC.comp (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨hs, hv₂'⟩).sub
      (hC.comp (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨hs, hv₁'⟩)
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hderiv s hs).deriv, sub_nonneg]
      exact claytonPartial_mono hθ ⟨hs.1, hs.2.le⟩ hv₁' hv₂' hv
  have := hmono ⟨hu₁, hu.trans hu₂⟩ ⟨hu₁.trans hu, hu₂⟩ hu
  simp only [hf] at this
  linarith

/-! ### Lemma 3.10.30 for the Clayton copula -/

/-- The distribution function on `ℝ̄²` with uniform marginals on `[0, 1]` and Clayton copula:
`H(x, y) = C(F(x), F(y))`, `F = erealUnitCdf`. -/
noncomputable def claytonCdfEReal (θ : ℝ) : LInf (EReal × EReal) :=
  linfOfFun fun z => claytonCopula θ (erealUnitCdf z.1, erealUnitCdf z.2)

theorem claytonCdfEReal_apply (hθ : 0 < θ) (z : EReal × EReal) :
    claytonCdfEReal θ z = claytonCopula θ (erealUnitCdf z.1, erealUnitCdf z.2) := by
  refine linfOfFun_apply (M := 1) (fun w => ?_) z
  have h := claytonCopula_mem_Icc_fst hθ (erealUnitCdf_mem_Icc w.1) (erealUnitCdf_mem_Icc w.2)
  rw [abs_of_nonneg h.1]
  exact h.2.trans (erealUnitCdf_mem_Icc w.1).2

/-- **Problem 3.10.16 through Lemma 3.10.30**: for `θ > 0`, the copula map is Hadamard
differentiable at the distribution `H = C(F, F)` on `ℝ̄²` with Clayton copula `C` and uniform
marginals `F` on `[0, 1]`, tangentially to `copulaTangent F F`, with the derivative of
Lemma 3.10.30 built from `Ċ₁ = claytonPartial θ` and `Ċ₂(u, v) = Ċ₁(v, u)`. -/
theorem hadamardDiff_copulaMap_clayton (hθ : 0 < θ) :
    HadamardDiff copulaMap (copulaDomain EReal EReal) (claytonCdfEReal θ)
      (copulaTangent erealUnitCdf erealUnitCdf)
      (copulaDeriv erealUnitCdf erealUnitCdf (claytonPartial θ)
        (fun z => claytonPartial θ (z.2, z.1))) := by
  refine hadamardDiff_copulaMap (C := claytonCopula θ) (M := 1)
    (fun x => ?_) (fun y => ?_) continuous_erealUnitCdf continuous_erealUnitCdf
    erealUnitCdf_mem_Icc erealUnitCdf_mem_Icc ⟨?_, ?_, ?_⟩
    (fun x y => claytonCdfEReal_apply hθ (x, y)) (continuousOn_claytonCopula hθ)
    (fun s hs w hw => hasDerivAt_claytonCopula_fst hθ hs hw)
    (fun w hw s hs => hasDerivAt_claytonCopula_snd hθ hw hs)
    ((continuousOn_claytonPartial_fst hθ).mono fun _ hz => ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩)
    ((continuousOn_claytonPartial_snd hθ).mono fun _ hz => ⟨hz.1, ⟨hz.2.1, hz.2.2.le⟩⟩)
    (fun s hs w hw => abs_claytonPartial_le_one hθ ⟨hs.1, hs.2.le⟩ hw)
    (fun w hw s hs => abs_claytonPartial_le_one hθ ⟨hs.1, hs.2.le⟩ hw)
  · rw [claytonCdfEReal_apply hθ, erealUnitCdf_top,
      claytonCopula_one_right hθ (erealUnitCdf_mem_Icc x).1]
  · rw [claytonCdfEReal_apply hθ, erealUnitCdf_top,
      claytonCopula_one_left hθ (erealUnitCdf_mem_Icc y).1]
  · rw [claytonCdfEReal_apply hθ, erealUnitCdf_bot, claytonCopula_zero_left hθ]
  · rw [claytonCdfEReal_apply hθ, erealUnitCdf_bot, claytonCopula_zero_right hθ]
  · rw [claytonCdfEReal_apply hθ, erealUnitCdf_top, claytonCopula_one_right hθ zero_le_one]

/-- Non-vacuity of Problem 3.10.16 with `θ = 2`: `C(u, v) = (u^{−2} + v^{−2} − 1)^{−1/2}` is not
the independence copula (`C(1/2, 1/2) = 1/√7 ≠ 1/4`). -/
example : claytonCopula 2 (1 / 2, 1 / 2) ≠ 1 / 2 * (1 / 2) := by
  rw [claytonCopula_eq_rpow_neg two_pos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  intro h
  have h2 : ((1 / 2 : ℝ) ^ (-(2 : ℝ)) + (1 / 2 : ℝ) ^ (-(2 : ℝ)) - 1) = 7 := by
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [h2] at h
  have h7 : (7 : ℝ) ^ (-(2 : ℝ)⁻¹) = 1 / 4 := by rw [h]; norm_num
  have : ((7 : ℝ) ^ (-(2 : ℝ)⁻¹)) ^ (-(2 : ℝ)) = 7 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [h7, Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at this
  norm_num at this

end Clayton

end EmpiricalProcess
