/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Parametric

/-!
# Nets of bounded subsets of `ℝ^d`

A subset `A` of `ℝ^d` (here `Fin d → ℝ` with the sup metric, Mathlib's default) contained in
the box `[−R, R]^d` has, for every `ε > 0`, an `ε`-net of points of `A` with at most
`(2R/ε + 2)^d` elements; in particular at most `((2R + 2)/ε)^d` for `0 < ε ≤ 1`. The net picks
one point of `A` in each cell `∏ᵢ [kᵢε, (kᵢ + 1)ε)` that `A` meets. These are the covering
numbers used with Theorem 2.7.17 (van der Vaart and Wellner 2023, p. 246) for parameter sets
in a bounded box of `ℝ^d`. The hypothesis `R ≥ 0` matters only when `A` is empty.

Consequences: a class `{f_θ : θ ∈ A}` with `|f_θ − f_θ'| ≤ ‖θ − θ'‖_∞ F` is Glivenko–Cantelli
when `P F < ∞`, and has a finite `L₂(P)` bracketing integral, hence the Donsker ingredients of
Theorem 2.5.6, when `P F² < ∞`. A Lipschitz condition in the Euclidean norm with envelope `F`
gives this one with envelope `√d F`, since `‖·‖₂ ≤ √d ‖·‖_∞` (the constant is attained at
`θ − θ' = (1, …, 1)`); the sup-metric condition implies the Euclidean one with `F` unchanged.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Grid nets.** If `|xᵢ| ≤ R` for every `x ∈ A` and every coordinate, then for every
`ε > 0` the subtype `A` has an `ε`-net with at most `(2R/ε + 2)^d` points. -/
theorem exists_net_of_subset_box {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset A, (S.card : ℝ) ≤ (2 * R / ε + 2) ^ d ∧ ∀ t : A, ∃ s ∈ S, dist t s ≤ ε := by
  classical
  -- the cell index
  let c : A → Fin d → ℤ := fun x i => ⌊(x : Fin d → ℝ) i / ε⌋
  set lo : ℤ := ⌊-R / ε⌋
  set hi : ℤ := ⌊R / ε⌋
  set I : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc lo hi
  have hcI : ∀ x : A, c x ∈ I := by
    intro x
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
    · exact Int.floor_mono (div_le_div_of_nonneg_right (neg_le_of_abs_le (hA x x.2 i)) hε.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (le_of_abs_le (hA x x.2 i)) hε.le)
  -- the card of the index set
  have hIcard : (I.card : ℝ) ≤ (2 * R / ε + 2) ^ d := by
    rw [Fintype.card_piFinset_const, Int.card_Icc, Nat.cast_pow]
    by_cases hlh : lo ≤ hi
    · refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
      have h1 : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h1]
      push_cast
      have h2 : (hi : ℝ) ≤ R / ε := Int.floor_le _
      have h3 : -R / ε - 1 < (lo : ℝ) := by
        have := Int.lt_floor_add_one (-R / ε); linarith
      have h4 : -R / ε = -(R / ε) := neg_div ε R
      have h5 : 2 * R / ε = 2 * (R / ε) := mul_div_assoc 2 R ε
      rw [h4] at h3
      rw [h5]
      linarith
    · have : (hi + 1 - lo).toNat = 0 := by omega
      rw [this, Nat.cast_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · rw [zero_pow hd.ne']
        positivity
  -- representatives
  rcases isEmpty_or_nonempty A with hAe | ⟨⟨x₀⟩⟩
  · exact ⟨∅, by simp; positivity, fun t => isEmptyElim t⟩
  let rep : (Fin d → ℤ) → A := fun k => if h : ∃ x : A, c x = k then h.choose else x₀
  refine ⟨I.image rep, (Nat.cast_le.2 Finset.card_image_le).trans hIcard, fun t => ?_⟩
  have hex : ∃ x : A, c x = c t := ⟨t, rfl⟩
  refine ⟨rep (c t), Finset.mem_image_of_mem _ (hcI t), ?_⟩
  have hrep : c (rep (c t)) = c t := by
    simp only [rep]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff hε.le).2 fun i => ?_
  have hfl : ⌊(t : Fin d → ℝ) i / ε⌋ = ⌊(rep (c t) : Fin d → ℝ) i / ε⌋ :=
    (congrFun hrep i).symm
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  rw [Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h1
  exact h1.le

/-- **Polynomial nets for parameter sets in a box** (sup metric): for `0 < ε ≤ 1`, at most
`((2R + 2)/ε)^d` points. -/
theorem exists_net_of_subset_box_le {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset A, (S.card : ℝ) ≤ ((2 * R + 2) / ε) ^ d ∧ ∀ t : A, ∃ s ∈ S, dist t s ≤ ε := by
  obtain ⟨S, hS, hnet⟩ := exists_net_of_subset_box hR hA hε
  refine ⟨S, hS.trans (pow_le_pow_left₀ (by positivity) ?_ d), hnet⟩
  rw [add_div, mul_div_assoc]
  have : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  linarith [mul_div_assoc 2 R ε]

/-- A subset of a box in `ℝ^d` is totally bounded. -/
theorem totallyBounded_univ_of_subset_box {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) : TotallyBounded (univ : Set A) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨S, -, hnet⟩ := exists_net_of_subset_box hR hA (half_pos hε)
  refine ⟨S, S.finite_toSet, fun t _ => ?_⟩
  obtain ⟨s, hs, hts⟩ := hnet t
  exact mem_iUnion₂.2 ⟨s, hs, Metric.mem_ball.2 (hts.trans_lt (half_lt_self hε))⟩

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- **Glivenko–Cantelli for classes Lipschitz in a parameter in a box** (Theorems 2.7.17
and 2.4.1): for `A ⊆ [−R, R]^d`, `|f_θ − f_θ'| ≤ ‖θ − θ'‖_∞ F` with `P F < ∞`, measurable `f_θ`
and one integrable `f_{θ₀}`, there are measurable `Δₙ ≥ ‖ℙₙ − P‖_{f_θ : θ ∈ A}` with `Δₙ → 0`
almost surely. -/
theorem exists_measurable_majorant_tendsto_of_lipschitz_box {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {f : A → 𝒳 → ℝ} (hfm : ∀ θ, Measurable (f θ)) {θ₀ : A}
    (hfθ₀ : Integrable (f θ₀) (μ.map (X 0))) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : Integrable F (μ.map (X 0)))
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ g ∈ range f, ENNReal.ofReal |empDev (μ.map (X 0)) X n g ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
  exists_measurable_majorant_tendsto_of_lipschitz μ X hX hind hid hfm hfθ₀ hFm hF0 hF1 hlip
    (totallyBounded_univ_of_subset_box hR hA)

/-- **Donsker ingredients for classes Lipschitz in a parameter in a box** (Theorems
2.7.17 and 2.5.6): for `A ⊆ [−R, R]^d`, `|f_θ − f_θ'| ≤ ‖θ − θ'‖_∞ F` with `P F² < ∞`,
measurable `f_θ` and one square-integrable `f_{θ₀}`, the `L₂(P)` bracketing integral is finite
and asymptotic equicontinuity holds in the `L₂(P)` form. -/
theorem eventually_measure_empProc_le_of_lipschitz_box [IsProbabilityMeasure P]
    {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R)
    {f : A → 𝒳 → ℝ} (hfm : ∀ θ, Measurable (f θ)) {θ₀ : A} (hfθ₀ : MemLp (f θ₀) 2 P)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF2 : MemLp F 2 P)
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ∃ g ∈ range f, ∃ h ∈ range f,
        eLpNorm (g - h) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (g - h) y|} ≤ η :=
  eventually_measure_empProc_le_of_lipschitz hfm hfθ₀ hFm hF0 hF2 hlip (K := 2 * R + 2)
    (V := d) (by positivity) (fun _ hε hε1 => exists_net_of_subset_box_le hR hA hε hε1) hx hη

/-- The finite `L₂(P)` bracketing integral behind `eventually_measure_empProc_le_of_lipschitz_box`;
with `exists_finite_net_of_l2BracketingIntegral_ne_top` it gives total boundedness in `L₂(P)`. -/
theorem l2BracketingIntegral_ne_top_of_lipschitz_box {A : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R) {f : A → 𝒳 → ℝ} (hfm : ∀ θ, Measurable (f θ)) {θ₀ : A}
    (hfθ₀ : MemLp (f θ₀) 2 P) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF2 : MemLp F 2 P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) :
    l2BracketingIntegral P 1 (range f) ≠ ⊤ :=
  l2BracketingIntegral_ne_top_of_lipschitz hfm hfθ₀ hFm hF0 hF2 hlip (K := 2 * R + 2) (V := d)
    (by positivity) fun _ hε hε1 => exists_net_of_subset_box_le hR hA hε hε1

end EmpiricalProcess
