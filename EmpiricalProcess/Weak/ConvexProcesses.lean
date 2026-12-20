/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LocallyBounded
import EmpiricalProcess.Weak.Portmanteau
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Convex processes (§1.6.1)

van der Vaart and Wellner (2023), §1.6.1: Lemma 1.6.2 and Corollary 1.6.3 (pp. 42–43), and
Problems 1.6.1–1.6.6 (pp. 43–44).

## Main declarations

Deterministic facts on convex functions.

* `ConvexOn.mul_sub_le_of_le_thickening`: the inequality behind Problems 1.6.3 and 1.6.5. If
  `f` is convex on a convex set `U ⊇ C^ε` and `f ≤ M` on `C^ε = {x : d(x, C) < ε}`, then
  `ε (f(y) − f(x)) ≤ ‖y − x‖ (M − f(y))` for `x, y ∈ C`.
* `ConvexOn.abs_sub_le_of_le_thickening`: **Problem 1.6.3** in the general form
  `|f(x) − f(y)| ≤ ε⁻¹ (M − m) ‖x − y‖` when `m ≤ f` on `C`; `ConvexOn.abs_sub_le_of_abs_le`:
  the book's form, with constant `2 ε⁻¹ ‖f‖_{C^ε}`.
* `ConvexOn.bounds_of_le_thickening`: **Problem 1.6.5** (one function; the bounds depend only on
  `M`, `N`, `ε` and a bound `R` for `‖x − x₀‖` on `C`, hence are uniform over a class).
* `exists_finset_convexOn_le`: the finite-dimensional substitute for **Problem 1.6.4**: for an
  open `U` and a compact `K ⊆ U` there are `ε > 0` and a finite `V ⊆ U` such that every convex
  function on `U` is bounded above on `K^ε` by its maximum over `V`.
* `exists_bound_lipschitz_of_convexOn`: **Problem 1.6.6**, for a compact `K` inside an open
  convex set of a finite-dimensional space; `exists_bound_lipschitz_of_convexOn_thickening`:
  the book's form (bounded `C`, functions convex on `C^ε`).
* `bddAbove_abs_of_convexOn`: convex functions on open sets of finite-dimensional spaces are
  bounded on compacts.

Convex processes.

* `exists_limsup_not_bounded_lipschitz_le`: the probabilistic core (proof of Lemma 1.6.2 and
  hint of Problem 1.6.1): with probability close to one, the paths are uniformly bounded and
  uniformly Lipschitz on `K`.
* `tendsto_exists_abs_sub_of_convexOn`: **Corollary 1.6.3** in a normed space, under the
  boundedness condition of Problem 1.6.1; `tendsto_exists_abs_sub_of_convexOn_finiteDim`:
  **Corollary 1.6.3** (`ℝ^k`, or any finite-dimensional space).
* `tendstoUniformlyOn_of_convexOn`: **Problem 1.6.2**.
* `asymptoticallyTight_toLInfOn_of_convexOn`, `exists_weakConv_toLInfOn_of_convexOn`:
  **Problem 1.6.1**, in a normed space.
* `exists_weakConv_toLInfOn_of_convexOn_finiteDim`: **Lemma 1.6.2** in `ℓ^∞(K)`;
  `exists_weakConv_linfLoc_of_convexOn`: **Lemma 1.6.2** in `ℓ^∞(K₁, K₂, …)`.

## Conventions and deviations (the library's own)

* A process is a map `X α : Ω α → E → ℝ` whose paths are convex on a convex set `U` (the book's
  `C`). Its restriction to `K` is the element `toLInfOn K (X α ω) _` of `ℓ^∞(K)`; boundedness on
  `K` is a hypothesis in a general normed space and is derived in finite dimension (convex
  functions on open sets of finite-dimensional spaces are continuous).
* "Converges marginally in distribution" is weak convergence of every vector
  `(Xα(t₁), …, Xα(t_k))` in `EuclideanSpace ℝ (Fin k)` to a probability measure `Lm k c`.
  "Converges in probability to `μ(t)`" is `P*(|Xα(t) − μ(t)| > γ) → 0` with outer probabilities
  (the book's `μ` is written `m` here). Nets are indexed by filters.
* In the normed-space results the book's hypothesis that `sup_{t ∈ C} Xα(t)` is bounded in
  probability (Problem 1.6.1) is weakened to the supremum over `K^ε` for one `ε > 0` with
  `K^ε ⊆ U`; the lower bound at a point `t₀ ∈ K` is derived from the marginals.
* Problem 1.6.4 is not proved in the book's form (the constant `3^k` via Problem 2.7.9). Lemma
  1.6.2 and Corollary 1.6.3 use instead an upper bound by the maximum over a finite set `V`
  (from simplices around the points of a compact neighbourhood of `K`) and the lower bound of
  Problem 1.6.5, as in the hint of Problem 1.6.1. Problem 1.6.6 is proved for a compact `K` in
  place of the closure of a bounded convex set `C` (for `C ⊆ ℝ^k` bounded, `K = cl C`
  satisfies `K ⊆ C^ε`, so the book's statement is the case `U = C^ε`); the hint's continuity of
  `x ↦ sup_f f(x)` is replaced by the finite set `V`.
* Corollary 1.6.3 is proved directly (bounds and Lipschitz constants with high probability, then
  a finite net of `K`), not as the degenerate case of Lemma 1.6.2; the limit `m` is shown to be
  Lipschitz on `K` along the way. Problem 1.6.2 is derived from it with one-point probability
  spaces, and an `example` at the end of the file instantiates it (non-vacuity).
* Lemma 1.6.2 in `ℓ^∞(K₁, K₂, …)` is derived from the `ℓ^∞(Kₙ)` statements through the
  library's Theorem 1.6.1 (`exists_weakConv_linfLoc_of_marginals`).

## Not formalized

* Problem 1.6.4 in the book's form: the bound `‖f‖_D ≤ 3^k ‖f‖_{D₀}` for a finite `D₀ ⊂ D^ε`,
  with the lower bound obtained coordinatewise through Problem 2.7.9.
* The book's form of Problem 1.6.1 with `sup_{t ∈ C} Xα(t)` bounded in probability is covered
  only through the weaker hypothesis on `K^ε`; boundedness of the paths on `K` is assumed in a
  general normed space.
* Identification of the limit in Lemma 1.6.2 beyond the marginals (the limit's marginals are the
  given limits by `exists_weakConv_of_asymptoticallyTight`, not restated here).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Deterministic facts: Problems 1.6.3–1.6.6 -/

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U C : Set E} {f : E → ℝ}
  {ε M : ℝ}

/-- **The basic inequality** behind Problems 1.6.3 and 1.6.5 (pp. 43–44): if `f` is convex on a
convex set `U` containing `C^ε = {x : d(x, C) < ε}` and `f ≤ M` on `C^ε`, then
`ε (f(y) − f(x)) ≤ ‖y − x‖ (M − f(y))` for all `x, y ∈ C`. The book's hint writes `y` as a
convex combination of `x` and `z = y + η (y − x)/‖y − x‖ ∈ C^ε` for `η < ε`; the limit `η ↑ ε`
gives the constant `ε`. -/
theorem ConvexOn.mul_sub_le_of_le_thickening (hf : ConvexOn ℝ U f) (hε : 0 < ε)
    (hCU : thickening ε C ⊆ U) (hM : ∀ z ∈ thickening ε C, f z ≤ M) {x y : E} (hx : x ∈ C)
    (hy : y ∈ C) : ε * (f y - f x) ≤ ‖y - x‖ * (M - f y) := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  set d := ‖y - x‖ with hd_def
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key : ∀ η, 0 < η → η < ε → η * (f y - f x) ≤ d * (M - f y) := by
    intro η hη hηε
    set z := y + (η / d) • (y - x) with hz_def
    have hz : z ∈ thickening ε C := by
      refine mem_thickening_iff.2 ⟨y, hy, ?_⟩
      rw [dist_eq_norm, hz_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hη hd), div_mul_cancel₀ _ hd.ne']
      exact hηε
    have hxU : x ∈ U := hCU (self_subset_thickening hε C hx)
    have hzU : z ∈ U := hCU hz
    have hηd : 0 < η + d := by positivity
    have hbc : d / (η + d) * (η / d) = η / (η + d) := by field_simp
    have hab : η / (η + d) + d / (η + d) = 1 := by field_simp
    have hcomb : (η / (η + d)) • x + (d / (η + d)) • z = y := by
      calc (η / (η + d)) • x + (d / (η + d)) • z
          = (η / (η + d)) • x + (d / (η + d)) • y + (d / (η + d) * (η / d)) • (y - x) := by
            rw [hz_def, smul_add, smul_smul]; abel
        _ = (η / (η + d) + d / (η + d)) • y := by rw [hbc, smul_sub, add_smul]; abel
        _ = y := by rw [hab, one_smul]
    have hconv := hf.2 hxU hzU (by positivity) (by positivity) hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hfz := hM z hz
    have h1 : f y ≤ η / (η + d) * f x + d / (η + d) * M :=
      hconv.trans (by gcongr)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hηd] at h1
    nlinarith
  have ht : Tendsto (fun η => η * (f y - f x)) (𝓝[<] ε) (𝓝 (ε * (f y - f x))) :=
    ((continuous_id.mul continuous_const).tendsto ε).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hε] with η hη using key η hη.1 hη.2

/-- **Problem 1.6.3** (p. 43), general form: if `f` is convex on a convex set `U ⊇ C^ε`,
`f ≤ M` on `C^ε` and `m ≤ f` on `C`, then `|f(x) − f(y)| ≤ ε⁻¹ (M − m) ‖x − y‖` on `C`. -/
theorem ConvexOn.abs_sub_le_of_le_thickening (hf : ConvexOn ℝ U f) (hε : 0 < ε)
    (hCU : thickening ε C ⊆ U) (hM : ∀ z ∈ thickening ε C, f z ≤ M) {m : ℝ}
    (hm : ∀ x ∈ C, m ≤ f x) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f x - f y| ≤ (M - m) / ε * ‖x - y‖ := by
  have h1 := ConvexOn.mul_sub_le_of_le_thickening hf hε hCU hM hx hy
  have h2 := ConvexOn.mul_sub_le_of_le_thickening hf hε hCU hM hy hx
  have hmx := hm x hx
  have hmy := hm y hy
  rw [norm_sub_rev] at h1
  rw [abs_le, div_mul_eq_mul_div, le_div_iff₀ hε, neg_le, neg_sub, le_div_iff₀ hε]
  have hn := norm_nonneg (x - y)
  constructor <;> nlinarith

/-- **Problem 1.6.3** (p. 43): a convex function `f` on a convex set `U ⊇ C^ε` with `|f| ≤ B` on
`C^ε` satisfies `|f(x) − f(y)| ≤ 2 ε⁻¹ B ‖x − y‖` on `C` (the book: `B = ‖f‖_{C^ε}`). -/
theorem ConvexOn.abs_sub_le_of_abs_le (hf : ConvexOn ℝ U f) (hε : 0 < ε)
    (hCU : thickening ε C ⊆ U) {B : ℝ} (hB : ∀ z ∈ thickening ε C, |f z| ≤ B) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : |f x - f y| ≤ 2 * B / ε * ‖x - y‖ := by
  have := ConvexOn.abs_sub_le_of_le_thickening hf hε hCU
    (fun z hz => (le_abs_self _).trans (hB z hz))
    (m := -B) (fun z hz => neg_le_of_abs_le (hB z (self_subset_thickening hε C hz))) hx hy
  rwa [sub_neg_eq_add, ← two_mul] at this

/-- **Problem 1.6.5** (p. 44), for one function: let `f` be convex on a convex set `U ⊇ C^ε`
with `f ≤ M` on `C^ε`, let `x₀ ∈ C` with `N ≤ f(x₀)`, and let `‖x − x₀‖ ≤ R` on `C`. Then on
`C`, `m ≤ f ≤ M` with `m = N − R (M − N)/ε`, and `f` is Lipschitz with constant
`ε⁻¹ (M − m)`. The constants depend only on `M, N, R, ε`, so they are uniform over a class of
such functions (the book's statement; its constant `η⁻¹ (M − N)(1 + diam(C) η⁻¹)` for `η < ε`
is the same up to `η ↑ ε`). -/
theorem ConvexOn.bounds_of_le_thickening (hf : ConvexOn ℝ U f) (hε : 0 < ε)
    (hCU : thickening ε C ⊆ U) (hM : ∀ z ∈ thickening ε C, f z ≤ M) {x₀ : E} (hx₀ : x₀ ∈ C)
    {N R : ℝ} (hN : N ≤ f x₀) (hR : ∀ x ∈ C, ‖x - x₀‖ ≤ R) :
    (∀ x ∈ C, N - R * (M - N) / ε ≤ f x ∧ f x ≤ M) ∧
      ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ (M - (N - R * (M - N) / ε)) / ε * ‖x - y‖ := by
  have hlow : ∀ x ∈ C, N - R * (M - N) / ε ≤ f x := by
    intro x hx
    have h := ConvexOn.mul_sub_le_of_le_thickening hf hε hCU hM hx hx₀
    have hMx₀ := hM x₀ (self_subset_thickening hε C hx₀)
    have hRx := hR x hx
    rw [norm_sub_rev] at hRx
    rw [sub_le_comm, le_div_iff₀ hε]
    have hn := norm_nonneg (x₀ - x)
    nlinarith
  exact ⟨fun x hx => ⟨hlow x hx, hM x (self_subset_thickening hε C hx)⟩,
    fun x hx y hy => ConvexOn.abs_sub_le_of_le_thickening hf hε hCU hM hlow hx hy⟩

/-- **Upper bounds by a finite set** (the library's finite-dimensional substitute for
Problem 1.6.4, p. 43): for an open set `U` of a finite-dimensional space and a compact `K ⊆ U`
there are `ε > 0` and a finite set `V ⊆ U` with `K^ε ⊆ U` such that every convex function on
`U` is bounded above at each point of `K^ε` by its value at some point of `V`. The proof covers
a compact neighbourhood of `K` by the interiors of finitely many simplices inside `U`. -/
theorem exists_finset_convexOn_le [FiniteDimensional ℝ E] (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ thickening ε K ⊆ U ∧ ∃ V : Finset E, (V : Set E) ⊆ U ∧
      ∀ f : E → ℝ, ConvexOn ℝ U f → ∀ z ∈ thickening ε K, ∃ v ∈ V, f z ≤ f v := by
  classical
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  set K₁ := cthickening ε K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hb : ∀ x : K₁, ∃ b : AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E,
      (x : E) ∈ interior (convexHull ℝ (range b)) ∧ convexHull ℝ (range b) ⊆ U :=
    fun x => exists_mem_interior_convexHull_affineBasis (hU.mem_nhds (hsub x.2))
  choose b hbx hbU using hb
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun x : K₁ => interior (convexHull ℝ (range (b x))))
    (fun _ => isOpen_interior) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hbx ⟨x, hx⟩⟩
  refine ⟨ε, hε, (thickening_subset_cthickening ε K).trans hsub,
    t.biUnion fun x => Finset.univ.image (b x), ?_, fun f hf z hz => ?_⟩
  · intro v hv
    simp only [Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, image_univ, mem_iUnion]
      at hv
    obtain ⟨x, -, hvx⟩ := hv
    exact hbU x (subset_convexHull ℝ _ hvx)
  · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht (thickening_subset_cthickening ε K hz))
    obtain ⟨v, hv, hfv⟩ := hf.exists_ge_of_mem_convexHull
      ((subset_convexHull ℝ _).trans (hbU x)) (interior_subset hzx)
    obtain ⟨j, rfl⟩ := hv
    refine ⟨b x j, ?_, hfv⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨x, hxt, j, rfl⟩

end Deterministic

/-! ### The probabilistic core -/

section Core

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U K : Set E}
  {X : ∀ i, Ω i → E → ℝ}

/-- `limsup (u + v) ≤ η` from `limsup u ≤ η/2` and `limsup v ≤ η/2`. -/
theorem limsup_measure_union_le_of_half {A B : ∀ i, Set (Ω i)} {η : ℝ} (hη : 0 < η)
    (hA : limsup (fun i => μ i (A i)) l ≤ ENNReal.ofReal (η / 2))
    (hB : limsup (fun i => μ i (B i)) l ≤ ENNReal.ofReal (η / 2)) :
    limsup (fun i => μ i (A i ∪ B i)) l ≤ ENNReal.ofReal η := by
  calc limsup (fun i => μ i (A i ∪ B i)) l
      ≤ limsup (fun i => μ i (A i) + μ i (B i)) l :=
        limsup_mono_ennreal fun i => measure_union_le _ _
    _ ≤ limsup (fun i => μ i (A i)) l + limsup (fun i => μ i (B i)) l :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hA hB
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Bounded and Lipschitz with high probability** (the core of the proofs of Lemma 1.6.2 and
Corollary 1.6.3, p. 42, and of the hint of Problem 1.6.1, p. 43): let the paths of `Xα` be
convex on a convex set `U ⊇ K^ε`, let `sup_{K^ε} Xα` be bounded above in probability and
`Xα(t₀)` bounded below in probability for some `t₀ ∈ K`, and let `‖t − t₀‖ ≤ R` on `K`. Then for
every `η > 0` there are `B` and `L ≥ 0` such that, outside an event of asymptotic outer
probability at most `η`, the path is bounded by `B` and `L`-Lipschitz on `K`. -/
theorem exists_limsup_not_bounded_lipschitz_le (hX : ∀ i ω, ConvexOn ℝ U (X i ω)) {ε : ℝ}
    (hε : 0 < ε) (hKU : thickening ε K ⊆ U) {t₀ : E} (ht₀ : t₀ ∈ K) {R : ℝ}
    (hR : ∀ t ∈ K, ‖t - t₀‖ ≤ R)
    (hup : ∀ η : ℝ, 0 < η → ∃ M : ℝ,
      limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, M < X i ω z}) l ≤ ENNReal.ofReal η)
    (hlow : ∀ η : ℝ, 0 < η → ∃ N : ℝ,
      limsup (fun i => μ i {ω | X i ω t₀ < N}) l ≤ ENNReal.ofReal η)
    {η : ℝ} (hη : 0 < η) :
    ∃ B L : ℝ, 0 ≤ L ∧ limsup (fun i => μ i {ω | ¬ ((∀ t ∈ K, |X i ω t| ≤ B) ∧
      ∀ s ∈ K, ∀ t ∈ K, |X i ω s - X i ω t| ≤ L * ‖s - t‖)}) l ≤ ENNReal.ofReal η := by
  obtain ⟨M, hM⟩ := hup (η / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hlow (η / 2) (by positivity)
  set N := min N₀ M
  set m := N - R * (M - N) / ε
  have hR0 : 0 ≤ R := by simpa using hR t₀ ht₀
  have hmN : m ≤ N := by
    have : 0 ≤ R * (M - N) / ε := div_nonneg (mul_nonneg hR0 (sub_nonneg.2 (min_le_right _ _)))
      hε.le
    linarith
  refine ⟨|M| + |m|, (M - m) / ε, div_nonneg (by linarith [min_le_right N₀ M]) hε.le, ?_⟩
  refine (limsup_mono_ennreal fun i => measure_mono ?_).trans
    (limsup_measure_union_le_of_half (μ := μ) hη hM hN₀)
  intro ω hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨hup', hlow'⟩ := hcon
  obtain ⟨hb, hlip⟩ := ConvexOn.bounds_of_le_thickening (hX i ω) hε hKU hup' ht₀
    (le_trans (min_le_left _ _) hlow') hR
  apply hω
  refine ⟨fun t ht => ?_, hlip⟩
  obtain ⟨h1, h2⟩ := hb t ht
  rw [abs_le]
  constructor <;> cases abs_cases M <;> cases abs_cases m <;> linarith

end Core

/-! ### Corollary 1.6.3 and Problem 1.6.2 -/

section Corollary

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U K : Set E}
  {X : ∀ i, Ω i → E → ℝ}

omit [∀ i, MeasurableSpace (Ω i)] in
/-- A net of `[0, ∞]`-valued numbers whose `limsup` is at most every `η > 0` tends to zero. -/
theorem tendsto_zero_of_forall_limsup_le_ofReal {u : ι → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → limsup u l ≤ ENNReal.ofReal η) : Tendsto u l (𝓝 0) := by
  refine tendsto_of_le_liminf_of_limsup_le bot_le ?_
  by_contra hlt
  obtain ⟨r, -, h0r, hrl⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  exact (h r (ENNReal.ofReal_pos.1 h0r)).not_gt hrl

/-- A set of outer probability less than one misses some point. -/
theorem exists_notMem_of_measure_lt_one {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {A : Set Ω'} (hA : ν A < 1) : ∃ ω, ω ∉ A := by
  by_contra h
  simp only [not_exists, not_not] at h
  rw [eq_univ_of_forall h, measure_univ] at hA
  exact lt_irrefl _ hA

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **Corollary 1.6.3 in a normed space** (p. 43; the in-probability counterpart of
Problem 1.6.1): let the paths of `Xα` be convex on a convex set `U ⊇ K^ε` for a compact `K` and
`ε > 0`, let `sup_{K^ε} Xα` be bounded above in probability, and let `Xα(t) → m(t)` in outer
probability for every `t ∈ K`. Then `sup_{t ∈ K} |Xα(t) − m(t)| → 0` in outer probability. -/
theorem tendsto_exists_abs_sub_of_convexOn (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hKU : thickening ε K ⊆ U)
    (hup : ∀ η : ℝ, 0 < η → ∃ M : ℝ,
      limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, M < X i ω z}) l ≤ ENNReal.ofReal η)
    (m : E → ℝ) (hm : ∀ t ∈ K, ∀ γ : ℝ, 0 < γ →
      Tendsto (fun i => μ i {ω | γ < |X i ω t - m t|}) l (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun i => μ i {ω | ∃ t ∈ K, γ < |X i ω t - m t|}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rcases K.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ K, ‖t - t₀‖ ≤ R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall t₀
    exact ⟨R, fun t ht => by simpa [dist_eq_norm] using hR ht⟩
  have hlow : ∀ η : ℝ, 0 < η → ∃ N : ℝ,
      limsup (fun i => μ i {ω | X i ω t₀ < N}) l ≤ ENNReal.ofReal η := by
    intro η hη
    refine ⟨m t₀ - 1, ?_⟩
    calc _ ≤ limsup (fun i => μ i {ω | 1 < |X i ω t₀ - m t₀|}) l :=
          limsup_mono_ennreal fun i => measure_mono fun ω hω => by
            change X i ω t₀ < m t₀ - 1 at hω
            change 1 < |X i ω t₀ - m t₀|
            rw [abs_sub_comm]
            exact lt_abs.2 (Or.inl (by linarith))
      _ = 0 := (hm t₀ ht₀ 1 one_pos).limsup_eq
      _ ≤ _ := by simp
  have core := fun η (hη : 0 < η) =>
    exists_limsup_not_bounded_lipschitz_le hX hε hKU ht₀ hR hup hlow hη
  -- the limit `m` is Lipschitz on `K`
  obtain ⟨B', L', hL', hcore'⟩ := core (1 / 4) (by norm_num)
  have hmL : ∀ s ∈ K, ∀ t ∈ K, |m s - m t| ≤ L' * ‖s - t‖ := by
    intro s hs t ht
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    have e1 := eventually_lt_of_limsup_lt (hcore'.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (show (1 / 4 : ℝ) < 1 / 2 by norm_num)))
    have e2 := (hm s hs (ζ / 2) (by positivity)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 (show (0 : ℝ) < 1 / 4 by norm_num)))
    have e3 := (hm t ht (ζ / 2) (by positivity)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 (show (0 : ℝ) < 1 / 4 by norm_num)))
    obtain ⟨i, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    obtain ⟨ω, hω⟩ := exists_notMem_of_measure_lt_one (ν := μ i)
      (A := {ω | ¬ ((∀ t ∈ K, |X i ω t| ≤ B') ∧
        ∀ s ∈ K, ∀ t ∈ K, |X i ω s - X i ω t| ≤ L' * ‖s - t‖)} ∪
        {ω | ζ / 2 < |X i ω s - m s|} ∪ {ω | ζ / 2 < |X i ω t - m t|}) (by
      calc _ ≤ _ := measure_union_le _ _
        _ ≤ _ := add_le_add_left (measure_union_le _ _) _
        _ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2) h3
        _ = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hω
    obtain ⟨⟨⟨-, hlip⟩, hs'⟩, ht'⟩ := hω
    have := hlip s hs t ht
    rw [abs_le] at hs' ht' this ⊢
    constructor <;> linarith
  refine tendsto_zero_of_forall_limsup_le_ofReal fun η hη => ?_
  obtain ⟨B, L, hL, hcore⟩ := core η hη
  set δ := γ / (3 * (L + L' + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLδ : (L + L') * δ ≤ γ / 3 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T, hTK, hTf, hcov⟩ := hK.finite_cover_balls hδ0
  calc limsup (fun i => μ i {ω | ∃ t ∈ K, γ < |X i ω t - m t|}) l
      ≤ limsup (fun i => μ i {ω | ¬ ((∀ t ∈ K, |X i ω t| ≤ B) ∧
          ∀ s ∈ K, ∀ t ∈ K, |X i ω s - X i ω t| ≤ L * ‖s - t‖)} +
          ∑ n ∈ hTf.toFinset, μ i {ω | γ / 3 < |X i ω n - m n|}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono ?_).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
        intro ω hω
        obtain ⟨t, ht, hγt⟩ := hω
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_not, not_exists, not_lt,
          Finite.mem_toFinset] at hcon
        obtain ⟨⟨-, hlip⟩, hnet⟩ := hcon
        obtain ⟨n, hn, htn⟩ := mem_iUnion₂.1 (hcov ht)
        have hd : ‖t - n‖ < δ := by rw [← dist_eq_norm]; exact htn
        have h1 := hlip t ht n (hTK hn)
        have h2 := hnet n hn
        have h3 := hmL n (hTK hn) t ht
        rw [norm_sub_rev] at h3
        have h4 : L * ‖t - n‖ + L' * ‖t - n‖ ≤ γ / 3 := by
          have := mul_le_mul_of_nonneg_left hd.le (show 0 ≤ L + L' by linarith)
          nlinarith
        have : |X i ω t - m t| < γ := by
          rw [abs_le] at h1 h2 h3
          rw [abs_lt]
          constructor <;> nlinarith
        linarith
    _ ≤ limsup (fun i => μ i {ω | ¬ ((∀ t ∈ K, |X i ω t| ≤ B) ∧
          ∀ s ∈ K, ∀ t ∈ K, |X i ω s - X i ω t| ≤ L * ‖s - t‖)}) l +
        limsup (fun i => ∑ n ∈ hTf.toFinset, μ i {ω | γ / 3 < |X i ω n - m n|}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal η + 0 := by
        refine add_le_add hcore (le_of_eq ?_)
        have := tendsto_finsetSum hTf.toFinset fun n hn =>
          hm n (hTK (hTf.mem_toFinset.1 hn)) (γ / 3) (by positivity)
        rw [Finset.sum_const_zero] at this
        exact this.limsup_eq
    _ = ENNReal.ofReal η := add_zero _

/-- **Corollary 1.6.3** (p. 43): let `Xα` be a net of processes indexed by an open convex set `U`
of a finite-dimensional space (the book: `C ⊆ ℝ^k`) with convex paths. If `Xα(t) → m(t)` in
outer probability for every `t ∈ U`, then `sup_{t ∈ K} |Xα(t) − m(t)| → 0` in outer probability
for every compact `K ⊆ U`. -/
theorem tendsto_exists_abs_sub_of_convexOn_finiteDim [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hX : ∀ i ω, ConvexOn ℝ U (X i ω)) (m : E → ℝ)
    (hm : ∀ t ∈ U, ∀ γ : ℝ, 0 < γ → Tendsto (fun i => μ i {ω | γ < |X i ω t - m t|}) l (𝓝 0))
    (hK : IsCompact K) (hKU : K ⊆ U) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun i => μ i {ω | ∃ t ∈ K, γ < |X i ω t - m t|}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨ε, hε, hKεU, V, hVU, hV⟩ := exists_finset_convexOn_le hU hK hKU
  refine tendsto_exists_abs_sub_of_convexOn hX hK hε hKεU (fun η hη => ?_) m
    (fun t ht => hm t (hKU ht)) hγ
  refine ⟨∑ v ∈ V, |m v| + 1, ?_⟩
  calc limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, ∑ v ∈ V, |m v| + 1 < X i ω z}) l
      ≤ limsup (fun i => ∑ v ∈ V, μ i {ω | 1 < |X i ω v - m v|}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
        rintro ω ⟨z, hz, hMz⟩
        obtain ⟨v, hv, hzv⟩ := hV (X i ω) (hX i ω) z hz
        refine mem_iUnion₂.2 ⟨v, hv, ?_⟩
        by_contra hcon
        simp only [mem_ofPred_eq, not_lt, abs_le] at hcon
        have h1 := Finset.single_le_sum (f := fun v => |m v|) (fun v _ => abs_nonneg _) hv
        have h2 := le_abs_self (m v)
        linarith [hcon.2]
    _ = 0 := by
        have := tendsto_finsetSum V fun v hv => hm v (hVU hv) 1 one_pos
        rw [Finset.sum_const_zero] at this
        exact this.limsup_eq
    _ ≤ _ := by simp

end Corollary

/-- **Problem 1.6.2** (p. 43): if convex functions `x_α` on an open convex subset `U` of a
finite-dimensional space (the book: `C ⊆ ℝ^k`) converge pointwise on `U` to a finite limit `m`,
then they converge uniformly on every compact `K ⊆ U` (Rockafellar (1970), Theorem 10.8). As
the book's hint says, this is Corollary 1.6.3 for degenerate processes (one-point probability
spaces). -/
theorem tendstoUniformlyOn_of_convexOn {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {l : Filter ι} {U K : Set E} {x : ι → E → ℝ} (hU : IsOpen U)
    (hx : ∀ i, ConvexOn ℝ U (x i)) (m : E → ℝ)
    (hm : ∀ t ∈ U, Tendsto (fun i => x i t) l (𝓝 (m t))) (hK : IsCompact K) (hKU : K ⊆ U) :
    TendstoUniformlyOn x m l K := by
  have hd0 : ∀ (P : Prop), ¬P → (Measure.dirac () : Measure Unit) {_ω | P} = 0 := by
    intro P hP; simp [hP]
  have hd1 : ∀ (P : Prop), P → (Measure.dirac () : Measure Unit) {_ω | P} = 1 := by
    intro P hP; simp [hP]
  have hm' : ∀ t ∈ U, ∀ γ : ℝ, 0 < γ → Tendsto (fun i => (Measure.dirac () : Measure Unit)
      {_ω | γ < |x i t - m t|}) l (𝓝 0) := by
    intro t ht γ hγ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 (hm t ht) γ hγ] with i hi
    rw [hd0 _ (not_lt.2 ?_)]
    rw [← Real.dist_eq]; exact hi.le
  rw [Metric.tendstoUniformlyOn_iff]
  intro γ hγ
  have h := tendsto_exists_abs_sub_of_convexOn_finiteDim (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (X := fun i _ => x i) hU (fun i _ => hx i) m hm' hK hKU
    (half_pos hγ)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi t ht
  by_cases hP : ∃ t ∈ K, γ / 2 < |x i t - m t|
  · rw [hd1 _ hP] at hi
    exact absurd hi (lt_irrefl _)
  · simp only [not_exists, not_and, not_lt] at hP
    rw [dist_comm, Real.dist_eq]
    linarith [hP t ht]

/-! ### Problem 1.6.6 -/

section Problem166

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E}

/-- **Problem 1.6.6** (p. 44), for a compact set: let `K` be compact inside an open set `U` of a
finite-dimensional space and `F` a class of convex functions on `U` that is bounded above at
every point of `U` and bounded below at some `x₀ ∈ K`. Then `F` is uniformly bounded and
uniformly Lipschitz on `K`. -/
theorem exists_bound_lipschitz_of_convexOn (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : Set (E → ℝ)} (hF : ∀ f ∈ F, ConvexOn ℝ U f)
    (hup : ∀ x ∈ U, BddAbove ((fun f : E → ℝ => f x) '' F)) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hlow : BddBelow ((fun f : E → ℝ => f x₀) '' F)) :
    ∃ B L : ℝ, ∀ f ∈ F, (∀ x ∈ K, |f x| ≤ B) ∧ ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * ‖x - y‖ := by
  classical
  obtain ⟨ε, hε, hKεU, V, hVU, hV⟩ := exists_finset_convexOn_le hU hK hKU
  have hMv : ∀ v ∈ V, ∃ M : ℝ, ∀ f ∈ F, f v ≤ M := fun v hv => by
    obtain ⟨M, hM⟩ := hup v (hVU hv)
    exact ⟨M, fun f hf => hM ⟨f, hf, rfl⟩⟩
  choose! Mv hMv using hMv
  set M := ∑ v ∈ V, |Mv v|
  obtain ⟨N, hN⟩ := hlow
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  set m := N - R * (M - N) / ε
  refine ⟨|M| + |m|, (M - m) / ε, fun f hf => ?_⟩
  have hfM : ∀ z ∈ thickening ε K, f z ≤ M := fun z hz => by
    obtain ⟨v, hv, hzv⟩ := hV f (hF f hf) z hz
    have h1 := hMv v hv f hf
    have h2 := Finset.single_le_sum (f := fun v => |Mv v|) (fun v _ => abs_nonneg _) hv
    have h3 := le_abs_self (Mv v)
    linarith
  obtain ⟨hb, hlip⟩ := ConvexOn.bounds_of_le_thickening (hF f hf) hε hKεU hfM hx₀
    (hN ⟨f, hf, rfl⟩) (fun x hx => by simpa [dist_eq_norm] using hR hx)
  refine ⟨fun x hx => ?_, hlip⟩
  obtain ⟨h1, h2⟩ := hb x hx
  rw [abs_le]
  constructor <;> cases abs_cases M <;> cases abs_cases m <;> linarith

/-- **Problem 1.6.6** (p. 44), the book's form: for a bounded set `C ⊆ E` (finite-dimensional),
`ε > 0` and a class `F` of convex functions on `C^ε` that is bounded above at every point of
`C^ε` and bounded below at some `x₀ ∈ C`, the class is uniformly bounded and uniformly
Lipschitz on `C`. (`C` need not be convex; the convexity of `C^ε` is part of `ConvexOn`.) -/
theorem exists_bound_lipschitz_of_convexOn_thickening {C : Set E}
    (hC : Bornology.IsBounded C) {ε : ℝ} (hε : 0 < ε) {F : Set (E → ℝ)}
    (hF : ∀ f ∈ F, ConvexOn ℝ (thickening ε C) f)
    (hup : ∀ x ∈ thickening ε C, BddAbove ((fun f : E → ℝ => f x) '' F)) {x₀ : E}
    (hx₀ : x₀ ∈ C) (hlow : BddBelow ((fun f : E → ℝ => f x₀) '' F)) :
    ∃ B L : ℝ, ∀ f ∈ F, (∀ x ∈ C, |f x| ≤ B) ∧ ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨B, L, h⟩ := exists_bound_lipschitz_of_convexOn isOpen_thickening hC.isCompact_closure
    (closure_subset_thickening hε C) hF hup (subset_closure hx₀) hlow
  exact ⟨B, L, fun f hf => ⟨fun x hx => (h f hf).1 x (subset_closure hx),
    fun x hx y hy => (h f hf).2 x (subset_closure hx) y (subset_closure hy)⟩⟩

/-- A convex function on an open set of a finite-dimensional space is bounded on every compact
subset (it is continuous, `ConvexOn.continuousOn`). -/
theorem bddAbove_abs_of_convexOn {f : E → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f)
    (hK : IsCompact K) (hKU : K ⊆ U) : BddAbove (range fun t : K => |f t|) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((ConvexOn.continuousOn hU hf).mono hKU)
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  simpa [Real.norm_eq_abs] using hC t t.2

end Problem166

/-! ### Lemma 1.6.2 and Problem 1.6.1 -/

section Restriction

variable {T : Type*}

/-- The restriction to `K` of a function bounded on `K`, as an element of `ℓ^∞(K)`. -/
noncomputable def toLInfOn (K : Set T) (z : T → ℝ) (hz : BddAbove (range fun t : K => |z t|)) :
    LInf K :=
  ⟨fun t => z t, memℓp_infty (by simpa only [Real.norm_eq_abs] using hz)⟩

theorem toLInfOn_apply (K : Set T) (z : T → ℝ) (hz : BddAbove (range fun t : K => |z t|))
    (t : K) : toLInfOn K z hz t = z t := rfl

end Restriction

section Lemma162

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U K : Set E}
  {X : ∀ i, Ω i → E → ℝ}

/-- An asymptotically tight net of real maps is bounded in outer probability. -/
theorem AsymptoticallyTight.exists_limsup_lt_abs_le {Y : ∀ i, Ω i → ℝ}
    (h : AsymptoticallyTight μ Y l) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, limsup (fun i => μ i {ω | M < |Y i ω|}) l ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hKl⟩ := h η hη
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R + 1, (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans
    (hKl 1 one_pos)⟩
  intro hmem
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hmem
  have hk' := hR hk
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hk'
  rw [Real.dist_eq] at hd
  have hω' : R + 1 < |Y i ω| := hω
  have := abs_sub_abs_le_abs_sub (Y i ω) k
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Weakly convergent marginals with probability limits are asymptotically tight vectors. -/
theorem asymptoticallyTight_of_marginals [∀ i, IsProbabilityMeasure (μ i)] {A : Set E}
    (Lm : ∀ k, (Fin k → A) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → A), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    (k : ℕ) (c : Fin k → A) :
    AsymptoticallyTight μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l :=
  (hmarg k c).asymptoticallyTight_of_isTight (isTight_of_polishSpace _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Weakly convergent one-dimensional marginals give asymptotically tight coordinates. -/
theorem asymptoticallyTight_apply_of_marginals [∀ i, IsProbabilityMeasure (μ i)] {A : Set E}
    (Lm : ∀ k, (Fin k → A) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → A), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    {t : E} (ht : t ∈ A) : AsymptoticallyTight μ (fun i ω => X i ω t) l := by
  have h := (asymptoticallyTight_of_marginals Lm hmarg 1 fun _ => ⟨t, ht⟩).comp_continuous
    (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) (PiLp.continuous_apply 2 _ 0)
  simpa only [PiLp.toLp_apply] using h

/-- **Problem 1.6.1, tightness** (p. 43), in a normed space: let the paths of `Xα` be convex on
a convex set `U ⊇ K^ε` for a compact `K` and `ε > 0`, bounded on `K`, let `sup_{K^ε} Xα` be
bounded above in probability (the book: `sup_C Xα`), and let every `Xα(t)`, `t ∈ K`, be
asymptotically tight. Then the restrictions `Xα|_K` are asymptotically tight in `ℓ^∞(K)`. -/
theorem asymptoticallyTight_toLInfOn_of_convexOn (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hKU : thickening ε K ⊆ U)
    (hb : ∀ i ω, BddAbove (range fun t : K => |X i ω t|))
    (hup : ∀ η : ℝ, 0 < η → ∃ M : ℝ,
      limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, M < X i ω z}) l ≤ ENNReal.ofReal η)
    (hcoord : ∀ t ∈ K, AsymptoticallyTight μ (fun i ω => X i ω t) l) :
    AsymptoticallyTight μ (fun i ω => toLInfOn K (X i ω) (hb i ω)) l := by
  rcases K.eq_empty_or_nonempty with hKe | ⟨t₀, ht₀⟩
  · have hz : ∀ z : LInf K, z = 0 := fun z => by
      ext t
      exact absurd t.2 (by simp [hKe])
    intro η hη
    refine ⟨{0}, isCompact_singleton, fun δ hδ => ?_⟩
    have h0 : ∀ i, μ i {ω | toLInfOn K (X i ω) (hb i ω) ∉ thickening δ {(0 : LInf K)}} = 0 :=
      fun i => by
        refine Eq.trans ?_ (measure_empty (μ := μ i))
        apply congrArg (fun s => μ i s)
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        rw [hz (toLInfOn K (X i ω) (hb i ω))]
        exact self_subset_thickening hδ _ (mem_singleton _)
    exact limsup_le_of_le (h := Eventually.of_forall fun i => (h0 i).le.trans zero_le)
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ K, ‖t - t₀‖ ≤ R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall t₀
    exact ⟨R, fun t ht => by simpa [dist_eq_norm] using hR ht⟩
  have hlow : ∀ η : ℝ, 0 < η → ∃ N : ℝ,
      limsup (fun i => μ i {ω | X i ω t₀ < N}) l ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨M, hM⟩ := (hcoord t₀ ht₀).exists_limsup_lt_abs_le hη
    refine ⟨-M, (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans hM⟩
    have hω' : X i ω t₀ < -M := hω
    change M < |X i ω t₀|
    rw [lt_abs]
    right
    linarith
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine asymptoticallyTight_of_equicontinuous isCompact_univ.totallyBounded
    (fun t => hcoord t t.2) fun γ η hγ hη => ?_
  obtain ⟨B, L, hL, hcore⟩ := exists_limsup_not_bounded_lipschitz_le hX hε hKU ht₀ hR hup hlow
    (half_pos hη)
  refine ⟨γ / (L + 1), by positivity, lt_of_le_of_lt ?_
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
  refine (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans hcore
  obtain ⟨s, t, hst, hγst⟩ := hω
  intro hgood
  have h1 := hgood.2 s s.2 t t.2
  have h2 : ‖(s : E) - t‖ < γ / (L + 1) := by rw [← dist_eq_norm]; exact hst
  have h3 : L * ‖(s : E) - t‖ ≤ L * (γ / (L + 1)) := mul_le_mul_of_nonneg_left h2.le hL
  have h4 : L * (γ / (L + 1)) < γ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  change γ < |X i ω s - X i ω t| at hγst
  linarith

/-- **Problem 1.6.1** (p. 43), in a normed space: under the hypotheses of
`asymptoticallyTight_toLInfOn_of_convexOn`, if the marginals `(Xα(t₁), …, Xα(t_k))`, `tⱼ ∈ K`,
converge weakly, then `Xα|_K` converges weakly in `ℓ^∞(K)` to a tight Borel probability
measure. -/
theorem exists_weakConv_toLInfOn_of_convexOn [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
    (hX : ∀ i ω, ConvexOn ℝ U (X i ω)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hKU : thickening ε K ⊆ U) (hb : ∀ i ω, BddAbove (range fun t : K => |X i ω t|))
    (hup : ∀ η : ℝ, 0 < η → ∃ M : ℝ,
      limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, M < X i ω z}) l ≤ ENNReal.ofReal η)
    (Lm : ∀ k, (Fin k → K) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → K), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c)) :
    ∃ ν : Measure (LInf K), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K' : Set (LInf K), IsCompact K' ∧ ENNReal.ofReal (1 - ε) ≤ ν K') ∧
      WeakConv μ (fun i ω => toLInfOn K (X i ω) (hb i ω)) l ν := by
  have htight := asymptoticallyTight_toLInfOn_of_convexOn hX hK hε hKU hb hup
    fun t ht => asymptoticallyTight_apply_of_marginals Lm hmarg ht
  rcases K.eq_empty_or_nonempty with hKe | hne
  · have hz : ∀ z : LInf K, z = 0 := fun z => by
      ext t
      exact absurd t.2 (by simp [hKe])
    refine ⟨Measure.dirac 0, inferInstance, fun ε hε => ⟨{0}, isCompact_singleton, ?_⟩,
      fun f => ?_⟩
    · rw [Measure.dirac_apply_of_mem (mem_singleton _)]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    · have hc : ∀ i, outerExp (μ i) (fun ω => f (toLInfOn K (X i ω) (hb i ω))) = f 0 :=
        fun i => by
          have : (fun ω => f (toLInfOn K (X i ω) (hb i ω))) = fun _ => f 0 :=
            funext fun ω => by rw [hz (toLInfOn K (X i ω) (hb i ω))]
          rw [this, outerExp_const]
      simp_rw [hc, integral_dirac]
      exact tendsto_const_nhds
  have : Nonempty K := hne.to_subtype
  obtain ⟨ν, hν, hνt, hw, -⟩ := exists_weakConv_of_asymptoticallyTight Lm htight hmarg
  exact ⟨ν, hν, hνt, hw⟩

/-- The supremum over `K^ε` is bounded in probability when the marginals at a finite set `V`
dominating `K^ε` (`exists_finset_convexOn_le`) are tight (finite-dimensional case of Lemma
1.6.2, p. 42). -/
theorem exists_limsup_sup_thickening_le [∀ i, IsProbabilityMeasure (μ i)]
    (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (Lm : ∀ k, (Fin k → U) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → U), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    {ε : ℝ} {V : Finset E} (hVU : (V : Set E) ⊆ U)
    (hV : ∀ f : E → ℝ, ConvexOn ℝ U f → ∀ z ∈ thickening ε K, ∃ v ∈ V, f z ≤ f v)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, limsup (fun i => μ i {ω | ∃ z ∈ thickening ε K, M < X i ω z}) l ≤
      ENNReal.ofReal η := by
  classical
  let e := V.equivFin
  let c : Fin V.card → U := fun j => ⟨(e.symm j : E), hVU (e.symm j).2⟩
  obtain ⟨M, hM⟩ := ((asymptoticallyTight_of_marginals Lm hmarg V.card c).comp_continuous
    continuous_norm).exists_limsup_lt_abs_le hη
  refine ⟨M, (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans hM⟩
  obtain ⟨z, hz, hMz⟩ := hω
  obtain ⟨v, hv, hzv⟩ := hV (X i ω) (hX i ω) z hz
  set w : EuclideanSpace ℝ (Fin V.card) := WithLp.toLp 2 fun j => X i ω (c j)
  have hwv : w (e ⟨v, hv⟩) = X i ω v := by
    simp only [w, c, Equiv.symm_apply_apply]
  have h1 : |w (e ⟨v, hv⟩)| ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w (e ⟨v, hv⟩)
    rwa [Real.norm_eq_abs] at this
  change M < |‖w‖|
  rw [abs_of_nonneg (norm_nonneg _)]
  rw [hwv] at h1
  linarith [le_abs_self (X i ω v)]

/-- Lemma 1.6.2, tightness in `ℓ^∞(K)` (p. 42): for processes indexed by an open convex set `U`
of a finite-dimensional space with convex paths and weakly convergent marginals, the
restrictions to every compact `K ⊆ U` are asymptotically tight in `ℓ^∞(K)`. -/
theorem asymptoticallyTight_toLInfOn_of_convexOn_finiteDim [∀ i, IsProbabilityMeasure (μ i)]
    [FiniteDimensional ℝ E] (hU : IsOpen U) (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (Lm : ∀ k, (Fin k → U) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → U), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    AsymptoticallyTight μ (fun i ω => toLInfOn K (X i ω)
      (bddAbove_abs_of_convexOn hU (hX i ω) hK hKU)) l := by
  obtain ⟨ε, hε, hKεU, V, hVU, hV⟩ := exists_finset_convexOn_le hU hK hKU
  exact asymptoticallyTight_toLInfOn_of_convexOn hX hK hε hKεU _
    (fun η hη => exists_limsup_sup_thickening_le hX Lm hmarg hVU hV hη)
    fun t ht => asymptoticallyTight_apply_of_marginals Lm hmarg (hKU ht)

/-- **Lemma 1.6.2** (p. 42), in `ℓ^∞(K)`: let `Xα` be processes indexed by an open convex set `U`
of a finite-dimensional space (the book: `C ⊆ ℝ^k`) with convex paths. If the marginals
`(Xα(t₁), …, Xα(t_k))`, `tⱼ ∈ U`, converge weakly, then for every compact `K ⊆ U` the
restrictions `Xα|_K` converge weakly in `ℓ^∞(K)` to a tight Borel probability measure. -/
theorem exists_weakConv_toLInfOn_of_convexOn_finiteDim [∀ i, IsProbabilityMeasure (μ i)]
    [l.NeBot] [FiniteDimensional ℝ E] (hU : IsOpen U) (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (Lm : ∀ k, (Fin k → U) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → U), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ν : Measure (LInf K), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K' : Set (LInf K), IsCompact K' ∧ ENNReal.ofReal (1 - ε) ≤ ν K') ∧
      WeakConv μ (fun i ω => toLInfOn K (X i ω)
        (bddAbove_abs_of_convexOn hU (hX i ω) hK hKU)) l ν := by
  obtain ⟨ε, hε, hKεU, V, hVU, hV⟩ := exists_finset_convexOn_le hU hK hKU
  have hmarg' : ∀ k (c : Fin k → K), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l
      (Lm k fun j => ⟨c j, hKU (c j).2⟩) := fun k c => hmarg k fun j => ⟨c j, hKU (c j).2⟩
  exact exists_weakConv_toLInfOn_of_convexOn hX hK hε hKεU
    (fun i ω => bddAbove_abs_of_convexOn hU (hX i ω) hK hKU)
    (fun η hη => exists_limsup_sup_thickening_le hX Lm hmarg hVU hV hη)
    (fun k c => Lm k fun j => ⟨c j, hKU (c j).2⟩) hmarg'

/-- **Lemma 1.6.2** (p. 42): let `Xα` be processes indexed by an open convex set `U` of a
finite-dimensional space (the book: `C ⊆ ℝ^k`) with convex paths, whose marginals converge
weakly. Then for every increasing sequence of compact sets `K₁ ⊆ K₂ ⊆ ⋯ ⊆ U`, `Xα` converges
weakly in `ℓ^∞(K₁, K₂, …)` to a tight Borel probability measure. -/
theorem exists_weakConv_linfLoc_of_convexOn [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
    [FiniteDimensional ℝ E] (hU : IsOpen U) (hX : ∀ i ω, ConvexOn ℝ U (X i ω))
    (Lm : ∀ k, (Fin k → U) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k c, IsProbabilityMeasure (Lm k c)]
    (hmarg : ∀ k (c : Fin k → U), WeakConv μ
      (fun i ω => (WithLp.toLp 2 fun j => X i ω (c j) : EuclideanSpace ℝ (Fin k))) l (Lm k c))
    {S : ℕ → Set E} (hS : Monotone S) (hSc : ∀ n, IsCompact (S n)) (hSU : ∀ n, S n ⊆ U) :
    ∃ ν : Measure (LInfLoc S), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K' : Set (LInfLoc S), IsCompact K' ∧ ENNReal.ofReal (1 - ε) ≤ ν K') ∧
      WeakConv μ (fun i ω => LInfLoc.ofFun (X i ω)
        fun n => bddAbove_abs_of_convexOn hU (hX i ω) (hSc n) (hSU n)) l ν := by
  have htight : ∀ n, AsymptoticallyTight μ (fun i ω => (LInfLoc.ofFun (S := S) (X i ω)
      fun n => bddAbove_abs_of_convexOn hU (hX i ω) (hSc n) (hSU n)).res n) l := fun n =>
    asymptoticallyTight_toLInfOn_of_convexOn_finiteDim hU hX Lm hmarg (hSc n) (hSU n)
  have hmarg' : ∀ n k (c : Fin k → S n), WeakConv μ
      (fun i ω => coordVec c ((LInfLoc.ofFun (S := S) (X i ω)
        fun n => bddAbove_abs_of_convexOn hU (hX i ω) (hSc n) (hSU n)).res n)) l
      (Lm k fun j => ⟨c j, hSU n (c j).2⟩) := fun n k c =>
    hmarg k fun j => ⟨c j, hSU n (c j).2⟩
  exact exists_weakConv_linfLoc_of_marginals hS htight
    (fun n k c => Lm k fun j => ⟨c j, hSU n (c j).2⟩) hmarg'

end Lemma162

/-- Non-vacuity of Problem 1.6.2 (and so of the hypotheses of Corollary 1.6.3 with degenerate
processes): `|t| + 1/(n + 1) → |t|` uniformly on `[-1, 1]`. -/
example : TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ‖t‖ + 1 / ((n : ℝ) + 1)) (fun t => ‖t‖)
    atTop (Icc (-1) 1) := by
  refine tendstoUniformlyOn_of_convexOn isOpen_univ
    (fun n => convexOn_univ_norm.add_const _) _ (fun t _ => ?_) isCompact_Icc (subset_univ _)
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := ‖t‖)).add h

end EmpiricalProcess
