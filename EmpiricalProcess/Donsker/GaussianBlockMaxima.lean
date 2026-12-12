/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzTheorem

/-!
# Inequality (2.10.20) for arbitrary index sets

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.3,
**inequality (2.10.20)** (p. 288) and the display after it obtained from Slepian's lemma. Given
the sample, the process of the proof of Theorem 2.10.8 is `Hₙ(f) = ∑ₖ aₖ(f) ξₖ` with finitely
many standard normal `ξₖ` (here `aₖ(f) = n^{-1/2} φ∘f(Xₖ)`); the class is partitioned into
cells `𝓗ⱼ` with centres `hⱼ`, `j = 1, …, m`, and

  (2.10.20)  `E supⱼ ‖Hₙ − Hₙ(hⱼ)‖_{𝓗ⱼ} ≲ maxⱼ E ‖Hₙ − Hₙ(hⱼ)‖_{𝓗ⱼ} + √(log m) maxⱼ σⱼ`,

`σⱼ = sup_{f ∈ 𝓗ⱼ} sd(Hₙ(f) − Hₙ(hⱼ))`. The library also proves it for finite cells
(`LipschitzGaussianization.exists_lintegral_sup_vmax_abs_sub_le` and, with the Slepian step,
`LipschitzTheorem.exists_lintegral_sup_abs_sub_center_le`). Here the cells are **arbitrary
sets** (any cardinality), as in the book, where they are the cells of a partition of the whole
class.

## Main results

* `exists_lintegral_iSup_abs_sub_center_le_of_countable`: the Slepian form for countable index
  sets, by monotone convergence over finite subsets.
* `exists_lintegral_iSup_abs_sub_center_le`: **(2.10.20) with the Slepian step for arbitrary
  index sets**: `E sup_{s ∈ S} |Xₛ − X_{c(s)}| ≤ K (2W + √(log m) σ)` when the increments of
  `X` are dominated by those of `Y`, `E sup_{s ∈ S, c(s) = j} |Yₛ − Yⱼ| ≤ W` for every centre
  `j`, `sd(Xₛ − X_{c(s)}) ≤ σ` and there are at most `m` centres. The supremum over an arbitrary
  set reduces to a countable one because the coefficient vectors lie in the separable space
  `ℝ^κ` and the integrand is continuous in them.
* `exists_lintegral_iSup_abs_sub_center_le_self`: **(2.10.20)** itself (`Y = X`):
  `E sup_{s ∈ S} |Xₛ − X_{c(s)}| ≤ K (2 maxⱼ E sup_{c(s) = j} |Xₛ − Xⱼ| + √(log m) σ)`.

## Deviations from the book

* The book's maxima of `σⱼ` and of the block means are replaced by common bounds `σ` and `W`
  (equivalent, taking the maxima over the finitely many cells).
* The integrands are lower integrals in `[0, ∞]` of suprema over the index set; no
  measurability of the suprema is needed (`∫⁻` is the lower integral and the bound passes
  through countable suprema of measurable functions).
* The universal constant `K` is the library's, from Lemma 2.10.18
  (`exists_lintegral_sup_vmax_le`).

## Non-vacuity

`lintegral_iSup_abs_sub_center_le_example`: an uncountable index set (`T = ℝ`) with two cells,
`s ≤ 0` with centre `−1` and `s > 0` with centre `1`, coefficients
`a(s) = (max(−1, min(s, 1)), 0)` on `κ = Fin 2`, and `W` the larger of the two block means.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology TopologicalSpace LipschitzTheorem GaussianComparison
open scoped ENNReal NNReal

/-- The integrand `|∑ₖ aₖ ξₖ − ∑ₖ a'ₖ ξₖ|` is measurable in `ξ`. -/
theorem measurable_ofReal_abs_sum_mul_sub {κ : Type*} [Fintype κ] (a a' : κ → ℝ) :
    Measurable fun ξ : κ → ℝ => ENNReal.ofReal |∑ k, a k * ξ k - ∑ k, a' k * ξ k| := by
  refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
  exact (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)).sub
    (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k))

/-- **(2.10.20) with the Slepian step for countable index sets**: as
`LipschitzTheorem.exists_lintegral_sup_abs_sub_center_le`, with a countable index set `S` and at
most `m` centres; by monotone convergence over the finite subsets of `S`. -/
theorem exists_lintegral_iSup_abs_sub_center_le_of_countable :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {κ' : Type*} [Fintype κ'] {T : Type*}
      (S : Set T) (c : T → T) (a : T → κ → ℝ) (b : T → κ' → ℝ) (σ : ℝ) (W : ℝ≥0∞) (m : ℕ),
      S.Countable → 0 ≤ σ → (c '' S).encard ≤ m →
      (∀ s ∈ S, ∑ k, (a s k - a (c s) k) ^ 2 ≤ σ ^ 2) →
      (∀ s ∈ S ∪ c '' S, ∀ t ∈ S ∪ c '' S,
        ∑ k, (a s k - a t k) ^ 2 ≤ ∑ k, (b s k - b t k) ^ 2) →
      (∀ j ∈ c '' S, ∫⁻ η, ⨆ s ∈ {s ∈ S | c s = j},
        ENNReal.ofReal |∑ k, b s k * η k - ∑ k, b j k * η k| ∂gaussPi κ' ≤ W) →
      ∫⁻ ξ, ⨆ s ∈ S, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k| ∂gaussPi κ ≤
        K * (2 * W + ENNReal.ofReal √(Real.log m) * ENNReal.ofReal σ) := by
  classical
  obtain ⟨K, hK⟩ := exists_lintegral_sup_abs_sub_center_le
  refine ⟨K, fun {κ} _ {κ'} _ {T} S c a b σ W m hS hσ hm ha hab hW => ?_⟩
  refine lintegral_biSup_le_of_forall_finset _ hS _
    (fun s => measurable_ofReal_abs_sum_mul_sub (a s) (a (c s))) fun t ht => ?_
  have hsub : ↑(t ∪ t.image c) ⊆ S ∪ c '' S := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · exact Or.inl (ht hs)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      exact Or.inr (mem_image_of_mem c (ht hu))
  have hcard : (t.image c).card ≤ m := by
    have h1 : ((t.image c : Finset T) : Set T).encard ≤ (c '' S).encard := by
      refine encard_le_encard ?_
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hj
      exact mem_image_of_mem c (ht hu)
    rw [encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1.trans hm
  refine (hK t c a b σ W hσ (fun s hs => ha s (ht hs))
    (fun s hs u hu => hab s (hsub hs) u (hsub hu)) (fun j hj => ?_)).trans ?_
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hj
    refine le_trans (lintegral_mono fun η => Finset.sup_le fun s hs => ?_)
      (hW (c u) (mem_image_of_mem c (ht hu)))
    obtain ⟨hst, hcs⟩ := Finset.mem_filter.1 hs
    exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s ∈ S | c s = c u}) =>
      ENNReal.ofReal |∑ k, b s k * η k - ∑ k, b (c u) k * η k|) s ⟨ht hst, hcs⟩ le_rfl
  · exact mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (sqrt_log_natCast_mono hcard)) le_rfl))

/-- **Inequality (2.10.20) with the Slepian step, for arbitrary index sets** (van der Vaart and
Wellner (2023), p. 288, the display after "Make this substitution"): there is a universal `K`
such that for Gaussian processes `Xₛ = ∑ₖ aₖ(s) ξₖ` and `Yₛ = ∑ₖ bₖ(s) ηₖ` (finitely many
standard normal `ξₖ`, `ηₖ`) indexed by an arbitrary set `S` with a centre map `c` taking at most
`m` values on `S`, if `E(Xₛ − Xₜ)² ≤ E(Yₛ − Yₜ)²` on `S ∪ c(S)`, `sd(Xₛ − X_{c(s)}) ≤ σ` and
`E sup_{s ∈ S, c(s) = j} |Yₛ − Yⱼ| ≤ W` for every centre `j`, then
`E sup_{s ∈ S} |Xₛ − X_{c(s)}| ≤ K (2W + √(log m) σ)`. The supremum over `S` equals the
supremum over a countable subset, because the coefficient vectors `a(s) − a(c(s))` lie in the
separable space `ℝ^κ` and the integrand is continuous in them. -/
theorem exists_lintegral_iSup_abs_sub_center_le :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {κ' : Type*} [Fintype κ'] {T : Type*}
      (S : Set T) (c : T → T) (a : T → κ → ℝ) (b : T → κ' → ℝ) (σ : ℝ) (W : ℝ≥0∞) (m : ℕ),
      0 ≤ σ → (c '' S).encard ≤ m →
      (∀ s ∈ S, ∑ k, (a s k - a (c s) k) ^ 2 ≤ σ ^ 2) →
      (∀ s ∈ S ∪ c '' S, ∀ t ∈ S ∪ c '' S,
        ∑ k, (a s k - a t k) ^ 2 ≤ ∑ k, (b s k - b t k) ^ 2) →
      (∀ j ∈ c '' S, ∫⁻ η, ⨆ s ∈ {s ∈ S | c s = j},
        ENNReal.ofReal |∑ k, b s k * η k - ∑ k, b j k * η k| ∂gaussPi κ' ≤ W) →
      ∫⁻ ξ, ⨆ s ∈ S, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k| ∂gaussPi κ ≤
        K * (2 * W + ENNReal.ofReal √(Real.log m) * ENNReal.ofReal σ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_abs_sub_center_le_of_countable
  refine ⟨K, fun {κ} _ {κ'} _ {T} S c a b σ W m hσ hm ha hab hW => ?_⟩
  -- the difference vectors and a countable dense subset of them
  set d : T → κ → ℝ := fun s k => a s k - a (c s) k with hddef
  have hint : ∀ s (ξ : κ → ℝ),
      ∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k = ∑ k, d s k * ξ k := fun s ξ => by
    simp only [hddef, sub_mul, Finset.sum_sub_distrib]
  obtain ⟨V, hVS, hVc, hdense⟩ :=
    (IsSeparable.of_separableSpace (d '' S)).exists_countable_dense_subset
  choose g hgS hgd using fun v : V => (hVS v.2 : v.1 ∈ d '' S)
  set S₀ : Set T := range g
  have hS₀ : S₀ ⊆ S := by rintro _ ⟨v, rfl⟩; exact hgS v
  have hS₀c : S₀.Countable := by
    have := hVc.to_subtype
    exact countable_range g
  -- the supremum over `S` is the supremum over `S₀`
  have hsup : ∀ ξ : κ → ℝ, ⨆ s ∈ S, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k| =
      ⨆ s ∈ S₀, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k| := by
    intro ξ
    refine le_antisymm (iSup₂_le fun s hs => ?_) (biSup_mono fun s hs => hS₀ hs)
    have hφ : Continuous fun v : κ → ℝ => ENNReal.ofReal |∑ k, v k * ξ k| :=
      ENNReal.continuous_ofReal.comp (continuous_abs.comp
        (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const))
    have hmem : d s ∈ closure V := hdense (mem_image_of_mem d hs)
    rw [hint]
    refine (closure_minimal (s := V) (t := {v | ENNReal.ofReal |∑ k, v k * ξ k| ≤
      ⨆ s ∈ S₀, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k|}) ?_
      (isClosed_le hφ continuous_const)) hmem
    intro v hv
    refine le_iSup₂_of_le (f := fun s (_ : s ∈ S₀) =>
      ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k|) (g ⟨v, hv⟩)
      (mem_range_self _) ?_
    rw [hint, hgd ⟨v, hv⟩]
  simp_rw [hsup]
  have hcS : c '' S₀ ⊆ c '' S := image_mono hS₀
  refine hK S₀ c a b σ W m hS₀c hσ ((encard_le_encard hcS).trans hm)
    (fun s hs => ha s (hS₀ hs))
    (fun s hs t ht => hab s (union_subset_union hS₀ hcS hs) t (union_subset_union hS₀ hcS ht))
    (fun j hj => le_trans (lintegral_mono fun η => biSup_mono fun s hs => ⟨hS₀ hs.1, hs.2⟩)
      (hW j (hcS hj)))

/-- **Inequality (2.10.20)** (van der Vaart and Wellner (2023), p. 288) **for arbitrary index
sets**: there is a universal `K` such that for a Gaussian process `Xₛ = ∑ₖ aₖ(s) ξₖ` indexed by
an arbitrary set `S`, cells `{s ∈ S : c(s) = j}` with at most `m` centres `j`,
`sd(Xₛ − X_{c(s)}) ≤ σ` and `E sup_{s ∈ S, c(s) = j} |Xₛ − Xⱼ| ≤ W` for every centre,
`E supⱼ sup_{c(s) = j} |Xₛ − Xⱼ| ≤ K (2W + √(log m) σ)`. The case `Y = X` of
`exists_lintegral_iSup_abs_sub_center_le`. -/
theorem exists_lintegral_iSup_abs_sub_center_le_self :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {T : Type*}
      (S : Set T) (c : T → T) (a : T → κ → ℝ) (σ : ℝ) (W : ℝ≥0∞) (m : ℕ),
      0 ≤ σ → (c '' S).encard ≤ m →
      (∀ s ∈ S, ∑ k, (a s k - a (c s) k) ^ 2 ≤ σ ^ 2) →
      (∀ j ∈ c '' S, ∫⁻ ξ, ⨆ s ∈ {s ∈ S | c s = j},
        ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a j k * ξ k| ∂gaussPi κ ≤ W) →
      ∫⁻ ξ, ⨆ s ∈ S, ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k| ∂gaussPi κ ≤
        K * (2 * W + ENNReal.ofReal √(Real.log m) * ENNReal.ofReal σ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_abs_sub_center_le
  exact ⟨K, fun {κ} _ {T} S c a σ W m hσ hm ha hW =>
    hK S c a a σ W m hσ hm ha (fun _ _ _ _ => le_rfl) hW⟩

/-! ### Non-vacuity -/

/-- The centre map of the example: `−1` for `s ≤ 0` and `1` for `s > 0`. -/
noncomputable def blockExampleCentre (s : ℝ) : ℝ := if s ≤ 0 then -1 else 1

/-- The coefficient vectors of the example: `a(s) = (max(−1, min(s, 1)), 0)`. -/
noncomputable def blockExampleCoeff (s : ℝ) : Fin 2 → ℝ := ![max (-1) (min s 1), 0]

/-- The mean of the supremum over the cell with centre `j` in the example. -/
noncomputable def blockExampleMean (j : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ⨆ s ∈ {s ∈ (univ : Set ℝ) | blockExampleCentre s = j},
    ENNReal.ofReal |∑ k, blockExampleCoeff s k * ξ k - ∑ k, blockExampleCoeff j k * ξ k|
      ∂gaussPi (Fin 2)

/-- **Non-vacuity of (2.10.20) for an uncountable index set with two cells**: `S = ℝ`, cells
`s ≤ 0` (centre `−1`) and `s > 0` (centre `1`) with distinct centre vectors `(−1, 0)` and
`(1, 0)`, `Xₛ = max(−1, min(s, 1)) ξ₁` (so `σ = 1`, `m = 2`, and the term `√(log 2) σ` is
nonzero), and `W` the larger of the two actual block means. -/
theorem lintegral_iSup_abs_sub_center_le_example :
    ∃ K : ℝ≥0, ∫⁻ ξ, ⨆ s ∈ (univ : Set ℝ), ENNReal.ofReal
        |∑ k, blockExampleCoeff s k * ξ k -
          ∑ k, blockExampleCoeff (blockExampleCentre s) k * ξ k| ∂gaussPi (Fin 2) ≤
      K * (2 * (blockExampleMean (-1) ⊔ blockExampleMean 1) +
        ENNReal.ofReal √(Real.log ((2 : ℕ) : ℝ)) * ENNReal.ofReal 1) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_abs_sub_center_le_self
  refine ⟨K, hK (κ := Fin 2) univ blockExampleCentre blockExampleCoeff 1 _ 2 zero_le_one
    ?_ (fun s _ => ?_) (fun j hj => ?_)⟩
  · have hsub : blockExampleCentre '' univ ⊆ {-1, 1} := by
      rintro _ ⟨s, -, rfl⟩
      unfold blockExampleCentre
      split_ifs <;> simp
    refine (encard_le_encard hsub).trans ?_
    rw [encard_pair (by norm_num)]
    rfl
  · have h1 : -1 ≤ max (-1 : ℝ) (min s 1) := le_max_left _ _
    have h2 : max (-1 : ℝ) (min s 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    simp only [Fin.sum_univ_two, blockExampleCoeff, blockExampleCentre, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, one_pow]
    split_ifs with hs
    · have h3 : max (-1 : ℝ) (min s 1) ≤ 0 := max_le (by norm_num) ((min_le_left _ _).trans hs)
      norm_num
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h3 : 0 ≤ max (-1 : ℝ) (min s 1) :=
        le_max_of_le_right (le_min (le_of_lt (not_le.1 hs)) zero_le_one)
      norm_num
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨s, -, rfl⟩ := hj
    by_cases hs : s ≤ 0
    · have hc : blockExampleCentre s = -1 := by simp [blockExampleCentre, hs]
      rw [hc]
      exact le_sup_left
    · have hc : blockExampleCentre s = 1 := by simp [blockExampleCentre, hs]
      rw [hc]
      exact le_sup_right

end EmpiricalProcess
