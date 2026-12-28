/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.ComparisonMax

/-!
# Slepian–Fernique–Marcus–Shepp inequalities for finite index sets

vdV&W (2023), Appendix A.2.1, Proposition A.2.5 (p. 606): the assertions other than the
comparison of expected maxima (`GaussianComparison.integral_vmax_mulVec_le`), for finite index
sets.

As in `EmpiricalProcess.Probability.GaussianComparison`, a centered Gaussian vector indexed by
`Fin p` is represented as `X = Aξ` with `A : Matrix (Fin p) κ ℝ` and `ξ` standard normal on
`ℝ^κ` (`gaussPi κ`); then `E Xᵢ² = ∑ₖ Aᵢₖ²` and `E(Xᵢ − Xⱼ)² = ∑ₖ (Aᵢₖ − Aⱼₖ)²`. Every centered
Gaussian vector has this form. Throughout, `X = Aξ` and `Y = Bη` with
`E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`.

## Main results

* `integral_sup_abs_sub_mulVec_le`: `E maxₛₜ |Xₛ − Xₜ| ≤ E maxₛₜ |Yₛ − Yₜ|` (the second display
  of Proposition A.2.5 for `Φ(x) = x`).
* `integral_vmax_abs_mulVec_le_two_mul`: `E maxᵢ |Xᵢ| ≤ 2 E maxᵢ |Yᵢ|` (third assertion), under
  `E Xᵢ² ≤ E Yᵢ²` (the book assumes equality).
* `integral_prod_comp_mulVec_le`, with the product test functions `∏ᵢ g(zᵢ)` (`prodBdd`):
  **Kahane's inequality** for products, `E ∏ g(Yᵢ) ≤ E ∏ g(Xᵢ)` for a decreasing `g ≥ 0`, under
  equal variances.
* `measure_le_vmax_mulVec_le`, `measure_lt_vmax_mulVec_le`: **Slepian's inequality**
  `P(maxᵢ Xᵢ ≥ λ) ≤ P(maxᵢ Yᵢ ≥ λ)` (fourth assertion), and the same with `>`, for every real
  `λ`, under `E Xᵢ² = E Yᵢ²`.

## Elsewhere in the library

* The comparison `E Φ(supₛₜ |Xₛ − Xₜ|) ≤ E Φ(supₛₜ |Yₛ − Yₜ|)` for every convex nondecreasing
  `Φ` (the second display of Proposition A.2.5 in general) is
  `FerniqueConvex.lintegral_comp_sup_abs_sub_mulVec_le` in
  `EmpiricalProcess.Probability.FerniqueConvex`.

## Deviations (the library's own)

* Only finite index sets `Fin p` are treated (the book: separable processes on any `T`).
* The book cites the tail comparison to Ledoux and Talagrand (1991), Corollary 3.12, and the
  deviation-range inequality for convex `Φ` to Fernique (1974). Here the tail comparison is
  proved by Gaussian interpolation (`GaussianComparison.BddSecondDeriv.integral_comp_mulVec_le`)
  with the product test functions `∏ᵢ g(zᵢ)`, `g` a smooth step
  (`GaussianComparisonMax.smoothStep`), followed by monotone limits; it holds for every real
  `λ` (the book: `λ > 0`).
* `E‖X‖ ≤ 2 E‖Y‖` is proved as in the book (adjoin a zero coordinate), and only needs
  `E Xᵢ² ≤ E Yᵢ²` besides the increment condition.

## Not formalized

* Separable processes over infinite index sets, and the last assertion of Proposition A.2.5
  (continuity of sample paths of `X` when `Y` has continuous paths on a compact `T`).
-/

namespace EmpiricalProcess
namespace GaussianSlepian

open MeasureTheory ProbabilityTheory Real Set Filter GaussianComparison GaussianApprox
  GaussianComparisonMax
open scoped ENNReal NNReal Topology Matrix

/-! ### The deviation range `maxₛₜ |Xₛ − Xₜ|` -/

section Range

variable {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- `maxₛₜ |vₛ − vₜ| = maxₛ vₛ + maxₜ (−vₜ)`. -/
lemma sup_abs_sub_eq_vmax_add_vmax_neg (v : Fin p → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun st : Fin p × Fin p => |v st.1 - v st.2|)
      = vmax v + vmax (-v) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun st _ => ?_
    have h1 := le_vmax v st.1
    have h2 := le_vmax v st.2
    have h3 := le_vmax (-v) st.1
    have h4 := le_vmax (-v) st.2
    simp only [Pi.neg_apply] at h3 h4
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (-v)
    change Finset.univ.sup' _ v + Finset.univ.sup' _ (-v) ≤ _
    rw [hs, ht]
    refine le_trans ?_ (Finset.le_sup' (fun st : Fin p × Fin p => |v st.1 - v st.2|)
      (Finset.mem_univ (s, t)))
    simp only [Pi.neg_apply]
    exact le_trans (le_of_eq (by ring)) (le_abs_self _)

omit [NeZero p] in
lemma sum_sq_neg_sub (A : Matrix (Fin p) κ₁ ℝ) (i j : Fin p) :
    ∑ k, ((-A) i k - (-A) j k) ^ 2 = ∑ k, (A i k - A j k) ^ 2 :=
  Finset.sum_congr rfl fun k _ => by simp only [Matrix.neg_apply]; ring

/-- **Proposition A.2.5, second display, for `Φ(x) = x`** (vdV&W (2023), p. 606, finite index
set). If `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`, then
`E maxₛₜ |Xₛ − Xₜ| ≤ E maxₛₜ |Yₛ − Yₜ|`.

Proof (as in the book's remark after the statement): `maxₛₜ |Xₛ − Xₜ| = maxₛ Xₛ + maxₜ (−Xₜ)`,
`−X = (−A)ξ` has the increments of `X`, and Sudakov–Fernique (`integral_vmax_mulVec_le`)
compares each term. The general convex nondecreasing `Φ` of the book is
`FerniqueConvex.lintegral_comp_sup_abs_sub_mulVec_le`. -/
theorem integral_sup_abs_sub_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin p × Fin p => |(A *ᵥ x) st.1 - (A *ᵥ x) st.2|) ∂gaussPi κ₁
      ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun st : Fin p × Fin p => |(B *ᵥ x) st.1 - (B *ᵥ x) st.2|) ∂gaussPi κ₂ := by
  simp_rw [sup_abs_sub_eq_vmax_add_vmax_neg, ← Matrix.neg_mulVec]
  have hA := integral_vmax_mulVec_le A B hinc
  have hnA := integral_vmax_mulVec_le (-A) (-B) fun i j => by
    rw [sum_sq_neg_sub, sum_sq_neg_sub]; exact hinc i j
  rw [integral_add (integrable_vmax_mulVec A) (integrable_vmax_mulVec (-A)),
    integral_add (integrable_vmax_mulVec B) (integrable_vmax_mulVec (-B))]
  linarith

end Range

/-! ### `E‖X‖ ≤ 2 E‖Y‖` -/

section Norm

variable {p : ℕ} {κ : Type*} [Fintype κ]

/-- Adjoin a zero row: the matrix of the vector `(0, X₀, …, X_{p−1})` (the book's extended
process `X̄` with `X_∞ = 0`). -/
def consZeroRow (A : Matrix (Fin p) κ ℝ) : Matrix (Fin (p + 1)) κ ℝ :=
  Matrix.of fun i k => Fin.cases 0 (fun j => A j k) i

omit [Fintype κ] in
@[simp] lemma consZeroRow_zero (A : Matrix (Fin p) κ ℝ) (k : κ) : consZeroRow A 0 k = 0 := rfl

omit [Fintype κ] in
@[simp] lemma consZeroRow_succ (A : Matrix (Fin p) κ ℝ) (j : Fin p) (k : κ) :
    consZeroRow A j.succ k = A j k := rfl

lemma consZeroRow_mulVec_zero (A : Matrix (Fin p) κ ℝ) (x : κ → ℝ) :
    (consZeroRow A *ᵥ x) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

lemma consZeroRow_mulVec_succ (A : Matrix (Fin p) κ ℝ) (x : κ → ℝ) (j : Fin p) :
    (consZeroRow A *ᵥ x) j.succ = (A *ᵥ x) j := by
  simp [Matrix.mulVec, dotProduct]

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- The increments of the extended vectors are ordered once the variances and the increments
are. -/
lemma sum_sq_consZeroRow_sub_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hvar : ∀ i, ∑ k, A i k ^ 2 ≤ ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (i j : Fin (p + 1)) :
    ∑ k, (consZeroRow A i k - consZeroRow A j k) ^ 2
      ≤ ∑ k, (consZeroRow B i k - consZeroRow B j k) ^ 2 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using hvar j
  · simpa using hvar i
  · simpa using hinc i j

lemma integrable_vmax_abs_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) :
    Integrable (fun x => vmax fun i => |(A *ᵥ x) i|) (gaussPi κ) := by
  refine Integrable.mono' (g := fun x => ∑ i, |(A *ᵥ x) i|)
    (integrable_finsetSum Finset.univ fun i _ => (integrable_mulVec_apply A i).abs)
    ((continuous_vmax.comp (continuous_pi fun i =>
      ((continuous_apply i).comp (continuous_mulVec A)).abs)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_vmax_le _).trans (le_of_eq ?_)
  simp

/-- **Proposition A.2.5, third assertion** (vdV&W (2023), p. 606, finite index set). Let
`X = Aξ`, `Y = Bη` be centered Gaussian vectors indexed by `Fin p` with `E Xᵢ² ≤ E Yᵢ²` and
`E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`. Then `E maxᵢ |Xᵢ| ≤ 2 E maxᵢ |Yᵢ|`.

Deviation: the book assumes `E Xᵢ² = E Yᵢ²`; only `≤` is used. The proof is the book's: adjoin
the zero coordinate `X_∞ = Y_∞ = 0`, bound `maxᵢ |Xᵢ|` by `max X̄ + max (−X̄)` and apply
Sudakov–Fernique (`integral_vmax_mulVec_le`) to `X̄` and `−X̄` against `Ȳ`. -/
theorem integral_vmax_abs_mulVec_le_two_mul [NeZero p] (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ) (hvar : ∀ i, ∑ k, A i k ^ 2 ≤ ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) :
    ∫ x, vmax (fun i => |(A *ᵥ x) i|) ∂gaussPi κ₁
      ≤ 2 * ∫ x, vmax (fun i => |(B *ᵥ x) i|) ∂gaussPi κ₂ := by
  set A' := consZeroRow A
  set B' := consZeroRow B
  have hinc' := sum_sq_consZeroRow_sub_le A B hvar hinc
  have h1 := integral_vmax_mulVec_le A' B' hinc'
  have h2 := integral_vmax_mulVec_le (-A') B' fun i j => by rw [sum_sq_neg_sub]; exact hinc' i j
  -- pointwise bound on the left
  have hpt : ∀ x, vmax (fun i => |(A *ᵥ x) i|) ≤ vmax (A' *ᵥ x) + vmax ((-A') *ᵥ x) := by
    intro x
    have h0 : 0 ≤ vmax (A' *ᵥ x) := by
      have := le_vmax (A' *ᵥ x) 0; rwa [consZeroRow_mulVec_zero] at this
    have h0' : 0 ≤ vmax ((-A') *ᵥ x) := by
      have := le_vmax ((-A') *ᵥ x) 0
      have e : ((-A') *ᵥ x) 0 = 0 := by
        rw [Matrix.neg_mulVec, Pi.neg_apply, consZeroRow_mulVec_zero, neg_zero]
      rwa [e] at this
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h3 := le_vmax (A' *ᵥ x) i.succ
    have h4 := le_vmax ((-A') *ᵥ x) i.succ
    rw [consZeroRow_mulVec_succ] at h3
    have e : ((-A') *ᵥ x) i.succ = -(A *ᵥ x) i := by
      rw [Matrix.neg_mulVec, Pi.neg_apply, consZeroRow_mulVec_succ]
    rw [e] at h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- pointwise bound on the right
  have hptB : ∀ y, vmax (B' *ᵥ y) ≤ vmax (fun i => |(B *ᵥ y) i|) := by
    intro y
    refine Finset.sup'_le _ _ fun i _ => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [consZeroRow_mulVec_zero]
      exact (abs_nonneg _).trans (le_vmax (fun i => |(B *ᵥ y) i|) 0)
    · rw [consZeroRow_mulVec_succ]
      exact (le_abs_self _).trans (le_vmax (fun i => |(B *ᵥ y) i|) j)
  have hL : ∫ x, vmax (fun i => |(A *ᵥ x) i|) ∂gaussPi κ₁
      ≤ ∫ x, vmax (A' *ᵥ x) ∂gaussPi κ₁ + ∫ x, vmax ((-A') *ᵥ x) ∂gaussPi κ₁ := by
    rw [← integral_add (integrable_vmax_mulVec A') (integrable_vmax_mulVec (-A'))]
    exact integral_mono (integrable_vmax_abs_mulVec A)
      ((integrable_vmax_mulVec A').add (integrable_vmax_mulVec (-A'))) hpt
  have hR : ∫ y, vmax (B' *ᵥ y) ∂gaussPi κ₂ ≤ ∫ y, vmax (fun i => |(B *ᵥ y) i|) ∂gaussPi κ₂ :=
    integral_mono (integrable_vmax_mulVec B') (integrable_vmax_abs_mulVec B) hptB
  linarith

end Norm

/-! ### Product test functions -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of `z ↦ ∏ⱼ Gⱼ(zⱼ)` on `ℝ^ι`. -/
lemma hasFDerivAt_prod_apply {G G' : ι → ℝ → ℝ} (hG : ∀ j u, HasDerivAt (G j) (G' j u) u)
    (z : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ => ∏ j, G j (z j))
      (∑ j, (G' j (z j) * ∏ k ∈ Finset.univ.erase j, G k (z k)) • prj j) z := by
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun j (z : ι → ℝ) => G j (z j))
    (g' := fun j => G' j (z j) • prj j) (x := z)
    fun j _ => (hG j (z j)).comp_hasFDerivAt z (prj j).hasFDerivAt
  refine h.congr_fderiv (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_smul, mul_comm]

omit [Fintype ι] in
/-- `∏ₖ (update G i H)ₖ(zₖ) = H(zᵢ) ∏_{k ∈ s, k ≠ i} Gₖ(zₖ)` for `i ∈ s`. -/
lemma prod_update_apply {s : Finset ι} {i : ι} (hi : i ∈ s) (G : ι → ℝ → ℝ) (H : ℝ → ℝ)
    (z : ι → ℝ) :
    ∏ k ∈ s, Function.update G i H k (z k) = H (z i) * ∏ k ∈ s.erase i, G k (z k) := by
  rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
/-- A product with all factors in `[-1, 1]` except possibly the `i`-th, which is at most `c` in
absolute value, is at most `max 1 c` in absolute value. -/
lemma abs_prod_le_max {s : Finset ι} {f : ι → ℝ} {i : ι} {c : ℝ}
    (h1 : ∀ k, k ≠ i → |f k| ≤ 1) (hc : |f i| ≤ c) : |∏ k ∈ s, f k| ≤ max 1 c := by
  have hle : ∀ t : Finset ι, i ∉ t → |∏ k ∈ t, f k| ≤ 1 := fun t ht => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k hk =>
      h1 k fun hki => ht (hki ▸ hk)
  by_cases hi : i ∈ s
  · rw [← Finset.mul_prod_erase s f hi, abs_mul]
    have := hle (s.erase i) (Finset.notMem_erase i s)
    calc |f i| * |∏ k ∈ s.erase i, f k| ≤ |f i| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ max 1 c := by rw [mul_one]; exact hc.trans (le_max_right _ _)
  · exact (hle s hi).trans (le_max_left _ _)

/-- The coordinatewise product `F(z) = ∏ⱼ g(zⱼ)` of a `C²`-type function `g` with `|g| ≤ 1`,
`|g'| ≤ c₁`, `|g''| ≤ c₂` has bounded first and second partial derivatives:
`∂ᵢF = g'(zᵢ) ∏_{k ≠ i} g(zₖ)` and `∂ⱼ∂ᵢF(z) = (g'/g'')(zⱼ) ∏_{k ≠ j} (update g i g')(zₖ)`. -/
noncomputable def prodBdd {g g₁ g₂ : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g₁ u) u)
    (hg₁ : ∀ u, HasDerivAt g₁ (g₂ u) u) {c₁ c₂ : ℝ} (h0 : ∀ u, |g u| ≤ 1)
    (h1 : ∀ u, |g₁ u| ≤ c₁) (h2 : ∀ u, |g₂ u| ≤ c₂) :
    BddSecondDeriv (fun z : ι → ℝ => ∏ j, g (z j)) where
  D1 i z := ∏ k, Function.update (fun _ => g) i g₁ k (z k)
  D2 i j z := Function.update (fun _ => g₁) i g₂ j (z j)
    * ∏ k ∈ Finset.univ.erase j, Function.update (fun _ => g) i g₁ k (z k)
  C1 := max 1 c₁
  C2 := max c₁ c₂ * max 1 c₁
  hasFDerivAt z := by
    refine (hasFDerivAt_prod_apply (G := fun _ => g) (G' := fun _ => g₁) (fun _ u => hg u)
      z).congr_fderiv (Finset.sum_congr rfl fun i _ => ?_)
    rw [prod_update_apply (Finset.mem_univ i)]
  hasFDerivAt_D1 i z := by
    refine hasFDerivAt_prod_apply (fun j u => ?_) z
    by_cases hj : j = i
    · subst hj; simpa using hg₁ u
    · simpa [Function.update_of_ne hj] using hg u
  abs_D1_le i z := abs_prod_le_max (i := i)
    (fun k hk => by simpa [Function.update_of_ne hk] using h0 (z k)) (by simpa using h1 (z i))
  abs_D2_le i j z := by
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_prod_le_max (i := i)
      (fun k hk => by simpa [Function.update_of_ne hk] using h0 (z k))
      (by simpa using h1 (z i))) (abs_nonneg _) ((abs_nonneg _).trans (h1 0) |>.trans
        (le_max_left _ _))
    by_cases hj : j = i
    · subst hj; simpa using (h2 (z j)).trans (le_max_right _ _)
    · simpa [Function.update_of_ne hj] using (h1 (z j)).trans (le_max_left _ _)

/-- Off the diagonal, `∂ⱼ∂ᵢF = g'(zᵢ) g'(zⱼ) ∏_{k ≠ i, j} g(zₖ) ≥ 0` for `g ≥ 0`, `g' ≤ 0`. -/
lemma prodBdd_D2_nonneg {g g₁ g₂ : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g₁ u) u)
    (hg₁ : ∀ u, HasDerivAt g₁ (g₂ u) u) {c₁ c₂ : ℝ} (h0 : ∀ u, |g u| ≤ 1)
    (h1 : ∀ u, |g₁ u| ≤ c₁) (h2 : ∀ u, |g₂ u| ≤ c₂) (hpos : ∀ u, 0 ≤ g u)
    (hneg : ∀ u, g₁ u ≤ 0) {i j : ι} (hij : i ≠ j) (z : ι → ℝ) :
    0 ≤ (prodBdd (ι := ι) hg hg₁ h0 h1 h2).D2 i j z := by
  change 0 ≤ Function.update (fun _ => g₁) i g₂ j (z j)
    * ∏ k ∈ Finset.univ.erase j, Function.update (fun _ => g) i g₁ k (z k)
  rw [Function.update_of_ne (Ne.symm hij),
    prod_update_apply (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)]
  have hP : 0 ≤ ∏ k ∈ (Finset.univ.erase j).erase i, g (z k) :=
    Finset.prod_nonneg fun k _ => hpos _
  exact mul_nonneg_of_nonpos_of_nonpos (hneg (z j))
    (mul_nonpos_of_nonpos_of_nonneg (hneg (z i)) hP)

end Product

/-! ### Slepian's inequality -/

section Slepian

variable {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

omit [NeZero p] in
/-- **Kahane's inequality for products** (the comparison principle behind Slepian's lemma,
cf. vdV&W (2023), Proposition A.2.5, p. 606). Let `X = Aξ`, `Y = Bη` be centered Gaussian
vectors with `E Xᵢ² = E Yᵢ²` and `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²`. If `g ≥ 0` is decreasing in the
sense `g' ≤ 0`, with `|g| ≤ 1` and bounded `g'`, `g''`, then `E ∏ᵢ g(Yᵢ) ≤ E ∏ᵢ g(Xᵢ)`.
It is instantiated with the smooth step `g = GaussianComparisonMax.smoothStep` in
`measure_vmax_le_le_measure_vmax_lt`. -/
theorem integral_prod_comp_mulVec_le {g g₁ g₂ : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g₁ u) u)
    (hg₁ : ∀ u, HasDerivAt g₁ (g₂ u) u) {c₁ c₂ : ℝ} (h0 : ∀ u, |g u| ≤ 1)
    (h1 : ∀ u, |g₁ u| ≤ c₁) (h2 : ∀ u, |g₂ u| ≤ c₂) (hpos : ∀ u, 0 ≤ g u)
    (hneg : ∀ u, g₁ u ≤ 0) (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hvar : ∀ i, ∑ k, A i k ^ 2 = ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) :
    ∫ y, ∏ i, g ((B *ᵥ y) i) ∂gaussPi κ₂ ≤ ∫ x, ∏ i, g ((A *ᵥ x) i) ∂gaussPi κ₁ := by
  classical
  refine (prodBdd hg hg₁ h0 h1 h2).integral_comp_mulVec_le B A fun z =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : (A * A.transpose - B * B.transpose) i i = 0 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      rw [hvar i, sub_self]
    rw [this, zero_mul]
  · refine mul_nonneg ?_ (prodBdd_D2_nonneg hg hg₁ h0 h1 h2 hpos hneg hij z)
    have hA := mul_transpose_increment A i j
    have hB := mul_transpose_increment B i j
    have hsA : (A * A.transpose) j i = (A * A.transpose) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsB : (B * B.transpose) j i = (B * B.transpose) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hdA : (A * A.transpose) i i = (B * B.transpose) i i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; exact hvar i
    have hdA' : (A * A.transpose) j j = (B * B.transpose) j j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; exact hvar j
    simp only [Matrix.sub_apply]
    linarith [hinc i j]

lemma measurable_vmax_mulVec {κ : Type*} [Fintype κ] (A : Matrix (Fin p) κ ℝ) :
    Measurable fun x => vmax (A *ᵥ x) :=
  (continuous_vmax.comp (continuous_mulVec A)).measurable

/-- The smoothing step of Slepian's inequality: under the hypotheses of
`integral_prod_comp_mulVec_le` on the covariances, `P(max Y ≤ a) ≤ P(max X < b)` for `a < b`. -/
theorem measure_vmax_le_le_measure_vmax_lt (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hvar : ∀ i, ∑ k, A i k ^ 2 = ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) {a b : ℝ}
    (hab : a < b) :
    gaussPi κ₂ {y | vmax (B *ᵥ y) ≤ a} ≤ gaussPi κ₁ {x | vmax (A *ᵥ x) < b} := by
  set e := b - a with he
  have he0 : 0 < e := sub_pos.2 hab
  set g := smoothStep e (e - b)
  have hg : ∀ u, HasDerivAt g (stepD1 e (e - b) u) u := hasDerivAt_smoothStep e (e - b)
  have hg₁ : ∀ u, HasDerivAt (stepD1 e (e - b)) (stepD2 e (e - b) u) u :=
    hasDerivAt_smoothStepD1 e (e - b)
  have h0 : ∀ u, |g u| ≤ 1 := fun u => abs_le.2
    ⟨by linarith [smoothStep_nonneg e (e - b) u], smoothStep_le_one e (e - b) u⟩
  have hneg : ∀ u, stepD1 e (e - b) u ≤ 0 := fun u => by
    simp only [stepD1, neg_nonpos]
    exact div_nonneg (smoothTransition.monotone.deriv_nonneg) he0.le
  have key := integral_prod_comp_mulVec_le hg hg₁ h0 (abs_stepD1_le he0 (e - b))
    (abs_stepD2_le he0 (e - b)) (smoothStep_nonneg e (e - b)) hneg A B hvar hinc
  have hSY : MeasurableSet {y | vmax (B *ᵥ y) ≤ a} :=
    measurableSet_le (measurable_vmax_mulVec B) measurable_const
  have hSX : MeasurableSet {x | vmax (A *ᵥ x) < b} :=
    measurableSet_lt (measurable_vmax_mulVec A) measurable_const
  have hF := prodBdd (ι := Fin p) hg hg₁ h0 (abs_stepD1_le he0 (e - b))
    (abs_stepD2_le he0 (e - b))
  -- lower bound for the `Y` side
  have hY : (gaussPi κ₂).real {y | vmax (B *ᵥ y) ≤ a}
      ≤ ∫ y, ∏ i, g ((B *ᵥ y) i) ∂gaussPi κ₂ := by
    rw [← integral_indicator_one hSY]
    refine integral_mono ((integrable_const 1).indicator hSY) (hF.integrable_comp B) fun y => ?_
    by_cases hy : y ∈ {y | vmax (B *ᵥ y) ≤ a}
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      refine le_of_eq (Finset.prod_eq_one fun i _ => smoothStep_eq_one he0 ?_).symm
      have := le_vmax (B *ᵥ y) i
      simp only [mem_ofPred_eq] at hy
      linarith
    · rw [Set.indicator_of_notMem hy]
      exact Finset.prod_nonneg fun i _ => smoothStep_nonneg _ _ _
  -- upper bound for the `X` side
  have hX : ∫ x, ∏ i, g ((A *ᵥ x) i) ∂gaussPi κ₁
      ≤ (gaussPi κ₁).real {x | vmax (A *ᵥ x) < b} := by
    rw [← integral_indicator_one hSX]
    refine integral_mono (hF.integrable_comp A) ((integrable_const 1).indicator hSX) fun x => ?_
    by_cases hx : x ∈ {x | vmax (A *ᵥ x) < b}
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact Finset.prod_le_one₀ (fun i _ => smoothStep_nonneg _ _ _)
        fun i _ => smoothStep_le_one _ _ _
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A *ᵥ x)
      simp only [mem_ofPred_eq, not_lt] at hx
      change b ≤ Finset.univ.sup' _ (A *ᵥ x) at hx
      rw [hj] at hx
      refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ j) (smoothStep_eq_zero he0 ?_))
      linarith
  have hreal := (hY.trans key).trans hX
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- **Slepian's inequality** (vdV&W (2023), Proposition A.2.5, fourth assertion, p. 606, finite
index set). Let `X = Aξ`, `Y = Bη` be centered Gaussian vectors indexed by `Fin p` with
`E Xᵢ² = E Yᵢ²` and `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`. Then for every real `λ`,
`P(maxᵢ Xᵢ ≥ λ) ≤ P(maxᵢ Yᵢ ≥ λ)`.

Deviations: the book states `λ > 0` and cites Ledoux and Talagrand (1991), Corollary 3.12; here
every `λ` is allowed and the proof is Kahane's interpolation with product test functions
(`integral_prod_comp_mulVec_le`), smoothing and continuity of measures. -/
theorem measure_le_vmax_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hvar : ∀ i, ∑ k, A i k ^ 2 = ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (l : ℝ) :
    gaussPi κ₁ {x | l ≤ vmax (A *ᵥ x)} ≤ gaussPi κ₂ {y | l ≤ vmax (B *ᵥ y)} := by
  -- `P(max X ≥ l) ≤ P(max Y > a)` for every `a < l`
  have hstep : ∀ a, a < l → gaussPi κ₁ {x | l ≤ vmax (A *ᵥ x)}
      ≤ gaussPi κ₂ {y | a < vmax (B *ᵥ y)} := by
    intro a ha
    have h := measure_vmax_le_le_measure_vmax_lt A B hvar hinc ha
    have e1 : {x | l ≤ vmax (A *ᵥ x)} = {x | vmax (A *ᵥ x) < l}ᶜ := by ext; simp
    have e2 : {y | a < vmax (B *ᵥ y)} = {y | vmax (B *ᵥ y) ≤ a}ᶜ := by ext; simp
    rw [e1, e2, prob_compl_eq_one_sub (measurableSet_lt (measurable_vmax_mulVec A)
      measurable_const), prob_compl_eq_one_sub (measurableSet_le (measurable_vmax_mulVec B)
      measurable_const)]
    exact tsub_le_tsub_left h 1
  set s : ℕ → Set (κ₂ → ℝ) := fun n => {y | l - 1 / ((n : ℝ) + 1) < vmax (B *ᵥ y)}
  have hanti : Antitone s := fun m n hmn y hy => by
    simp only [s, mem_ofPred_eq] at hy ⊢
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hinter : (⋂ n, s n) = {y | l ≤ vmax (B *ᵥ y)} := by
    ext y
    simp only [s, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun h n => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := h n
      linarith
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [← hinter, hanti.measure_iInter (fun n => (measurableSet_lt measurable_const
    (measurable_vmax_mulVec B)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => hstep _ (by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

/-- **Slepian's inequality, strict form**: under the hypotheses of `measure_le_vmax_mulVec_le`,
`P(maxᵢ Xᵢ > λ) ≤ P(maxᵢ Yᵢ > λ)` for every real `λ`. -/
theorem measure_lt_vmax_mulVec_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hvar : ∀ i, ∑ k, A i k ^ 2 = ∑ k, B i k ^ 2)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (l : ℝ) :
    gaussPi κ₁ {x | l < vmax (A *ᵥ x)} ≤ gaussPi κ₂ {y | l < vmax (B *ᵥ y)} := by
  set s : ℕ → Set (κ₁ → ℝ) := fun n => {x | l + 1 / ((n : ℝ) + 1) ≤ vmax (A *ᵥ x)}
  have hmono : Monotone s := fun m n hmn x hx => by
    simp only [s, mem_ofPred_eq] at hx ⊢
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hunion : (⋃ n, s n) = {x | l < vmax (A *ᵥ x)} := by
    ext x
    simp only [s, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ?_⟩
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
  rw [← hunion, hmono.measure_iUnion]
  refine iSup_le fun n => (measure_le_vmax_mulVec_le A B hvar hinc _).trans
    (measure_mono fun y hy => ?_)
  simp only [mem_ofPred_eq] at hy ⊢
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

end Slepian

/-! ### Non-vacuity checks -/

section Examples

/-- Slepian's inequality applies non-trivially: `X = (Z, Z)` (perfectly correlated) against
`Y = (Z₁, Z₂)` (independent), both with unit variances. -/
example (l : ℝ) :
    gaussPi (Fin 1) {x | l ≤ vmax ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) *ᵥ x)}
      ≤ gaussPi (Fin 2) {y | l ≤ vmax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)} := by
  refine measure_le_vmax_mulVec_le _ _ (fun i => ?_) (fun i j => ?_) l
  · fin_cases i <;> simp [Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- `E maxᵢ |Xᵢ| ≤ 2 E maxᵢ |Yᵢ|` applies non-trivially: `X = (Z, Z)` against two independent
standard normals. -/
example :
    ∫ x, vmax (fun i => |((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) *ᵥ x) i|)
        ∂gaussPi (Fin 1)
      ≤ 2 * ∫ y, vmax (fun i => |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i|) ∂gaussPi (Fin 2) := by
  refine integral_vmax_abs_mulVec_le_two_mul _ _ (fun i => ?_) (fun i j => ?_)
  · fin_cases i <;> simp [Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- The deviation-range comparison applies non-trivially: `X = (Z, Z)` (range `0`) against two
independent standard normals. -/
example :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun st : Fin 2 × Fin 2 =>
        |((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) *ᵥ x) st.1
          - ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) *ᵥ x) st.2|) ∂gaussPi (Fin 1)
      ≤ ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun st : Fin 2 × Fin 2 =>
        |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) st.1
          - ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) st.2|) ∂gaussPi (Fin 2) := by
  refine integral_sup_abs_sub_mulVec_le _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- The strict form of Slepian's inequality applies non-trivially: `X = (Z, Z)` against two
independent standard normals. -/
example (l : ℝ) :
    gaussPi (Fin 1) {x | l < vmax ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) *ᵥ x)}
      ≤ gaussPi (Fin 2) {y | l < vmax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)} := by
  refine measure_lt_vmax_mulVec_le _ _ (fun i => ?_) (fun i j => ?_) l
  · fin_cases i <;> simp [Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

end Examples

end GaussianSlepian
end EmpiricalProcess
