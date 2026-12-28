/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.HoeffdingCombinatorialCLT
import EmpiricalProcess.Statistics.IndependenceBootstrap

/-!
# The permutation independence process

van der Vaart and Wellner (2023), §3.9 (pp. 516–517) and Problem 3.9.1 (p. 517). Let
`(X₁, Y₁), (X₂, Y₂), …` be i.i.d. pairs with law `H` on `𝒳 × 𝒴` and marginals `P`, `Q`; let
`ℙₙ`, `ℚₙ` be the empirical measures of the `Xᵢ` and of the `Yᵢ`. For a permutation `σ`
uniformly distributed on the permutations of `{1, …, n}` and independent of the data, the
permutation empirical measure is `ℍ̃ₙ = n⁻¹ ∑ᵢ δ_{(Xᵢ, Y_{σ i})}` and the permutation independence
process is `Z̃ₙ(f, g) = √n (ℍ̃ₙ − ℙₙ × ℚₙ)(f × g)` (`permIndepProc`). Problem 3.9.1 asserts that
if `𝓕 × 𝓖` is `H`-Donsker, then the finite-dimensional distributions of `Z̃ₙ` converge, given
`H^∞`-almost every sequence of pairs, to those of `ℤ_{P×Q}`, the limit of the independence
process under the product `P × Q`; its marginal at `(f₁ × g₁, …, f_d × g_d)` is the centered
normal law with covariance `(P fₖ fₗ − P fₖ P fₗ)(Q gₖ gₗ − Q gₖ Q gₗ)` (p. 514), i.e. the law of
`𝔾_{P×Q}` at the centered products `(fₖ − P fₖ) × (gₖ − Q gₖ)` (`centeredProdVec`).

## Main results

* `permIndepProc_eq_rankStat`: `Z̃ₙ(f, g) = n^{-1/2} ∑ᵢ (f(Xᵢ) − ℙₙ f)(g(Y_{σ i}) − ℚₙ g)`, a
  linear rank statistic.
* `covMatrix_centeredProdVec`: the covariance of the limit is
  `(P fₖ fₗ − P fₖ P fₗ)(Q gₖ gₗ − Q gₖ Q gₗ)` (p. 514).
* `ae_tendsto_dBL_permIndepLaw`: **Problem 3.9.1**, in the most general form: for any law `H`
  (null hypothesis or not), measurable `fₖ ∈ L₂(P)` and `gₖ ∈ L₂(Q)`, `k < d`, and almost every
  sequence of pairs, the law of `(Z̃ₙ(fₖ, gₖ))_{k<d}` given the data converges in the bounded
  Lipschitz distance to the centered normal law with covariance `covMatrix_centeredProdVec`.
* `ae_tendsto_dBL_permIndepLaw_canon`: the same on the canonical sample space `(𝒳 × 𝒴)^∞`.
* `ae_tendsto_dBL_permIndepLaw_example`: non-vacuity, with a non-degenerate limit, for a law
  `H` on `ℝ × ℝ` with dependent coordinates and one index pair (`d = 1`).
* `ae_tendsto_dBL_permIndepLaw_example_rankTwo`: non-vacuity of the joint statement, with two
  index pairs (`d = 2`, arrays of rank two) and a non-degenerate limit covariance
  `[[4/9, 16/9], [16/9, 676/81]]` (determinant `400/729`).

## Relation to the book

* The book assumes `𝓕 × 𝓖` to be `H`-Donsker. Only square integrability of the finitely many
  functions involved is needed (and used): `fₖ ∈ L₂(P)`, `gₖ ∈ L₂(Q)`. No independence of the
  coordinates is assumed: the limit is that of the independence process under `P × Q` for every
  `H`, as in the problem.
* **The book's hint is insufficient for the joint convergence.** The hint refers to the rank
  central limit theorem, Proposition A.5.3, which concerns rank statistics
  `∑ᵢ aᵢ b_{σ i}` with score arrays of rank one; it gives the convergence of each
  one-dimensional marginal `Z̃ₙ(f, g)`. By the Cramér–Wold device, the joint convergence of
  `(Z̃ₙ(fₖ, gₖ))_{k<d}` requires the linear combinations
  `∑ₖ tₖ Z̃ₙ(fₖ, gₖ) = n^{-1/2} ∑ᵢ c(i, σ i)`, `c(i, j) = ∑ₖ tₖ (fₖ(Xᵢ) − ℙₙ fₖ)(gₖ(Yⱼ) − ℚₙ gₖ)`,
  whose arrays have rank up to `d`; these are not, in general, rank statistics. (When all `gₖ`
  coincide, or all `fₖ` coincide, the array has rank one and Cramér–Wold with Proposition A.5.3
  suffices.) The proof here uses
  Hoeffding's combinatorial central limit theorem for general arrays
  (`tendsto_combCharFun_of_lindeberg` in `EmpiricalProcess.Statistics.HoeffdingCombinatorialCLT`),
  with the cross-term condition discharged by the bounded rank
  (`avg_perm_abs_combCross_le_of_lowRank`).
  The hint is insufficient, not an error in the claim: the problem's assertion is correct.
* The Lindeberg condition is checked almost surely by the envelope argument of the proof of
  Theorem 3.9.3 (`ae_tendsto_lindeberg_prodEmp`) for the envelopes `∑ₖ |fₖ| + 1` and
  `∑ₖ |gₖ| + 1`; the second moments by the strong law of large numbers.
* Pairwise independence of the pairs suffices.

## Not formalized

* The conditional weak convergence of the whole process `Z̃ₙ` in `ℓ^∞(𝓕 × 𝓖)` (the paragraph
  before the problems on p. 517: "the conclusions of Theorem 3.9.3 [...] carry over to the
  permutation independence process"). The permutation test of independence for finitely many
  index pairs (convergence of the critical values) is in
  `EmpiricalProcess.Statistics.PermutationIndependenceTest`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped RealInnerProductSpace Matrix

section Def

variable {𝒳 𝒴 : Type*}

/-- **The permutation independence process** at `f × g` (p. 517):
`Z̃ₙ(f, g) = √n (ℍ̃ₙ − ℙₙ × ℚₙ)(f × g)` with `ℍ̃ₙ = n⁻¹ ∑ᵢ δ_{(xᵢ, y_{σ i})}`. -/
noncomputable def permIndepProc {n : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴) (f : 𝒳 → ℝ)
    (g : 𝒴 → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f (x i) * g (y (σ i)) -
    ((n : ℝ)⁻¹ * ∑ i, f (x i)) * ((n : ℝ)⁻¹ * ∑ j, g (y j)))

/-- The vector `(Z̃ₙ(fₖ, gₖ))_{k<d}`. -/
noncomputable def permIndepVec {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴) (f : Fin d → 𝒳 → ℝ)
    (g : Fin d → 𝒴 → ℝ) (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => permIndepProc x y (f k) (g k) σ

/-- The law of `(Z̃ₙ(fₖ, gₖ))_{k<d}` given the data, for `σ` uniform on the permutations. -/
noncomputable def permIndepLaw {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  unifLaw (permIndepVec x y f g)

/-- **The permutation independence process is a linear rank statistic**:
`Z̃ₙ(f, g) = n^{-1/2} ∑ᵢ (f(xᵢ) − ℙₙ f)(g(y_{σ i}) − ℚₙ g)`. -/
theorem permIndepProc_eq_rankStat {n : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴) (f : 𝒳 → ℝ)
    (g : 𝒴 → ℝ) (σ : Equiv.Perm (Fin n)) :
    permIndepProc x y f g σ = (√(n : ℝ))⁻¹ *
      rankStat (centeredScores fun i => f (x i)) (centeredScores fun i => g (y i)) σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [permIndepProc]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← rankStat_sub_eq]
  simp only [permIndepProc, rankStat, scoreMean]
  have hsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn0.le).symm
  set s := √(n : ℝ) with hs
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  rw [hsq]
  field_simp

/-- The centered product vector `((fₖ − Pfₖ) × (gₖ − Qgₖ))_{k<d}`, with the means taken under
the marginals of `H`. -/
noncomputable def centeredProdVec [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {d : ℕ}
    (H : Measure (𝒳 × 𝒴)) (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) (z : 𝒳 × 𝒴) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => (f k z.1 - ∫ w, f k w.1 ∂H) * (g k z.2 - ∫ w, g k w.2 ∂H)

end Def

section Covariance

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {d : ℕ} {f : Fin d → 𝒳 → ℝ} {g : Fin d → 𝒴 → ℝ}

omit [IsProbabilityMeasure H] in
private theorem integral_map_fst_eq (φ : 𝒳 → ℝ) (hφ : Measurable φ) :
    ∫ x, φ x ∂(H.map Prod.fst) = ∫ z, φ z.1 ∂H :=
  integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable

omit [IsProbabilityMeasure H] in
private theorem integral_map_snd_eq (ψ : 𝒴 → ℝ) (hψ : Measurable ψ) :
    ∫ y, ψ y ∂(H.map Prod.snd) = ∫ z, ψ z.2 ∂H :=
  integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable

/-- The coordinates of the centered product vector are square integrable under `P × Q`. -/
theorem memLp_centeredProdVec (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hf2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => f k z.1) 2 H)
    (hg2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => g k z.2) 2 H) :
    MemLp (centeredProdVec H f g) 2 ((H.map Prod.fst).prod (H.map Prod.snd)) := by
  refine MemLp.of_eval_piLp fun k => ?_
  have hmf : Measurable fun x : 𝒳 => f k x - ∫ w, f k w.1 ∂H := (hf k).sub_const _
  have hmg : Measurable fun y : 𝒴 => g k y - ∫ w, g k w.2 ∂H := (hg k).sub_const _
  have hP : MemLp (fun x : 𝒳 => f k x - ∫ w, f k w.1 ∂H) 2 (H.map Prod.fst) :=
    ((memLp_map_measure_iff (hf k).aestronglyMeasurable measurable_fst.aemeasurable).2
      (hf2 k)).sub (memLp_const _)
  have hQ : MemLp (fun y : 𝒴 => g k y - ∫ w, g k w.2 ∂H) 2 (H.map Prod.snd) :=
    ((memLp_map_measure_iff (hg k).aestronglyMeasurable measurable_snd.aemeasurable).2
      (hg2 k)).sub (memLp_const _)
  have hmeas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 => (f k z.1 - ∫ w, f k w.1 ∂H) *
      (g k z.2 - ∫ w, g k w.2 ∂H)) ((H.map Prod.fst).prod (H.map Prod.snd)) :=
    ((hmf.comp measurable_fst).mul (hmg.comp measurable_snd)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have := hP.integrable_sq.mul_prod hQ.integrable_sq
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only
  ring

/-- **The covariance of the limit of the permutation independence process** (p. 514): under
`P × Q`, the centered products have covariances
`(P fₖ fₗ − P fₖ P fₗ)(Q gₖ gₗ − Q gₖ Q gₗ)`. -/
theorem covMatrix_centeredProdVec (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hf2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => f k z.1) 2 H)
    (hg2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => g k z.2) 2 H) (k l : Fin d) :
    covMatrix ((H.map Prod.fst).prod (H.map Prod.snd)) (centeredProdVec H f g) k l =
      (∫ z, f k z.1 * f l z.1 ∂H - (∫ z, f k z.1 ∂H) * ∫ z, f l z.1 ∂H) *
        (∫ z, g k z.2 * g l z.2 ∂H - (∫ z, g k z.2 ∂H) * ∫ z, g l z.2 ∂H) := by
  have : IsProbabilityMeasure (H.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (H.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  set F : Fin d → 𝒳 → ℝ := fun k x => f k x - ∫ w, f k w.1 ∂H with hF
  set G : Fin d → 𝒴 → ℝ := fun k y => g k y - ∫ w, g k w.2 ∂H with hG
  have hFm : ∀ k, Measurable (F k) := fun k => (hf k).sub_const _
  have hGm : ∀ k, Measurable (G k) := fun k => (hg k).sub_const _
  have hmF : ∀ k, ∫ x, F k x ∂(H.map Prod.fst) = 0 := by
    intro k
    rw [integral_map_fst_eq _ (hFm k)]
    simp only [hF]
    rw [integral_sub ((hf2 k).integrable one_le_two) (integrable_const _)]
    simp
  have hE : ∀ k, ∫ z, F k z.1 * G k z.2 ∂((H.map Prod.fst).prod (H.map Prod.snd)) = 0 := by
    intro k
    rw [integral_prod_mul (F k) (G k), hmF k, zero_mul]
  change cov[fun z => F k z.1 * G k z.2, fun z => F l z.1 * G l z.2;
    (H.map Prod.fst).prod (H.map Prod.snd)] = _
  rw [covariance, hE k, hE l]
  simp only [sub_zero]
  have hprod : ∫ z, F k z.1 * G k z.2 * (F l z.1 * G l z.2)
      ∂((H.map Prod.fst).prod (H.map Prod.snd)) =
      (∫ x, F k x * F l x ∂(H.map Prod.fst)) * ∫ y, G k y * G l y ∂(H.map Prod.snd) := by
    rw [← integral_prod_mul]
    congr 1
    funext z
    ring
  rw [hprod, integral_map_fst_eq (fun x => F k x * F l x) ((hFm k).mul (hFm l)),
    integral_map_snd_eq (fun y => G k y * G l y) ((hGm k).mul (hGm l))]
  have c1 : ∫ z, F k z.1 * F l z.1 ∂H = cov[fun z => f k z.1, fun z => f l z.1; H] := rfl
  have c2 : ∫ z, G k z.2 * G l z.2 ∂H = cov[fun z => g k z.2, fun z => g l z.2; H] := rfl
  rw [c1, c2, covariance_eq_sub (hf2 k) (hf2 l), covariance_eq_sub (hg2 k) (hg2 l)]
  rfl

end Covariance

section Algebra

variable {n d : ℕ}

/-- `n⁻¹ ∑ᵢ (uᵢ − ū)(wᵢ − w̄) = n⁻¹ ∑ᵢ uᵢ wᵢ − ū w̄`. -/
theorem inv_mul_sum_centeredScores_mul (u w : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, centeredScores u i * centeredScores w i =
      (n : ℝ)⁻¹ * ∑ i, u i * w i - ((n : ℝ)⁻¹ * ∑ i, u i) * ((n : ℝ)⁻¹ * ∑ i, w i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : ∀ i, centeredScores u i * centeredScores w i =
      u i * w i - scoreMean w * u i - scoreMean u * w i + scoreMean u * scoreMean w := by
    intro i
    simp only [centeredScores]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, scoreMean]
  field_simp
  ring

/-- `∑ᵢ ∑ⱼ (∑_p α_p(i) β_p(j))² = ∑_{p,q} (∑ᵢ α_p(i) α_q(i)) (∑ⱼ β_p(j) β_q(j))`. -/
theorem sum_sum_sum_mul_sq (α β : Fin d → Fin n → ℝ) :
    ∑ i, ∑ j, (∑ p, α p i * β p j) ^ 2 =
      ∑ p, ∑ q, (∑ i, α p i * α q i) * (∑ j, β p j * β q j) := by
  simp only [sq, Finset.sum_mul_sum]
  calc ∑ i, ∑ j, ∑ p, ∑ q, α p i * β p j * (α q i * β q j)
      = ∑ i, ∑ p, ∑ q, ∑ j, α p i * β p j * (α q i * β q j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ i, ∑ j, α p i * β p j * (α q i * β q j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A truncated square is dominated by the truncated square of a dominating variable: if
`|x| ≤ L y` with `L > 0`, then `x² 1{|x| > θ} ≤ L² y² 1{|y| > θ/L}`. -/
private theorem ite_sq_le_of_abs_le {x y L θ : ℝ} (hL : 0 < L) (hxy : |x| ≤ L * y) :
    (if θ < |x| then x ^ 2 else 0) ≤ L ^ 2 * (if θ / L < |y| then y ^ 2 else 0) := by
  have hy : 0 ≤ y := by
    have := abs_nonneg x
    by_contra h
    push Not at h
    nlinarith
  by_cases h : θ < |x|
  · have h' : θ / L < |y| := by
      rw [abs_of_nonneg hy, div_lt_iff₀ hL]
      linarith [mul_comm L y]
    simp only [h, h', ↓reduceIte]
    have : x ^ 2 ≤ (L * y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
    nlinarith [this]
  · simp only [h, ↓reduceIte]
    split_ifs <;> positivity

variable {𝒳 𝒴 : Type*}

/-- The pairing of `(Z̃ₙ(fₖ, gₖ))_k` with `t` is `n^{-1/2}` times the combinatorial statistic
of the array `c(i, j) = ∑ₖ tₖ (fₖ(xᵢ) − ℙₙ fₖ)(gₖ(yⱼ) − ℚₙ gₖ)`. -/
theorem inner_permIndepVec (x : Fin n → 𝒳) (y : Fin n → 𝒴) (f : Fin d → 𝒳 → ℝ)
    (g : Fin d → 𝒴 → ℝ) (σ : Equiv.Perm (Fin n)) (t : EuclideanSpace ℝ (Fin d)) :
    ⟪permIndepVec x y f g σ, t⟫ = 1 / √(n : ℝ) * combStat (fun i j => ∑ p,
      (t p * centeredScores (fun i => f p (x i)) i) * centeredScores (fun i => g p (y i)) j) σ := by
  simp only [permIndepVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    permIndepProc_eq_rankStat, rankStat, combStat, Finset.mul_sum, one_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring_nf

end Algebra

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {Z : ℕ → Ω → 𝒳 × 𝒴}

/-- **Problem 3.9.1** (van der Vaart and Wellner (2023), p. 517), in the most general form:
let `(X₀, Y₀), (X₁, Y₁), …` be pairwise independent and identically distributed with law `H`
on `𝒳 × 𝒴` (any `H`; independence of the coordinates is not assumed), and let `fₖ ∈ L₂(P)` and
`gₖ ∈ L₂(Q)`, `k < d`, be measurable, `P`, `Q` the marginals of `H`. For almost every `ω`, the
conditional law of `(Z̃ₙ(fₖ, gₖ))_{k<d}`, `Z̃ₙ = √n (ℍ̃ₙ − ℙₙ × ℚₙ)` the permutation
independence process of the first `n` pairs, converges in the bounded Lipschitz distance to the
centered normal law whose covariance is that of the centered products
`(fₖ − P fₖ) × (gₖ − Q gₖ)` under `P × Q`, i.e. `(P fₖ fₗ − P fₖ P fₗ)(Q gₖ gₗ − Q gₖ Q gₗ)`
(`covMatrix_centeredProdVec`): the marginal of the limit `ℤ_{P×Q}` of the independence process
under `P × Q`.

Compared with the book: the book assumes `𝓕 × 𝓖` to be `H`-Donsker; only the square
integrability of the finitely many `fₖ`, `gₖ` is used. The book's hint (the rank central limit
theorem, Proposition A.5.3) covers one coordinate at a time; the joint limit uses Hoeffding's
combinatorial central limit theorem (`tendsto_combCharFun_of_lindeberg`). -/
theorem ae_tendsto_dBL_permIndepLaw (hZ : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {d : ℕ} {f : Fin d → 𝒳 → ℝ}
    {g : Fin d → 𝒴 → ℝ} (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hf2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => f k z.1) 2 (μ.map (Z 0)))
    (hg2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => g k z.2) 2 (μ.map (Z 0))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => dBL (permIndepLaw (fun i : Fin n => (Z i ω).1)
        (fun i : Fin n => (Z i ω).2) f g)
      (multivariateGaussian 0 (covMatrix (((μ.map (Z 0)).map Prod.fst).prod
        ((μ.map (Z 0)).map Prod.snd)) (centeredProdVec (μ.map (Z 0)) f g)))) atTop (𝓝 0) := by
  set H := μ.map (Z 0) with hH
  have : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 inferInstance
  -- envelopes for the Lindeberg condition
  set F' : 𝒳 → ℝ := fun x => ∑ k, |f k x| + 1 with hF'
  set G' : 𝒴 → ℝ := fun y => ∑ k, |g k y| + 1 with hG'
  have hF'm : Measurable F' := (Finset.measurable_sum _ fun k _ =>
    (continuous_abs.measurable.comp (hf k) : Measurable fun x => |f k x|)).add_const 1
  have hG'm : Measurable G' := (Finset.measurable_sum _ fun k _ =>
    (continuous_abs.measurable.comp (hg k) : Measurable fun y => |g k y|)).add_const 1
  have hF'2 : Integrable (fun z : 𝒳 × 𝒴 => F' z.1 ^ 2) H := by
    have h : MemLp (fun z : 𝒳 × 𝒴 => F' z.1) 2 H :=
      (memLp_finsetSum _ fun k _ => (hf2 k).abs).add (memLp_const 1)
    exact h.integrable_sq
  have hG'2 : Integrable (fun z : 𝒳 × 𝒴 => G' z.2 ^ 2) H := by
    have h : MemLp (fun z : 𝒳 × 𝒴 => G' z.2) 2 H :=
      (memLp_finsetSum _ fun k _ => (hg2 k).abs).add (memLp_const 1)
    exact h.integrable_sq
  -- the almost sure limits
  have hm1 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f k (Z i ω).1)
      atTop (𝓝 (∫ z, f k z.1 ∂H)) :=
    ae_all_iff.2 fun k => ae_tendsto_mean_comp (g := fun z => f k z.1) hZ hind hid
      ((hf k).comp measurable_fst) ((hf2 k).integrable one_le_two)
  have hm2 : ∀ᵐ ω ∂μ, ∀ k l, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i : Fin n, f k (Z i ω).1 * f l (Z i ω).1) atTop (𝓝 (∫ z, f k z.1 * f l z.1 ∂H)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_tendsto_mean_comp
      (g := fun z => f k z.1 * f l z.1) hZ hind hid
      (((hf k).comp measurable_fst).mul ((hf l).comp measurable_fst))
      ((hf2 k).integrable_mul (hf2 l))
  have hm3 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, g k (Z i ω).2)
      atTop (𝓝 (∫ z, g k z.2 ∂H)) :=
    ae_all_iff.2 fun k => ae_tendsto_mean_comp (g := fun z => g k z.2) hZ hind hid
      ((hg k).comp measurable_snd) ((hg2 k).integrable one_le_two)
  have hm4 : ∀ᵐ ω ∂μ, ∀ k l, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i : Fin n, g k (Z i ω).2 * g l (Z i ω).2) atTop (𝓝 (∫ z, g k z.2 * g l z.2 ∂H)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_tendsto_mean_comp
      (g := fun z => g k z.2 * g l z.2) hZ hind hid
      (((hg k).comp measurable_snd).mul ((hg l).comp measurable_snd))
      ((hg2 k).integrable_mul (hg2 l))
  have hm5 := ae_tendsto_lindeberg_prodEmp hZ hind hid hF'm hG'm hF'2 hG'2
  have hS := posSemidef_covMatrix (memLp_centeredProdVec hf hg hf2 hg2)
  filter_upwards [hm1, hm2, hm3, hm4, hm5] with ω h1 h2 h3 h4 h5
  refine tendsto_dBL_of_tendsto_charFun
    (Eventually.of_forall fun n => isProbabilityMeasure_unifLaw _) fun t => ?_
  -- the scores and the array
  set a : ∀ n : ℕ, Fin d → Fin n → ℝ := fun n k => centeredScores fun i : Fin n => f k (Z i ω).1
    with ha
  set b : ∀ n : ℕ, Fin d → Fin n → ℝ := fun n k => centeredScores fun i : Fin n => g k (Z i ω).2
    with hb
  set c : ∀ n : ℕ, Fin n → Fin n → ℝ := fun n i j => ∑ p, (t p * a n p i) * b n p j with hc
  have hchar : ∀ n : ℕ, charFun (permIndepLaw (fun i : Fin n => (Z i ω).1)
      (fun i : Fin n => (Z i ω).2) f g) t = combCharFun (c n) (1 / √(n : ℝ)) := by
    intro n
    rw [permIndepLaw, charFun_unifLaw, combCharFun, Fintype.card_perm, Fintype.card_fin]
    apply congrArg (fun z : ℂ => (n.factorial : ℂ)⁻¹ * z)
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [inner_permIndepVec]
  -- the covariances of the scores
  set CP : Fin d → Fin d → ℝ := fun p q =>
    ∫ z, f p z.1 * f q z.1 ∂H - (∫ z, f p z.1 ∂H) * ∫ z, f q z.1 ∂H with hCP
  set CQ : Fin d → Fin d → ℝ := fun p q =>
    ∫ z, g p z.2 * g q z.2 ∂H - (∫ z, g p z.2 ∂H) * ∫ z, g q z.2 ∂H with hCQ
  have hA : ∀ p q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n p i * a n q i) atTop
      (𝓝 (CP p q)) := by
    intro p q
    refine (((h2 p q).sub ((h1 p).mul (h1 q)))).congr fun n => ?_
    simp only [ha]
    rw [inv_mul_sum_centeredScores_mul]
  have hB : ∀ p q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, b n p i * b n q i) atTop
      (𝓝 (CQ p q)) := by
    intro p q
    refine (((h4 p q).sub ((h3 p).mul (h3 q)))).congr fun n => ?_
    simp only [hb]
    rw [inv_mul_sum_centeredScores_mul]
  set v : ℝ := ∑ p, ∑ q, t p * t q * (CP p q * CQ p q) with hv
  -- the hypotheses of the combinatorial central limit theorem
  have hrow : ∀ n : ℕ, ∀ i, ∑ k, c n i k = 0 := by
    intro n i
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, hb]
    simp only [sum_centeredScores, mul_zero]
  have hcol : ∀ n : ℕ, ∀ k, ∑ i, c n i k = 0 := by
    intro n k
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ha]
    simp only [sum_centeredScores, mul_zero, zero_mul]
  have hvt : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, c n i k ^ 2) atTop (𝓝 v) := by
    have hlim : Tendsto (fun n : ℕ => ∑ p, ∑ q, t p * t q *
        (((n : ℝ)⁻¹ * ∑ i, a n p i * a n q i) * ((n : ℝ)⁻¹ * ∑ j, b n p j * b n q j)))
        atTop (𝓝 v) :=
      tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
        ((hA p q).mul (hB p q)).const_mul _
    refine hlim.congr fun n => ?_
    simp only [hc]
    rw [sum_sum_sum_mul_sq (fun p i => t p * a n p i) (b n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : ∑ i, t p * a n p i * (t q * a n q i) = t p * t q * ∑ i, a n p i * a n q i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring
  -- the Lindeberg condition
  have hF'1 : ∀ x, 1 ≤ F' x := fun x => by
    simp only [hF']
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (f k x)
    linarith
  have hG'1 : ∀ y, 1 ≤ G' y := fun y => by
    simp only [hG']
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (g k y)
    linarith
  have hF'le : ∀ p x, |f p x| ≤ F' x := fun p x => by
    simp only [hF']
    have := Finset.single_le_sum (f := fun k => |f k x|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ p)
    linarith
  have hG'le : ∀ p y, |g p y| ≤ G' y := fun p y => by
    simp only [hG']
    have := Finset.single_le_sum (f := fun k => |g k y|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ p)
    linarith
  have hL : ∀ ε > 0, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      combLindSum (c n) (ε * √(n : ℝ))) atTop (𝓝 0) := by
    intro ε hε
    set M : ℝ := ∑ p, (|∫ z, f p z.1 ∂H| + 1) with hM
    set M' : ℝ := ∑ p, (|∫ z, g p z.2 ∂H| + 1) with hM'
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ => by positivity
    have hM'0 : 0 ≤ M' := Finset.sum_nonneg fun p _ => by positivity
    set L : ℝ := (∑ p, |t p| + 1) * (M + 1) * (M' + 1) with hLdef
    have hT0 : 0 ≤ ∑ p, |t p| := Finset.sum_nonneg fun p _ => abs_nonneg _
    have hL0 : 0 < L := by positivity
    have hev1 : ∀ᶠ n : ℕ in atTop, ∀ p, |(n : ℝ)⁻¹ * ∑ i : Fin n, f p (Z i ω).1| ≤ M := by
      have : ∀ p, ∀ᶠ n : ℕ in atTop,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, f p (Z i ω).1| ≤ |∫ z, f p z.1 ∂H| + 1 := by
        intro p
        filter_upwards [(h1 p).eventually (Metric.ball_mem_nhds _ one_pos)] with n hn
        rw [Real.dist_eq] at hn
        have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i : Fin n, f p (Z i ω).1)
          (∫ z, f p z.1 ∂H)
        linarith
      filter_upwards [Filter.eventually_all.2 this] with n hn p
      exact (hn p).trans (Finset.single_le_sum (f := fun p => |∫ z, f p z.1 ∂H| + 1)
        (fun q _ => by positivity) (Finset.mem_univ p))
    have hev2 : ∀ᶠ n : ℕ in atTop, ∀ p, |(n : ℝ)⁻¹ * ∑ i : Fin n, g p (Z i ω).2| ≤ M' := by
      have : ∀ p, ∀ᶠ n : ℕ in atTop,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, g p (Z i ω).2| ≤ |∫ z, g p z.2 ∂H| + 1 := by
        intro p
        filter_upwards [(h3 p).eventually (Metric.ball_mem_nhds _ one_pos)] with n hn
        rw [Real.dist_eq] at hn
        have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i : Fin n, g p (Z i ω).2)
          (∫ z, g p z.2 ∂H)
        linarith
      filter_upwards [Filter.eventually_all.2 this] with n hn p
      exact (hn p).trans (Finset.single_le_sum (f := fun p => |∫ z, g p z.2 ∂H| + 1)
        (fun q _ => by positivity) (Finset.mem_univ p))
    have hlim := (h5 (ε / L) (by positivity)).const_mul (L ^ 2)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (combLindSum_nonneg _ _)) ?_ hlim
    filter_upwards [hev1, hev2] with n hn1 hn2
    have hab : ∀ p i, |a n p i| ≤ (M + 1) * F' (Z i ω).1 := by
      intro p i
      simp only [ha, centeredScores, scoreMean]
      have h1' := hF'le p (Z i ω).1
      have h1'' := hF'1 (Z i ω).1
      calc |f p (Z i ω).1 - (n : ℝ)⁻¹ * ∑ j : Fin n, f p (Z j ω).1|
          ≤ |f p (Z i ω).1| + |(n : ℝ)⁻¹ * ∑ j : Fin n, f p (Z j ω).1| := abs_sub _ _
        _ ≤ F' (Z i ω).1 + M := add_le_add h1' (hn1 p)
        _ ≤ (M + 1) * F' (Z i ω).1 := by nlinarith
    have hbb : ∀ p j, |b n p j| ≤ (M' + 1) * G' (Z j ω).2 := by
      intro p j
      simp only [hb, centeredScores, scoreMean]
      have h1' := hG'le p (Z j ω).2
      have h1'' := hG'1 (Z j ω).2
      calc |g p (Z j ω).2 - (n : ℝ)⁻¹ * ∑ i : Fin n, g p (Z i ω).2|
          ≤ |g p (Z j ω).2| + |(n : ℝ)⁻¹ * ∑ i : Fin n, g p (Z i ω).2| := abs_sub _ _
        _ ≤ G' (Z j ω).2 + M' := add_le_add h1' (hn2 p)
        _ ≤ (M' + 1) * G' (Z j ω).2 := by nlinarith
    have hcb : ∀ i j, |c n i j| ≤ L * (F' (Z i ω).1 * G' (Z j ω).2) := by
      intro i j
      have hK : 0 ≤ (M + 1) * F' (Z i ω).1 * ((M' + 1) * G' (Z j ω).2) := by
        have := hF'1 (Z i ω).1
        have := hG'1 (Z j ω).2
        positivity
      calc |c n i j| = |∑ p, t p * a n p i * b n p j| := rfl
        _ ≤ ∑ p, |t p| * ((M + 1) * F' (Z i ω).1) * ((M' + 1) * G' (Z j ω).2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hab p i) (abs_nonneg _)) (hbb p j)
              (abs_nonneg _) (by positivity)
        _ = (∑ p, |t p|) * ((M + 1) * F' (Z i ω).1 * ((M' + 1) * G' (Z j ω).2)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (∑ p, |t p| + 1) * ((M + 1) * F' (Z i ω).1 * ((M' + 1) * G' (Z j ω).2)) :=
            mul_le_mul_of_nonneg_right (by linarith) hK
        _ = L * (F' (Z i ω).1 * G' (Z j ω).2) := by rw [hLdef]; ring
    calc ((n : ℝ) ^ 2)⁻¹ * combLindSum (c n) (ε * √(n : ℝ))
        ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, L ^ 2 *
          (if ε / L * √(n : ℝ) < |F' (Z i ω).1 * G' (Z j ω).2| then
            F' (Z i ω).1 ^ 2 * G' (Z j ω).2 ^ 2 else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have := ite_sq_le_of_abs_le (θ := ε * √(n : ℝ)) hL0 (hcb i j)
          rwa [mul_div_right_comm, mul_pow (F' (Z i ω).1) (G' (Z j ω).2)] at this
      _ = L ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          (if ε / L * √(n : ℝ) < |F' (Z i ω).1 * G' (Z j ω).2| then
            F' (Z i ω).1 ^ 2 * G' (Z j ω).2 ^ 2 else 0)) := by
          simp only [← Finset.mul_sum]
          ring
  -- the cross term
  have hV : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * ((n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), |combCross (c n) σ|)) atTop (𝓝 0) := by
    set A : ℕ → ℝ := fun n => ∑ p, t p ^ 2 * ((n : ℝ)⁻¹ * ∑ i, a n p i * a n p i) with hAdef
    set B : ℕ → ℝ := fun n => ∑ p, (n : ℝ)⁻¹ * ∑ i, b n p i * b n p i with hBdef
    have hAt : Tendsto A atTop (𝓝 (∑ p, t p ^ 2 * CP p p)) :=
      tendsto_finsetSum _ fun p _ => (hA p p).const_mul _
    have hBt : Tendsto B atTop (𝓝 (∑ p, CQ p p)) := tendsto_finsetSum _ fun p _ => hB p p
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1)
        tendsto_natCast_atTop_atTop |>.congr fun k => by ring)
    have hlim := (hAt.mul hBt).mul hinv
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => abs_nonneg _))) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hbd := avg_perm_abs_combCross_le_of_lowRank hn (fun p i => t p * a n p i) (b n)
      (fun p => sum_centeredScores _)
    have e1 : ∀ p, ∑ i, (t p * a n p i) ^ 2 = t p ^ 2 * ∑ i, a n p i * a n p i := fun p => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ p, ∑ k, b n p k ^ 2 = ∑ k, b n p k * b n p k := fun p =>
      Finset.sum_congr rfl fun k _ => sq _
    simp only [e1, e2] at hbd
    calc ((n : ℝ) ^ 2)⁻¹ * ((n.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), |combCross (c n) σ|)
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((∑ p, t p ^ 2 * ∑ i, a n p i * a n p i) *
          (∑ p, ∑ k, b n p k * b n p k) / (n - 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = A n * B n * ((n : ℝ) - 1)⁻¹ := by
          have e3 : A n = (n : ℝ)⁻¹ * ∑ p, t p ^ 2 * ∑ i, a n p i * a n p i := by
            simp only [hAdef, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring_nf
          have e4 : B n = (n : ℝ)⁻¹ * ∑ p, ∑ i, b n p i * b n p i := by
            simp only [hBdef, Finset.mul_sum]
          rw [e3, e4]
          field_simp
  -- conclusion
  have hcf := tendsto_combCharFun_of_lindeberg (l := atTop) (N := fun n : ℕ => n) tendsto_id c
    (Eventually.of_forall hrow) (Eventually.of_forall hcol) hvt hL hV 1
  have hquad : t ⬝ᵥ covMatrix ((H.map Prod.fst).prod (H.map Prod.snd))
      (centeredProdVec H f g) *ᵥ t = v := by
    simp only [dotProduct, Matrix.mulVec, covMatrix_centeredProdVec hf hg hf2 hg2, hv, hCP, hCQ,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hlimeq : charFun (multivariateGaussian 0 (covMatrix ((H.map Prod.fst).prod
      (H.map Prod.snd)) (centeredProdVec H f g))) t = (Real.exp (-(v * 1 ^ 2 / 2)) : ℂ) := by
    rw [charFun_multivariateGaussian hS, hquad, inner_zero_right]
    push_cast
    congr 1
    ring
  rw [hlimeq]
  exact hcf.congr fun n => (hchar n).symm

end Main

section Canonical

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Problem 3.9.1 on the canonical sample space** `(𝒳 × 𝒴)^∞` with i.i.d. coordinates of
law `H` (`ae_tendsto_dBL_permIndepLaw` with `Zᵢ` the coordinates). -/
theorem ae_tendsto_dBL_permIndepLaw_canon (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H]
    {d : ℕ} {f : Fin d → 𝒳 → ℝ} {g : Fin d → 𝒴 → ℝ} (hf : ∀ k, Measurable (f k))
    (hg : ∀ k, Measurable (g k)) (hf2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => f k z.1) 2 H)
    (hg2 : ∀ k, MemLp (fun z : 𝒳 × 𝒴 => g k z.2) 2 H) :
    ∀ᵐ ω ∂canonLaw H, Tendsto (fun n : ℕ => dBL (permIndepLaw
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2) f g)
      (multivariateGaussian 0 (covMatrix ((H.map Prod.fst).prod (H.map Prod.snd))
        (centeredProdVec H f g)))) atTop (𝓝 0) := by
  have hmap : (canonLaw H).map (canonSample 0) = H := map_canonSample H 0
  have h := ae_tendsto_dBL_permIndepLaw (μ := canonLaw H) measurable_canonSample
    (fun i j hij => (iIndepFun_canonSample H).indepFun hij) (identDistrib_canonSample H) hf hg
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hg2)
  rwa [hmap] at h

end Canonical

section Example

/-- A law on `ℝ × ℝ` with perfectly dependent coordinates: `(δ_{(0,0)} + δ_{(1,1)})/2`. -/
noncomputable def permIndepExampleLaw : Measure (ℝ × ℝ) :=
  (2 : ENNReal)⁻¹ • (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((1 : ℝ), (1 : ℝ)))

instance : IsProbabilityMeasure permIndepExampleLaw := by
  refine ⟨?_⟩
  simp only [permIndepExampleLaw, _root_.smul_apply, _root_.add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The indicator of `(1/2, ∞)`. -/
noncomputable def permIndepExampleIndicator (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (1 / 2 : ℝ)) (fun _ => (1 : ℝ)) x

theorem measurable_permIndepExampleIndicator : Measurable permIndepExampleIndicator :=
  measurable_const.indicator measurableSet_Ioi

theorem abs_permIndepExampleIndicator_le (x : ℝ) : |permIndepExampleIndicator x| ≤ 1 := by
  simp only [permIndepExampleIndicator, Set.indicator]
  split_ifs <;> norm_num

theorem integral_permIndepExampleLaw (φ : ℝ × ℝ → ℝ) :
    ∫ z, φ z ∂permIndepExampleLaw = (φ (0, 0) + φ (1, 1)) / 2 := by
  rw [permIndepExampleLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem memLp_permIndepExampleIndicator_fst :
    MemLp (fun z : ℝ × ℝ => permIndepExampleIndicator z.1) 2 permIndepExampleLaw :=
  MemLp.of_bound (measurable_permIndepExampleIndicator.comp measurable_fst).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_permIndepExampleIndicator_le _)

theorem memLp_permIndepExampleIndicator_snd :
    MemLp (fun z : ℝ × ℝ => permIndepExampleIndicator z.2) 2 permIndepExampleLaw :=
  MemLp.of_bound (measurable_permIndepExampleIndicator.comp measurable_snd).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_permIndepExampleIndicator_le _)

/-- **Non-vacuity of Problem 3.9.1** (`ae_tendsto_dBL_permIndepLaw_canon`), with a
non-degenerate limit and dependent coordinates: under `H = (δ_{(0,0)} + δ_{(1,1)})/2` (so
`X = Y` almost surely, `H ≠ P × Q`) and `f = g = 1_{(1/2, ∞)}`, every hypothesis holds, and
for almost every sequence the conditional law of `Z̃ₙ(f, g)` converges to the centered normal
law with variance `Var_P f · Var_Q g = 1/16`. -/
theorem ae_tendsto_dBL_permIndepLaw_example :
    (∀ᵐ ω ∂canonLaw permIndepExampleLaw, Tendsto (fun n : ℕ => dBL (permIndepLaw
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2)
        (fun _ : Fin 1 => permIndepExampleIndicator) (fun _ : Fin 1 => permIndepExampleIndicator))
      (multivariateGaussian 0 (covMatrix ((permIndepExampleLaw.map Prod.fst).prod
        (permIndepExampleLaw.map Prod.snd)) (centeredProdVec permIndepExampleLaw
          (fun _ : Fin 1 => permIndepExampleIndicator)
          (fun _ : Fin 1 => permIndepExampleIndicator))))) atTop (𝓝 0)) ∧
    covMatrix ((permIndepExampleLaw.map Prod.fst).prod (permIndepExampleLaw.map Prod.snd))
      (centeredProdVec permIndepExampleLaw (fun _ : Fin 1 => permIndepExampleIndicator)
        (fun _ : Fin 1 => permIndepExampleIndicator)) 0 0 = 1 / 16 := by
  refine ⟨ae_tendsto_dBL_permIndepLaw_canon permIndepExampleLaw
    (fun _ => measurable_permIndepExampleIndicator) (fun _ => measurable_permIndepExampleIndicator)
    (fun _ => memLp_permIndepExampleIndicator_fst)
    (fun _ => memLp_permIndepExampleIndicator_snd), ?_⟩
  rw [covMatrix_centeredProdVec (fun _ => measurable_permIndepExampleIndicator)
    (fun _ => measurable_permIndepExampleIndicator) (fun _ => memLp_permIndepExampleIndicator_fst)
    (fun _ => memLp_permIndepExampleIndicator_snd)]
  simp only [integral_permIndepExampleLaw, permIndepExampleIndicator, Set.indicator, Set.mem_Ioi]
  norm_num

/-- The law `(δ_{(0,0)} + δ_{(1,1)} + δ_{(2,2)})/3` on `ℝ × ℝ` (perfectly dependent
coordinates, each uniform on `{0, 1, 2}`). -/
noncomputable def permIndepExampleLaw3 : Measure (ℝ × ℝ) :=
  (3 : ENNReal)⁻¹ • (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((1 : ℝ), (1 : ℝ)) +
    Measure.dirac ((2 : ℝ), (2 : ℝ)))

instance : IsProbabilityMeasure permIndepExampleLaw3 := by
  refine ⟨?_⟩
  simp only [permIndepExampleLaw3, _root_.smul_apply, _root_.add_apply, measure_univ,
    smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_permIndepExampleLaw3 (φ : ℝ × ℝ → ℝ) :
    ∫ z, φ z ∂permIndepExampleLaw3 = (φ (0, 0) + φ (1, 1) + φ (2, 2)) / 3 := by
  rw [permIndepExampleLaw3, integral_smul_measure,
    integral_add_measure ((integrable_dirac eNorm_lt_top).add_measure
      (integrable_dirac eNorm_lt_top)) (integrable_dirac eNorm_lt_top),
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The clamp `x ↦ max 0 (min x 2)` (the identity on `{0, 1, 2}`, bounded by `2`). -/
noncomputable def permIndepExampleClamp (x : ℝ) : ℝ := max 0 (min x 2)

/-- The pair of index functions `(x, x²)`, clamped to `[0, 2]`. -/
noncomputable def permIndepExampleFuns : Fin 2 → ℝ → ℝ :=
  ![permIndepExampleClamp, fun x => permIndepExampleClamp x ^ 2]

theorem measurable_permIndepExampleFuns (k : Fin 2) : Measurable (permIndepExampleFuns k) := by
  have h : Measurable permIndepExampleClamp :=
    (continuous_const.max (continuous_id.min continuous_const)).measurable
  fin_cases k
  · exact h
  · exact h.pow_const 2

theorem abs_permIndepExampleFuns_le (k : Fin 2) (x : ℝ) : |permIndepExampleFuns k x| ≤ 4 := by
  have h0 : 0 ≤ permIndepExampleClamp x := le_max_left _ _
  have h2 : permIndepExampleClamp x ≤ 2 := max_le (by norm_num) (min_le_right _ _)
  fin_cases k
  · change |permIndepExampleClamp x| ≤ 4
    rw [abs_of_nonneg h0]; linarith
  · change |permIndepExampleClamp x ^ 2| ≤ 4
    rw [abs_of_nonneg (by positivity)]; nlinarith

theorem memLp_permIndepExampleFuns_fst (k : Fin 2) :
    MemLp (fun z : ℝ × ℝ => permIndepExampleFuns k z.1) 2 permIndepExampleLaw3 :=
  MemLp.of_bound ((measurable_permIndepExampleFuns k).comp measurable_fst).aestronglyMeasurable 4
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_permIndepExampleFuns_le k z.1)

theorem memLp_permIndepExampleFuns_snd (k : Fin 2) :
    MemLp (fun z : ℝ × ℝ => permIndepExampleFuns k z.2) 2 permIndepExampleLaw3 :=
  MemLp.of_bound ((measurable_permIndepExampleFuns k).comp measurable_snd).aestronglyMeasurable 4
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_permIndepExampleFuns_le k z.2)

/-- **Non-vacuity of Problem 3.9.1 with a genuinely joint limit** (arrays of rank two, beyond
the reach of Proposition A.5.3 and Cramér–Wold): under
`H = (δ_{(0,0)} + δ_{(1,1)} + δ_{(2,2)})/3` and the two index pairs `(f₁, g₁) = (x, y)`,
`(f₂, g₂) = (x², y²)` (clamped to `[0, 2]`, which changes nothing on the support), every
hypothesis of `ae_tendsto_dBL_permIndepLaw_canon` holds, and the limit covariance is
`[[4/9, 16/9], [16/9, 676/81]]`, with determinant `400/729 > 0`: the limit is a non-degenerate
normal law on `ℝ²`. -/
theorem ae_tendsto_dBL_permIndepLaw_example_rankTwo :
    (∀ᵐ ω ∂canonLaw permIndepExampleLaw3, Tendsto (fun n : ℕ => dBL (permIndepLaw
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2)
        permIndepExampleFuns permIndepExampleFuns)
      (multivariateGaussian 0 (covMatrix ((permIndepExampleLaw3.map Prod.fst).prod
        (permIndepExampleLaw3.map Prod.snd)) (centeredProdVec permIndepExampleLaw3
          permIndepExampleFuns permIndepExampleFuns)))) atTop (𝓝 0)) ∧
    covMatrix ((permIndepExampleLaw3.map Prod.fst).prod (permIndepExampleLaw3.map Prod.snd))
      (centeredProdVec permIndepExampleLaw3 permIndepExampleFuns permIndepExampleFuns) =
      !![4 / 9, 16 / 9; 16 / 9, 676 / 81] ∧
    (!![4 / 9, 16 / 9; 16 / 9, 676 / 81] : Matrix (Fin 2) (Fin 2) ℝ).det = 400 / 729 := by
  refine ⟨ae_tendsto_dBL_permIndepLaw_canon permIndepExampleLaw3
    measurable_permIndepExampleFuns measurable_permIndepExampleFuns
    memLp_permIndepExampleFuns_fst memLp_permIndepExampleFuns_snd, ?_, ?_⟩
  · ext k l
    rw [covMatrix_centeredProdVec measurable_permIndepExampleFuns
      measurable_permIndepExampleFuns memLp_permIndepExampleFuns_fst
      memLp_permIndepExampleFuns_snd]
    fin_cases k <;> fin_cases l <;>
      norm_num [integral_permIndepExampleLaw3, permIndepExampleFuns, permIndepExampleClamp]
  · rw [Matrix.det_fin_two_of]
    norm_num

end Example

end EmpiricalProcess
