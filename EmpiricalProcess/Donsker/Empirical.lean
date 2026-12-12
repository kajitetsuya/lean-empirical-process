/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.Maximal.Chaining
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The empirical measure of a fixed sample

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., proof of
Theorem 2.5.2, p. 193: for a fixed sample `x₁, …, xₙ` the `L₂(ℙₙ)` seminorm
`‖f‖ₙ = (n⁻¹ ∑ᵢ f(xᵢ)²)^{1/2}` is the Euclidean norm of the vector `(f(xᵢ)/√n)ᵢ`, so packing
numbers of a class in `L₂(ℙₙ)` are packing numbers of a subset of `ℝⁿ`.

## Main declarations

* `empiricalMeasure x = n⁻¹ ∑ᵢ δ_{xᵢ}`, with `lintegral_empiricalMeasure` and
  `integral_empiricalMeasure`.
* `evalVec x f = (f(xᵢ)/√n)ᵢ ∈ EuclideanSpace ℝ (Fin n)`, with
  `edist_evalVec : edist (evalVec x f) (evalVec x g) = ‖f - g‖_{L₂(ℙₙ)}`.
* `packingNumber_image_evalVec_le`: `D(ε, evalVec x '' 𝓕) ≤ D(ε, 𝓕, L₂(ℙₙ))`.
* `packingNumber_image2_le`: if `Φ` is `L`-Lipschitz in each argument jointly
  (`d(Φ p q, Φ p' q') ≤ L (d(p, p') + d(q, q'))`), then
  `D(ε, Φ(S, S)) ≤ D(ε / (4 L), S)²`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}

/-! ### The empirical measure -/

/-- The empirical measure `ℙₙ = n⁻¹ ∑ᵢ δ_{xᵢ}` of a sample `x₁, …, xₙ` (for `n = 0` it is the zero
measure). -/
noncomputable def empiricalMeasure (x : Fin n → 𝒳) : Measure 𝒳 :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (x i)

theorem empiricalMeasure_zero (x : Fin 0 → 𝒳) : empiricalMeasure x = 0 := by
  simp [empiricalMeasure]

/-- The empirical measure of a nonempty sample is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure (x : Fin n → 𝒳) (hn : 0 < n) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  constructor
  simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

/-- `∫⁻ g dℙₙ = n⁻¹ ∑ᵢ g(xᵢ)`. -/
theorem lintegral_empiricalMeasure (x : Fin n → 𝒳) {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(empiricalMeasure x) = (n : ℝ≥0∞)⁻¹ * ∑ i, g (x i) := by
  rw [empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp_rw [lintegral_dirac' _ hg]

/-- Every measurable real function is integrable for the empirical measure. -/
theorem integrable_empiricalMeasure (x : Fin n → 𝒳) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Integrable f (empiricalMeasure x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalMeasure_zero]; exact integrable_zero_measure
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne'))
  exact integrable_finsetSum_measure.2 fun i _ =>
    integrable_dirac' hf.stronglyMeasurable enorm_lt_top

/-- `∫ f dℙₙ = n⁻¹ ∑ᵢ f(xᵢ)`. -/
theorem integral_empiricalMeasure (x : Fin n → 𝒳) {f : 𝒳 → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(empiricalMeasure x) = (n : ℝ)⁻¹ * ∑ i, f (x i) := by
  rw [empiricalMeasure, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_dirac' hf.stronglyMeasurable enorm_lt_top), smul_eq_mul]
  simp_rw [integral_dirac' _ _ hf.stronglyMeasurable]
  simp [ENNReal.toReal_inv]

/-- The `L₂(ℙₙ)` seminorm of a measurable function: `‖h‖_{ℙₙ,2} = (n⁻¹ ∑ᵢ |h(xᵢ)|²)^{1/2}`. -/
theorem eLpNorm_two_empiricalMeasure (x : Fin n → 𝒳) {h : 𝒳 → ℝ} (hh : Measurable h) :
    eLpNorm h 2 (empiricalMeasure x) =
      ((n : ℝ≥0∞)⁻¹ * ∑ i, ‖h (x i)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hh.aestronglyMeasurable]
  rw [lintegral_empiricalMeasure x (hh.enorm.pow_const _)]
  simp

/-! ### The sample vector -/

/-- The vector `(f(xᵢ)/√n)ᵢ ∈ ℝⁿ` (proof of Theorem 2.5.2, p. 193), whose Euclidean norm is the
`L₂(ℙₙ)` seminorm of `f`. -/
noncomputable def evalVec (x : Fin n → 𝒳) (f : 𝒳 → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (Real.sqrt n)⁻¹ * f (x i)

omit [MeasurableSpace 𝒳] in
@[simp]
theorem evalVec_apply (x : Fin n → 𝒳) (f : 𝒳 → ℝ) (i : Fin n) :
    evalVec x f i = (Real.sqrt n)⁻¹ * f (x i) := rfl

private theorem enorm_sq_eq_ofReal (t : ℝ) : ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

/-- The Euclidean distance of sample vectors is the `L₂(ℙₙ)` distance (p. 193). For `n = 0` both
sides vanish. -/
theorem edist_evalVec (x : Fin n → 𝒳) {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    edist (evalVec x f) (evalVec x g) = eLpNorm (f - g) 2 (empiricalMeasure x) := by
  rw [EuclideanSpace.edist_eq, eLpNorm_two_empiricalMeasure x (hf.sub hg)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalVec_apply, evalVec_apply, edist_eq_enorm_sub, ← ENNReal.rpow_two, enorm_sq_eq_ofReal,
    enorm_sq_eq_ofReal, Pi.sub_apply, ← mul_sub, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
    ENNReal.ofReal_natCast]

/-- The Euclidean norm of the sample vector is the `L₂(ℙₙ)` seminorm (p. 193). -/
theorem enorm_evalVec (x : Fin n → 𝒳) {f : 𝒳 → ℝ} (hf : Measurable f) :
    ‖evalVec x f‖ₑ = eLpNorm f 2 (empiricalMeasure x) := by
  have h0 : evalVec x 0 = 0 := by ext i; simp
  rw [← edist_zero_right, ← h0, edist_evalVec x hf measurable_zero, sub_zero]

/-- Packing numbers of a class in `L₂(ℙₙ)` dominate those of its image under the sample vector
map (proof of Theorem 2.5.2, p. 193; the two are in fact equal). -/
theorem packingNumber_image_evalVec_le (x : Fin n → 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f) (ε : ℝ≥0) :
    Metric.packingNumber ε (evalVec x '' 𝓕) ≤ lpPackingNumber 2 (empiricalMeasure x) ε 𝓕 := by
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  set φ := Function.invFunOn (evalVec x) 𝓕
  have hφ : ∀ v ∈ C, φ v ∈ 𝓕 ∧ evalVec x (φ v) = v := fun v hv => by
    have : ∃ f ∈ 𝓕, evalVec x f = v := hC hv
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hinj : InjOn φ C := fun v hv w hw hvw => by rw [← (hφ v hv).2, ← (hφ w hw).2, hvw]
  rw [← hinj.encard_image]
  refine le_iSup_of_le (φ '' C) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨v, hv, rfl⟩
    exact (hφ v hv).1
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    have hvw : v ≠ w := fun h => hne (h ▸ rfl)
    have := hsep hv hw hvw
    rwa [← (hφ v hv).2, ← (hφ w hw).2,
      edist_evalVec x (h𝓕 _ (hφ v hv).1) (h𝓕 _ (hφ w hw).1)] at this

/-! ### Packing numbers of Lipschitz images of pairs -/

section Image2

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- If `d(Φ p q, Φ p' q') ≤ L (d(p, p') + d(q, q'))` on `S` and `4 L ε' ≤ ε`, then
`D(ε, Φ(S, S)) ≤ D(ε', S)²`: points of an `ε`-separated subset of `Φ(S, S)` with preimage pairs
close to the same pair of points of a maximal `ε'`-separated subset of `S` (an `ε'`-cover) are
within `4 L ε'` of each other. -/
theorem packingNumber_image2_le_of_mul_le {S : Set X} {Φ : X → X → Y} {L ε ε' : ℝ≥0}
    (hΦ : ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S, ∀ q' ∈ S,
      edist (Φ p q) (Φ p' q') ≤ L * (edist p p' + edist q q'))
    (hε : 4 * L * ε' ≤ ε) :
    Metric.packingNumber ε (image2 Φ S S) ≤ Metric.packingNumber ε' S ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have : Nonempty X := ⟨s₀⟩
  by_cases htop : Metric.packingNumber ε' S = ⊤
  · rw [htop]; simp
  set N := Metric.maximalSeparatedSet ε' S
  have hcov := Metric.isCover_maximalSeparatedSet htop
  rw [← Metric.encard_maximalSeparatedSet htop, sq, ← Set.encard_prod]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  have hpre : ∀ c ∈ C, ∃ pq : X × X, pq.1 ∈ S ∧ pq.2 ∈ S ∧ Φ pq.1 pq.2 = c := fun c hc => by
    obtain ⟨p, hp, q, hq, h⟩ := hC hc
    exact ⟨(p, q), hp, hq, h⟩
  choose! pre hpre1 hpre2 hpre3 using hpre
  have hnet : ∀ p ∈ S, ∃ a ∈ N, edist p a ≤ ε' := fun p hp => by
    obtain ⟨a, ha, h⟩ := hcov hp
    exact ⟨a, ha, h⟩
  choose! r hrN hr using hnet
  refine Set.encard_le_encard_of_injOn (f := fun c => (r (pre c).1, r (pre c).2))
    (fun c hc => ⟨hrN _ (hpre1 c hc), hrN _ (hpre2 c hc)⟩) ?_
  intro c hc c' hc' hF
  by_contra hne
  have h1 := hsep hc hc' hne
  have hF1 : r (pre c).1 = r (pre c').1 := congrArg Prod.fst hF
  have hF2 : r (pre c).2 = r (pre c').2 := congrArg Prod.snd hF
  have hp : edist (pre c).1 (pre c').1 ≤ 2 * ε' := by
    calc edist (pre c).1 (pre c').1
        ≤ edist (pre c).1 (r (pre c).1) + edist (r (pre c).1) (pre c').1 := edist_triangle _ _ _
      _ ≤ ε' + ε' := by
          gcongr
          · exact hr _ (hpre1 c hc)
          · rw [hF1, edist_comm]; exact hr _ (hpre1 c' hc')
      _ = 2 * ε' := (two_mul _).symm
  have hq : edist (pre c).2 (pre c').2 ≤ 2 * ε' := by
    calc edist (pre c).2 (pre c').2
        ≤ edist (pre c).2 (r (pre c).2) + edist (r (pre c).2) (pre c').2 := edist_triangle _ _ _
      _ ≤ ε' + ε' := by
          gcongr
          · exact hr _ (hpre2 c hc)
          · rw [hF2, edist_comm]; exact hr _ (hpre2 c' hc')
      _ = 2 * ε' := (two_mul _).symm
  have hcc := hΦ _ (hpre1 c hc) _ (hpre2 c hc) _ (hpre1 c' hc') _ (hpre2 c' hc')
  rw [hpre3 c hc, hpre3 c' hc'] at hcc
  have hle : edist c c' ≤ ε := by
    calc edist c c' ≤ L * (edist (pre c).1 (pre c').1 + edist (pre c).2 (pre c').2) := hcc
      _ ≤ L * (2 * ε' + 2 * ε') := by gcongr
      _ = ((4 * L * ε' : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ε := by exact_mod_cast hε
  exact absurd h1 (not_lt.2 hle)

/-- If `d(Φ p q, Φ p' q') ≤ L (d(p, p') + d(q, q'))` on `S` with `L > 0`, then
`D(ε, Φ(S, S)) ≤ D(ε / (4 L), S)²`. -/
theorem packingNumber_image2_le {S : Set X} {Φ : X → X → Y} {L : ℝ≥0} (hL : 0 < L)
    (hΦ : ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S, ∀ q' ∈ S,
      edist (Φ p q) (Φ p' q') ≤ L * (edist p p' + edist q q'))
    (ε : ℝ≥0) :
    Metric.packingNumber ε (image2 Φ S S) ≤ Metric.packingNumber (ε / (4 * L)) S ^ 2 :=
  packingNumber_image2_le_of_mul_le hΦ (mul_div_cancel₀ ε (by positivity)).le

end Image2

end EmpiricalProcess
