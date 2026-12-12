/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Maximal.Hoeffding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Rademacher process

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., p. 151 and
the proof of Theorem 2.5.2 (p. 193).

For `a ∈ ℝⁿ` and independent Rademacher signs `ε₁, …, εₙ`, the Rademacher process
`X_a = ∑ aᵢ εᵢ` is sub-Gaussian for the Euclidean distance, by Hoeffding's inequality (p. 151).
Corollary 2.2.9 then bounds the expected modulus of `{X_a : a ∈ A}` by the covering integral of
`A ⊆ ℝⁿ`, which is the step used in the proof of Theorem 2.5.2 (p. 193), applied conditionally on
the sample with `A = {(f(X₁), …, f(Xₙ)) : f ∈ 𝓕}`.

The signs are the coordinates of `(Fin n → Bool, rademacherMeasure n)`, encoded by `boolSign`.

## Main results

* `rademacherMeasure_eq_pi`, `iIndepFun_boolSign`, `integral_boolSign`: the coordinate signs are
  independent, `±1`-valued and centered.
* `isSubGaussianProcess_rademacher`: the Rademacher process indexed by `A ⊆ ℝⁿ` is sub-Gaussian
  for the Euclidean distance (p. 151); `rademacher_separable`: it is separable, pointwise.
* `packingNumber_univ_subtype`: packing numbers of `A` in the ambient space equal those of the
  subtype `A`.
* `exists_lintegral_rademacher_increment_le`: Corollary 2.2.9 for the Rademacher process,
  `E sup_{a, b ∈ A, ‖a − b‖ ≤ θ} |∑ εᵢ (aᵢ − bᵢ)| ≤ K ∫₀^θ √(log(1 + D(ε, A))) dε`.
* `exists_lintegral_rademacher_sup_le`: with a base point `a₀ ∈ A` and `diam A ≤ θ`,
  `E sup_{a ∈ A} |∑ εᵢ aᵢ| ≤ ‖a₀‖ + K ∫₀^θ √(log(1 + D(ε, A))) dε`, using `E|X_{a₀}| ≤ ‖a₀‖`.
-/

namespace EmpiricalProcess

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The Rademacher signs -/

/-- The uniform probability on `Bool`. -/
noncomputable def boolUniform : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure boolUniform := by
  constructor
  rw [boolUniform, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp [Fintype.card_bool, ENNReal.inv_mul_cancel]

/-- The uniform measure on `{±1}ⁿ` is the product of uniform measures on `{±1}`. -/
theorem rademacherMeasure_eq_pi (n : ℕ) :
    rademacherMeasure n = Measure.pi fun _ : Fin n => boolUniform := by
  refine Measure.ext_of_singleton fun e => ?_
  rw [Measure.pi_singleton]
  simp [rademacherMeasure, boolUniform, ENNReal.inv_pow]

/-- The coordinate signs are measurable. -/
theorem measurable_boolSign_apply {n : ℕ} (i : Fin n) :
    Measurable fun e : Fin n → Bool => boolSign (e i) :=
  measurable_of_countable _

/-- The coordinate signs `εᵢ(e) = boolSign (eᵢ)` are independent under `rademacherMeasure n`
(the Rademacher sequence of p. 151). -/
theorem iIndepFun_boolSign (n : ℕ) :
    iIndepFun (fun i (e : Fin n → Bool) => boolSign (e i)) (rademacherMeasure n) := by
  rw [rademacherMeasure_eq_pi]
  exact iIndepFun_pi (X := fun _ => boolSign) fun _ => (measurable_of_countable _).aemeasurable

/-- A sign is `±1`. -/
theorem boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp

/-- The coordinate signs are centered. -/
theorem integral_boolSign {n : ℕ} (i : Fin n) :
    ∫ e, boolSign (e i) ∂(rademacherMeasure n) = 0 := by
  rw [rademacherMeasure_eq_pi, ← integral_map (φ := fun e : Fin n → Bool => e i)
      (measurable_pi_apply i).aemeasurable (measurable_of_countable boolSign).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin n => boolUniform) i).map_eq,
    integral_fintype Integrable.of_finite]
  simp [boolUniform, Measure.real]

/-! ### The Rademacher process -/

section Process

variable {n : ℕ}

/-- `X_a − X_b = ∑ εᵢ (aᵢ − bᵢ)`. -/
theorem sum_boolSign_sub (e : Fin n → Bool) (a b : EuclideanSpace ℝ (Fin n)) :
    ∑ i, boolSign (e i) * a i - ∑ i, boolSign (e i) * b i =
      ∑ i, boolSign (e i) * (a i - b i) := by
  rw [← Finset.sum_sub_distrib]
  simp [mul_sub]

/-- The Rademacher process `X_a = ∑ εᵢ aᵢ`, `a ∈ A ⊆ ℝⁿ`, is sub-Gaussian for the Euclidean
distance (van der Vaart and Wellner (2023), p. 151, by Hoeffding's inequality). -/
theorem isSubGaussianProcess_rademacher (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubGaussianProcess (fun (a : A) (e : Fin n → Bool) => ∑ i, boolSign (e i) * a.1 i)
      (rademacherMeasure n) := by
  intro s t x hx
  simp_rw [sum_boolSign_sub]
  by_cases h0 : edist s t = 0
  · obtain rfl : s = t := edist_eq_zero.1 h0
    have : {ω : Fin n → Bool | x < |∑ i, boolSign (ω i) * (s.1 i - s.1 i)|} = ∅ := by
      ext ω; simp [hx.le.not_gt]
    rw [this, measure_empty]
    exact zero_le
  · have hH := measure_lt_abs_sum_rademacher_le (iIndepFun_boolSign n)
      (fun i => (measurable_boolSign_apply i).aemeasurable)
      (fun i => Filter.Eventually.of_forall fun e => boolSign_eq_one_or_neg_one (e i))
      (fun i => integral_boolSign i) (fun i => s.1 i - t.1 i)
      Finset.univ hx.le
    refine hH.trans (le_of_eq ?_)
    simp only [subGaussianTail, h0, ite_false]
    congr 5
    rw [← dist_edist, Subtype.dist_eq, EuclideanSpace.dist_sq_eq]
    simp [Real.dist_eq, sq_abs]

/-- For fixed signs, `a ↦ ∑ εᵢ aᵢ` is continuous. -/
theorem continuous_rademacher (e : Fin n → Bool) :
    Continuous fun a : EuclideanSpace ℝ (Fin n) => ∑ i, boolSign (e i) * a i := by
  fun_prop

/-- Separability of a process with continuous sample paths: the supremum of the increments over
pairs at distance `< δ` equals the supremum over pairs from a dense subset (pointwise). -/
theorem iSup_edist_lt_le_of_dense {T : Type*} [PseudoEMetricSpace T] {D : Set T} (hD : Dense D)
    {f : T → ℝ} (hf : Continuous f) (δ : ℝ≥0∞) :
    (⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ) ≤
      ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ := by
  set S : ℝ≥0∞ := ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ with hS
  have hg : Continuous fun p : T × T => ‖f p.1 - f p.2‖ₑ :=
    continuous_enorm.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
  have hU : IsOpen {p : T × T | edist p.1 p.2 < δ} := isOpen_lt continuous_edist continuous_const
  have hsub := (hD.prod hD).open_subset_closure_inter hU
  have hcl : closure ({p : T × T | edist p.1 p.2 < δ} ∩ D ×ˢ D) ⊆
      {p : T × T | ‖f p.1 - f p.2‖ₑ ≤ S} := by
    refine closure_minimal ?_ (isClosed_le hg continuous_const)
    rintro ⟨s, t⟩ ⟨hst, hs, ht⟩
    have h1 : ‖f s - f t‖ₑ ≤ ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ := le_iSup_of_le hst le_rfl
    have h2 : (⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ) ≤
        ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ :=
      le_iSup₂_of_le (f := fun t (_ : t ∈ D) => ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ) t ht le_rfl
    have h3 : (⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ) ≤ S :=
      le_iSup₂_of_le (f := fun s (_ : s ∈ D) => ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖f s - f t‖ₑ)
        s hs le_rfl
    exact h1.trans (h2.trans h3)
  exact iSup_le fun s => iSup_le fun t => iSup_le fun hst =>
    hcl (hsub (show (s, t) ∈ {p : T × T | edist p.1 p.2 < δ} from hst))

/-- The Rademacher process indexed by `A ⊆ ℝⁿ` is separable in the form used by Corollary 2.2.9
(van der Vaart and Wellner (2023), p. 152): for a countable dense `D ⊆ A`, the suprema of the
increments over pairs at distance `< δ` are attained on `D`, for every sign vector. -/
theorem rademacher_separable (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ D : Set A, D.Countable ∧ ∀ δ : ℝ≥0∞, ∀ e : Fin n → Bool,
      (⨆ s : A, ⨆ t : A, ⨆ (_ : edist s t < δ),
        ‖∑ i, boolSign (e i) * s.1 i - ∑ i, boolSign (e i) * t.1 i‖ₑ) ≤
      ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ),
        ‖∑ i, boolSign (e i) * s.1 i - ∑ i, boolSign (e i) * t.1 i‖ₑ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  exact ⟨D, hDc, fun δ e => iSup_edist_lt_le_of_dense hDd
    ((continuous_rademacher e).comp continuous_subtype_val) δ⟩

end Process

/-! ### Packing numbers of a subtype -/

/-- The packing numbers (Definition 2.2.3) of `A` in the ambient space equal those of `A` as a
metric space in its own right. -/
theorem packingNumber_univ_subtype {X : Type*} [PseudoEMetricSpace X] (A : Set X) (ε : ℝ≥0) :
    Metric.packingNumber ε (univ : Set A) = Metric.packingNumber ε A := by
  apply le_antisymm
  · refine iSup₂_le fun C _ => iSup_le fun hC => ?_
    rw [← Subtype.val_injective.injOn.encard_image]
    refine Metric.IsSeparated.encard_le_packingNumber ?_ ?_
    · rintro _ ⟨x, _, rfl⟩
      exact x.2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hC hx hy fun h => hxy (congrArg _ h)
  · refine iSup₂_le fun C hCA => iSup_le fun hC => ?_
    have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set A) = C := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 hCA
    rw [← himg, Subtype.val_injective.injOn.encard_image]
    refine Metric.IsSeparated.encard_le_packingNumber (subset_univ _) ?_
    intro x hx y hy hxy
    exact hC hx hy (Subtype.coe_injective.ne hxy)

/-- The covering integral of `A` does not depend on whether `A` is seen inside the ambient space
or as a metric space in its own right. -/
theorem coveringIntegral_univ_subtype {X : Type*} [PseudoEMetricSpace X] (ψ : ℝ → ℝ)
    (A : Set X) (η : ℝ≥0) :
    coveringIntegral ψ (univ : Set A) η = coveringIntegral ψ A η := by
  simp only [coveringIntegral, packingNumber_univ_subtype]

/-! ### The increment bound -/

/-- The modulus of the Rademacher process over `A`, rewritten over the subtype `A`. -/
theorem iSup_mem_rademacher_increment_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0)
    (e : Fin n → Bool) :
    (⨆ a ∈ A, ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ), ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ) =
      ⨆ s : A, ⨆ t : A, ⨆ (_ : edist s t ≤ θ),
        ‖∑ i, boolSign (e i) * s.1 i - ∑ i, boolSign (e i) * t.1 i‖ₑ := by
  rw [iSup_subtype']
  refine iSup_congr fun s => ?_
  rw [iSup_subtype']
  refine iSup_congr fun t => ?_
  rw [sum_boolSign_sub]
  rfl

/-- **Corollary 2.2.9 for the Rademacher process** (van der Vaart and Wellner (2023), Lemma 2.2.8
(p. 151) and Corollary 2.2.9 (p. 152),
as used in the proof of Theorem 2.5.2, p. 193): there is a universal constant `K` such that for
every `n`, every `A ⊆ ℝⁿ` and every `θ > 0`,
`E sup_{a, b ∈ A, ‖a − b‖ ≤ θ} |∑ εᵢ (aᵢ − bᵢ)| ≤ K ∫₀^θ √(log(1 + D(ε, A))) dε`,
with packing numbers of `A` for the Euclidean distance. The left side is a lower integral, as in
`exists_lintegral_iSup_le_of_isSubGaussianProcess`; here it is also a finite average. -/
theorem exists_lintegral_rademacher_increment_le :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0), 0 < θ →
      ∫⁻ e, ⨆ a ∈ A, ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ),
          ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ ∂(rademacherMeasure n) ≤
        K * coveringIntegral (psiExp 2) A θ := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_le_of_isSubGaussianProcess
  refine ⟨K, fun n A θ hθ => ?_⟩
  obtain ⟨D, hD, hsep⟩ := rademacher_separable A
  have h := hK (rademacherMeasure n) (fun (a : A) (e : Fin n → Bool) => ∑ i, boolSign (e i) * a.1 i)
    (fun _ => (measurable_of_countable _).aemeasurable) (isSubGaussianProcess_rademacher A) D hD
    (fun δ => Filter.Eventually.of_forall (hsep δ)) θ hθ
  rw [coveringIntegral_univ_subtype] at h
  simp_rw [iSup_mem_rademacher_increment_eq]
  exact h

/-! ### The supremum with a base point -/

/-- `E εᵢ εⱼ = 1{i = j}`. -/
theorem integral_boolSign_mul_boolSign {n : ℕ} (i j : Fin n) :
    ∫ e, boolSign (e i) * boolSign (e j) ∂(rademacherMeasure n) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have : ∀ e : Fin n → Bool, boolSign (e i) * boolSign (e i) = 1 := fun e => by
      cases e i <;> simp
    simp [this]
  · rw [((iIndepFun_boolSign n).indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_boolSign_apply i).aestronglyMeasurable
      (measurable_boolSign_apply j).aestronglyMeasurable]
    simp [integral_boolSign]

/-- `E (∑ εᵢ aᵢ)² = ∑ aᵢ² = ‖a‖²`. -/
theorem integral_sum_boolSign_sq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ∫ e, (∑ i, boolSign (e i) * a i) ^ 2 ∂(rademacherMeasure n) = ‖a‖ ^ 2 := by
  have hexp : ∀ e : Fin n → Bool, (∑ i, boolSign (e i) * a i) ^ 2 =
      ∑ i, ∑ j, a i * a j * (boolSign (e i) * boolSign (e j)) := fun e => by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun j _ => Integrable.of_finite, integral_const_mul,
    integral_boolSign_mul_boolSign, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, EuclideanSpace.real_norm_sq_eq, sq]

/-- `E|∑ εᵢ aᵢ| ≤ ‖a‖`, by `2 c |x| ≤ x² + c²` with `c = ‖a‖` and `E(∑ εᵢ aᵢ)² = ‖a‖²`. -/
theorem lintegral_enorm_sum_boolSign_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ e, ‖∑ i, boolSign (e i) * a i‖ₑ ∂(rademacherMeasure n) ≤ ‖a‖ₑ := by
  set X : (Fin n → Bool) → ℝ := fun e => ∑ i, boolSign (e i) * a i with hX
  rw [← ofReal_integral_norm_eq_lintegral_enorm (f := X) Integrable.of_finite, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := ‖a‖ with hc
  rcases (norm_nonneg a).lt_or_eq with hc0 | hc0
  · have hpt : ∀ e, ‖X e‖ ≤ (X e ^ 2 + c ^ 2) / (2 * c) := fun e => by
      rw [le_div_iff₀ (by positivity), Real.norm_eq_abs]
      nlinarith [sq_nonneg (|X e| - c), sq_abs (X e)]
    calc ∫ e, ‖X e‖ ∂(rademacherMeasure n)
        ≤ ∫ e, (X e ^ 2 + c ^ 2) / (2 * c) ∂(rademacherMeasure n) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = c := by
          rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite,
            integral_sum_boolSign_sq, integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          rw [← hc]
          field_simp
          ring
  · have ha : a = 0 := norm_eq_zero.1 hc0.symm
    simp [hX, ha]
    exact norm_nonneg _

/-- **The Rademacher process with a base point** (van der Vaart and Wellner (2023), second display
of Corollary 2.2.9, p. 152, in the form used in the proof of Theorem 2.5.2, p. 193): there is a
universal constant `K` such that for every `n`, every `A ⊆ ℝⁿ`, every `θ > 0` with
`diam A ≤ θ` and every `a₀ ∈ A`,
`E sup_{a ∈ A} |∑ εᵢ aᵢ| ≤ ‖a₀‖ + K ∫₀^θ √(log(1 + D(ε, A))) dε`.
It follows from `|X_a| ≤ |X_{a₀}| + |X_a − X_{a₀}|`, `E|X_{a₀}| ≤ ‖a₀‖` and
`exists_lintegral_rademacher_increment_le`. -/
theorem exists_lintegral_rademacher_sup_le :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0), 0 < θ →
      Metric.ediam A ≤ θ → ∀ a₀ ∈ A,
      ∫⁻ e, ⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ ∂(rademacherMeasure n) ≤
        ‖a₀‖ₑ + K * coveringIntegral (psiExp 2) A θ := by
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_increment_le
  refine ⟨K, fun n A θ hθ hdiam a₀ ha₀ => ?_⟩
  set Y : (Fin n → Bool) → ℝ≥0∞ := fun e => ⨆ a ∈ A, ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ),
    ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ with hY
  have hpt : ∀ e : Fin n → Bool, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) ≤
      ‖∑ i, boolSign (e i) * a₀ i‖ₑ + Y e := fun e => by
    refine iSup₂_le fun a ha => ?_
    have hdist : edist a a₀ ≤ θ := (Metric.edist_le_ediam_of_mem ha ha₀).trans hdiam
    have hinc : ‖∑ i, boolSign (e i) * (a i - a₀ i)‖ₑ ≤ Y e :=
      le_iSup₂_of_le (f := fun a (_ : a ∈ A) => ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ),
          ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ) a ha
        (le_iSup₂_of_le (f := fun b (_ : b ∈ A) => ⨆ (_ : edist a b ≤ θ),
          ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ) a₀ ha₀ (le_iSup_of_le hdist le_rfl))
    calc ‖∑ i, boolSign (e i) * a i‖ₑ
        = ‖∑ i, boolSign (e i) * a₀ i + ∑ i, boolSign (e i) * (a i - a₀ i)‖ₑ := by
          rw [← sum_boolSign_sub, add_sub_cancel]
      _ ≤ ‖∑ i, boolSign (e i) * a₀ i‖ₑ + ‖∑ i, boolSign (e i) * (a i - a₀ i)‖ₑ :=
          enorm_add_le _ _
      _ ≤ ‖∑ i, boolSign (e i) * a₀ i‖ₑ + Y e := by gcongr
  calc ∫⁻ e, ⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ ∂(rademacherMeasure n)
      ≤ ∫⁻ e, ‖∑ i, boolSign (e i) * a₀ i‖ₑ + Y e ∂(rademacherMeasure n) := lintegral_mono hpt
    _ = ∫⁻ e, ‖∑ i, boolSign (e i) * a₀ i‖ₑ ∂(rademacherMeasure n) +
          ∫⁻ e, Y e ∂(rademacherMeasure n) := lintegral_add_left (measurable_of_countable _) _
    _ ≤ ‖a₀‖ₑ + K * coveringIntegral (psiExp 2) A θ :=
          add_le_add (lintegral_enorm_sum_boolSign_le a₀) (hK n A θ hθ)

end EmpiricalProcess
