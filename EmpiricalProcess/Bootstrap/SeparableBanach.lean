/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Probability.HewittSavage

/-!
# The bootstrap of normalized sums in a separable Banach space

Giné and Zinn (1990), *Bootstrapping general empirical measures*, Ann. Probab. 18, in the
direction "CLT ⇒ bootstrap CLT": Remark 2.5 (p. 860), the almost sure form in a separable Banach
space, which they state without proof (their Theorem 2.4, p. 857, is the a.s. theorem for classes),
and Theorem 3.1 (p. 862), the in-probability theorem for classes in `M(P)`, applied to a
countable norming class (such a class is in `M(P)`, p. 854). Let `Y₀, Y₁, …` be
i.i.d. random elements of a separable Banach space `E` such that the normalized sums
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly to a Borel probability measure `ν` on `E`. Then the
conditional law, given the data, of Efron's bootstrap sum
`n^{-1/2} ∑_{j<n} (Y_{I j} − Ȳₙ)` (`I` uniform on `Fin n → Fin n`) converges to `ν` in the
bounded Lipschitz distance `d_BL`:

* almost surely, if `E‖Y₀‖² < ∞` (`ae_tendsto_dBL_banachBootLaw`; Remark 2.5, p. 860);
* in outer probability, if `E‖Y₀‖ < ∞` and `E (L Y₀)² < ∞` for every continuous linear
  functional `L` (`tendsto_measure_dBL_banachBootLaw`; Theorem 3.1, p. 862, for a countable
  norming class).

The sample is `E`-valued; a sample `ψ(X₁), ψ(X₂), …` with `ψ` measurable from another sample
space is the special case `Yᵢ = ψ ∘ Xᵢ`.

## Route

1. A separable normed space has a *norming sequence* of functionals in the unit ball of the dual,
   `‖x‖ = sup_k b_k x` (`exists_normingSeq`, from Hahn–Banach at the points of a dense
   sequence), so `x ↦ (b_k x)_k` is a linear isometry `ι` of `E` into `ℓ^∞(𝓕)`, where
   `𝓕 = {b_k}` (`dualClass`, `dualEmbed`, `isometry_dualEmbed`). The class `𝓕` is countable,
   hence pointwise measurable, with envelope `‖·‖`.
2. The empirical process of `𝓕` is `ι` of the normalized sum (`empProcLInf_dualClass`), so the
   CLT in `E` and the continuous mapping theorem give weak convergence in `ℓ^∞(𝓕)` to `ι_*ν`,
   both on the given probability space and, through the law of the i.i.d. sequence, on the
   canonical product space. The limit `ν` is tight (`E` is Polish), so `𝓕` is `P`-Donsker
   (`IsDonsker`) with `P` the law of `Y₀`; the necessity half of the characterization
   (`IsDonsker.isDonskerL2`) gives finite `L₂(P)`-nets and asymptotic `L₂(P)`-equicontinuity,
   transferred back to the given space by `Measure.le_map_apply`
   (`net_and_equicontinuous_dualClass`).
3. The library's bootstrap theorems for Donsker classes,
   `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker` (van der Vaart and Wellner
   (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494) and
   `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_pointwise` (Theorem 3.7.1,
   (i) ⇒ (iii), p. 494), apply; their limit is `ι_*ν` by uniqueness of weak limits, and the
   bootstrap process of `𝓕` is `ι` of the bootstrap sum (`bootLawLInf_dualClass`).
4. The bounded Lipschitz distance does not increase when both laws are pulled back along an
   isometry (`dBL_le_dBL_map_of_isometry`, by McShane extension).

## Deviations

* Only the direction "CLT ⇒ bootstrap" is formalized; the converses in Giné and Zinn (1990)
  (bootstrap in probability ⇒ CLT, Theorem 3.1 (b) ⇒ (a); almost sure bootstrap ⇒ CLT and
  `E‖Y₀‖² < ∞`) are not.
* Giné and Zinn state no in-probability theorem for Banach spaces; the in-probability form here
  is their Theorem 3.1 (p. 862) for classes `𝓕 ∈ M(P)` applied to a countable norming class.
  That theorem assumes only the Donsker property (here: the CLT). Here `E‖Y₀‖ < ∞` and the weak
  second moments `E (L Y₀)² < ∞` are hypotheses. Both follow from the CLT in a Banach space (the
  converse of the real central limit theorem for each `L`, and `t² P(‖Y₀‖ > t) → 0` for the
  norm), which the library does not formalize. Even under the Bochner convention `∫ Y₀ = 0` for
  non-integrable `Y₀` (when the sums are uncentred), the CLT hypothesis forces `E‖Y₀‖ < ∞` and
  then `EY₀ = 0`; this is not formalized either.
* The almost sure statement is the library's form: the set of sample sequences on which
  convergence fails is `μ`-null; measurability of `d_BL` as a function of the data is not
  asserted.
* `E` is assumed complete (a Banach space); completeness gives tightness of `ν`. The limit `ν`
  is not assumed Gaussian or a probability measure. (Gaussianity of `ν` follows but is not
  used; that `ν` is a probability measure is used, through `WeakConv.isProbabilityMeasure`.)

## Main results

* `exists_normingSeq`, `exists_isometry_dualEmbed`: norming sequences and the isometry.
* `dBL_le_dBL_map_of_isometry`, `dBL_map_eq_of_isometry`: `d_BL(g_*μ, g_*ν) = d_BL(μ, ν)` for
  a measurable isometry `g`.
* `banachSum`, `banachBootProc`, `banachBootLaw`: the normalized sum, the bootstrap sum and its
  conditional law.
* `ae_tendsto_dBL_banachBootLaw`: the almost sure bootstrap CLT.
* `tendsto_measure_dBL_banachBootLaw`: the bootstrap CLT in outer probability.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-! ### The bounded Lipschitz distance under an isometry -/

section Isometry

variable {B C : Type*} [PseudoMetricSpace B] [MeasurableSpace B] [PseudoMetricSpace C]
  [MeasurableSpace C] [OpensMeasurableSpace C]

/-- **`d_BL` does not increase under pullback along an isometry**: for probability measures `μ`,
`ν` on `B` and a measurable isometry `g : B → C`, `d_BL(μ, ν) ≤ d_BL(μ ∘ g⁻¹, ν ∘ g⁻¹)`. Each
`f ∈ BL₁(B)` factors as `f₀ ∘ g` with `f₀` `1`-Lipschitz on `g(B)`, and `f₀` extends to a member
of `BL₁(C)` (McShane extension, clipped to `[−1, 1]`). By `dBL_map_le_of_lipschitzWith` the two
are equal (`dBL_map_eq_of_isometry`). -/
theorem dBL_le_dBL_map_of_isometry (μ ν : Measure B) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : B → C} (hg : Isometry g) (hgm : Measurable g) :
    dBL μ ν ≤ dBL (μ.map g) (ν.map g) := by
  classical
  refine Real.iSup_le (fun f => ?_) (dBL_nonneg _ _)
  have hfg : ∀ x y, g x = g y → (f : B → ℝ) x = (f : B → ℝ) y := fun x y h => by
    have h1 := f.2.2.dist_le_mul x y
    rw [← hg.dist_eq x y, h, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  set f₀ : C → ℝ := fun z => if h : ∃ x, g x = z then (f : B → ℝ) h.choose else 0 with hf₀def
  have hf₀g : ∀ x, f₀ (g x) = (f : B → ℝ) x := fun x => by
    have h : ∃ y, g y = g x := ⟨x, rfl⟩
    simp only [hf₀def, h, ↓reduceDIte]
    exact hfg _ _ h.choose_spec
  have hf₀ : LipschitzOnWith 1 f₀ (range g) := LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hw
    rw [hf₀g, hf₀g, hg.dist_eq]
    exact f.2.2.dist_le_mul x y
  obtain ⟨e, he, hef⟩ := hf₀.extend_real
  set g' : C → ℝ := fun z => max (-1) (min 1 (e z)) with hg'def
  have hg' : g' ∈ BL1 C :=
    ⟨fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      (he.const_min 1).const_max (-1)⟩
  have hcomp : ∀ x, g' (g x) = (f : B → ℝ) x := fun x => by
    have h1 : e (g x) = (f : B → ℝ) x := by rw [← hef (mem_range_self x), hf₀g]
    have h2 := abs_le.1 (f.2.1 x)
    simp only [hg'def, h1, min_eq_right h2.2, max_eq_right h2.1]
  have hgm' : Measurable g' := hg'.2.continuous.measurable
  have := abs_integral_sub_le_dBL (μ := μ.map g) (ν := ν.map g) hg'
  rw [integral_map hgm.aemeasurable hgm'.aestronglyMeasurable,
    integral_map hgm.aemeasurable hgm'.aestronglyMeasurable] at this
  simpa only [hcomp] using this

/-- **`d_BL` is invariant under a measurable isometry**: `d_BL(μ ∘ g⁻¹, ν ∘ g⁻¹) = d_BL(μ, ν)`. -/
theorem dBL_map_eq_of_isometry (μ ν : Measure B) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : B → C} (hg : Isometry g) (hgm : Measurable g) :
    dBL (μ.map g) (ν.map g) = dBL μ ν := by
  refine le_antisymm ?_ (dBL_le_dBL_map_of_isometry μ ν hg hgm)
  have := dBL_map_le_of_lipschitzWith (μ := μ) (ν := ν) hg.lipschitzWith hgm
  rwa [NNReal.coe_one, max_self, one_mul] at this

end Isometry

/-! ### Norming sequences and the embedding into `ℓ^∞` -/

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Norming sequence**: a separable real normed space has functionals `b_k` with `‖b_k‖ ≤ 1`
and `‖x‖ = sup_k b_k x` for every `x`, in the form `∀ ε > 0, ∃ k, ‖x‖ − ε < b_k x`. The `b_k`
are Hahn–Banach functionals at the points of a dense sequence. -/
theorem exists_normingSeq [TopologicalSpace.SeparableSpace E] :
    ∃ b : ℕ → StrongDual ℝ E, (∀ k, ‖b k‖ ≤ 1) ∧
      ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x := by
  set d := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  choose b hb1 hbd using fun k => exists_dual_vector'' ℝ (d k)
  refine ⟨b, hb1, fun x ε hε => ?_⟩
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hd x (ε / 2) (half_pos hε)
  refine ⟨k, ?_⟩
  have h1 : |b k (x - d k)| ≤ ‖x - d k‖ := by
    have := (b k).le_of_opNorm_le (hb1 k) (x - d k)
    rwa [one_mul, Real.norm_eq_abs] at this
  have h2 : ‖x‖ ≤ ‖d k‖ + ‖x - d k‖ := norm_le_insert' x (d k)
  have h3 : b k (d k) = ‖d k‖ := by simpa using hbd k
  rw [dist_eq_norm] at hk
  rw [map_sub, h3] at h1
  have := (abs_le.1 h1).1
  linarith

/-- The class `{b_k : k ∈ ℕ}` of functionals of a sequence, as functions `E → ℝ`. -/
def dualClass (b : ℕ → StrongDual ℝ E) : Set (E → ℝ) :=
  range fun k => ⇑(b k)

variable {b : ℕ → StrongDual ℝ E}

instance (b : ℕ → StrongDual ℝ E) : Nonempty (dualClass b) :=
  ⟨⟨⇑(b 0), 0, rfl⟩⟩

/-- The norm is an envelope of `dualClass b` when `‖b_k‖ ≤ 1`. -/
theorem abs_le_norm_of_mem_dualClass (hb : ∀ k, ‖b k‖ ≤ 1) :
    ∀ f ∈ dualClass b, ∀ z : E, |f z| ≤ ‖z‖ := by
  rintro _ ⟨k, rfl⟩ z
  have := (b k).le_of_opNorm_le (hb k) z
  rwa [one_mul, Real.norm_eq_abs] at this

/-- **The embedding** `x ↦ (b_k x)_k` of `E` into `ℓ^∞(dualClass b)`. -/
noncomputable def dualEmbed (hb : ∀ k, ‖b k‖ ≤ 1) (x : E) : LInf (dualClass b) :=
  ⟨fun f => (f : E → ℝ) x, memℓp_infty_iff.2 ⟨‖x‖, by
    rintro _ ⟨f, rfl⟩
    show ‖(f : E → ℝ) x‖ ≤ _
    rw [Real.norm_eq_abs]
    exact abs_le_norm_of_mem_dualClass hb f f.2 x⟩⟩

theorem dualEmbed_apply (hb : ∀ k, ‖b k‖ ≤ 1) (x : E) (f : dualClass b) :
    dualEmbed hb x f = (f : E → ℝ) x :=
  rfl

theorem dualEmbed_sub (hb : ∀ k, ‖b k‖ ≤ 1) (x y : E) :
    dualEmbed hb x - dualEmbed hb y = dualEmbed hb (x - y) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨f, k, rfl⟩ := f
  rw [FunLike.coe_sub, Pi.sub_apply]
  exact (map_sub (b k) x y).symm

theorem norm_dualEmbed_le (hb : ∀ k, ‖b k‖ ≤ 1) (x : E) : ‖dualEmbed hb x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg x) fun f => by
    rw [Real.norm_eq_abs]
    exact abs_le_norm_of_mem_dualClass hb f f.2 x

theorem lipschitzWith_dualEmbed (hb : ∀ k, ‖b k‖ ≤ 1) : LipschitzWith 1 (dualEmbed hb) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, dualEmbed_sub, NNReal.coe_one, one_mul]
    exact norm_dualEmbed_le hb _

theorem continuous_dualEmbed (hb : ∀ k, ‖b k‖ ≤ 1) : Continuous (dualEmbed hb) :=
  (lipschitzWith_dualEmbed hb).continuous

/-- For a norming sequence the embedding preserves the norm. -/
theorem norm_dualEmbed (hb : ∀ k, ‖b k‖ ≤ 1)
    (hn : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x) (x : E) :
    ‖dualEmbed hb x‖ = ‖x‖ := by
  refine le_antisymm (norm_dualEmbed_le hb x) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨k, hk⟩ := hn x ε hε
  have h := abs_apply_le_norm (dualEmbed hb x) ⟨⇑(b k), k, rfl⟩
  have h2 : b k x ≤ |b k x| := le_abs_self _
  change |b k x| ≤ _ at h
  linarith

theorem isometry_dualEmbed (hb : ∀ k, ‖b k‖ ≤ 1)
    (hn : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x) : Isometry (dualEmbed hb) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, dualEmbed_sub, norm_dualEmbed hb hn]

/-- **A separable normed space embeds isometrically into `ℓ^∞(𝓕)`** for a countable class `𝓕`
of functionals of norm at most `1`. -/
theorem exists_isometry_dualEmbed [TopologicalSpace.SeparableSpace E] :
    ∃ (b : ℕ → StrongDual ℝ E) (hb : ∀ k, ‖b k‖ ≤ 1), Isometry (dualEmbed hb) := by
  obtain ⟨b, hb, hn⟩ := exists_normingSeq (E := E)
  exact ⟨b, hb, isometry_dualEmbed hb hn⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `dualClass b` is countable, hence pointwise measurable (Example 2.3.4, p. 174). -/
theorem isPointwiseMeasurable_dualClass (b : ℕ → StrongDual ℝ E) :
    IsPointwiseMeasurable (dualClass b) := by
  refine ⟨?_, dualClass b, subset_rfl, countable_range _, fun f hf =>
    ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  rintro _ ⟨k, rfl⟩
  exact (b k).continuous.measurable

end Embedding

/-! ### Normalized sums and the bootstrap in `E` -/

section Sums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The normalized centered sum** `n^{-1/2} ∑_{i<n} (yᵢ − m)`. -/
noncomputable def banachSum (m : E) {n : ℕ} (y : Fin n → E) : E :=
  (√(n : ℝ))⁻¹ • ∑ i, (y i - m)

/-- **Efron's bootstrap sum** `n^{-1/2} ∑_{j<n} (x_{I j} − n⁻¹ ∑ᵢ xᵢ)` for data `x` and the
index vector `I : Fin n → Fin n` of a resample. -/
noncomputable def banachBootProc {n : ℕ} (x : Fin n → E) (I : Fin n → Fin n) : E :=
  (√(n : ℝ))⁻¹ • ∑ j, (x (I j) - (n : ℝ)⁻¹ • ∑ i, x i)

variable [MeasurableSpace E]

/-- **The conditional law of the bootstrap sum given the data** `x`: the law of
`banachBootProc x I` for `I` uniform on `Fin n → Fin n`. -/
noncomputable def banachBootLaw {n : ℕ} (x : Fin n → E) : Measure E :=
  unifLaw (banachBootProc x)

instance {n : ℕ} (x : Fin n → E) : IsProbabilityMeasure (banachBootLaw x) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

variable {b : ℕ → StrongDual ℝ E}

omit [MeasurableSpace E] in
/-- The bootstrap process of `dualClass b` is the image of the bootstrap sum. -/
theorem bootProcLInf_dualClass (hb : ∀ k, ‖b k‖ ≤ 1)
    (hG : ∀ f ∈ dualClass b, ∀ z : E, |f z| ≤ ‖z‖) {n : ℕ} (x : Fin n → E)
    (I : Fin n → Fin n) : bootProcLInf hG x I = dualEmbed hb (banachBootProc x I) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨f, k, rfl⟩ := f
  rw [bootProcLInf_apply]
  show _ = (b k) (banachBootProc x I)
  rw [banachBootProc, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub, map_smul, map_sum, smul_eq_mul]

theorem bootLawLInf_dualClass [OpensMeasurableSpace E] (hb : ∀ k, ‖b k‖ ≤ 1)
    (hG : ∀ f ∈ dualClass b, ∀ z : E, |f z| ≤ ‖z‖) {n : ℕ} (x : Fin n → E) :
    bootLawLInf hG x = (banachBootLaw x).map (dualEmbed hb) := by
  rw [banachBootLaw, map_unifLaw _ (continuous_dualEmbed hb).measurable, bootLawLInf]
  congr 1
  funext I
  exact bootProcLInf_dualClass hb hG x I

/-- The empirical process of `dualClass b` is the image of the normalized sum centered at the
mean. -/
theorem empProcLInf_dualClass [CompleteSpace E] (hb : ∀ k, ‖b k‖ ≤ 1) {P : Measure E}
    (hP : Integrable (fun z : E => z) P) (hGi : Integrable (fun z : E => ‖z‖) P)
    (hG : ∀ f ∈ dualClass b, ∀ z : E, |f z| ≤ ‖z‖) {n : ℕ} (y : Fin n → E) :
    empProcLInf P hGi hG y = dualEmbed hb (banachSum (∫ z, z ∂P) y) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨f, k, rfl⟩ := f
  show empProc P (b k) y = (b k) (banachSum (∫ z, z ∂P) y)
  rw [empProc, banachSum, (b k).integral_comp_comm (φ := fun z : E => z) hP, map_smul,
    map_sum, smul_eq_mul]
  simp only [map_sub]

/-- As `empProcLInf_dualClass`, for the empirical process under pointwise finiteness. -/
theorem empProcLInfOf_dualClass [CompleteSpace E] (hb : ∀ k, ‖b k‖ ≤ 1) {P : Measure E}
    (hP : Integrable (fun z : E => z) P) (hB : IsPointwiseCenteredBounded P (dualClass b))
    {n : ℕ} (y : Fin n → E) :
    empProcLInfOf P hB y = dualEmbed hb (banachSum (∫ z, z ∂P) y) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨f, k, rfl⟩ := f
  show empProc P (b k) y = (b k) (banachSum (∫ z, z ∂P) y)
  rw [empProc, banachSum, (b k).integral_comp_comm (φ := fun z : E => z) hP, map_smul,
    map_sum, smul_eq_mul]
  simp only [map_sub]

end Sums

/-! ### Transfer of the central limit theorem -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E}

omit [CompleteSpace E] in
theorem measurable_banachSum (m : E) (n : ℕ) :
    Measurable fun y : Fin n → E => banachSum m y :=
  (Finset.measurable_sum _ fun i _ => by fun_prop).const_smul _

omit [CompleteSpace E] in
/-- The CLT on the given space holds on the canonical product space. -/
theorem weakConv_canonLaw_banachSum (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E} [IsProbabilityMeasure P]
    (hP : μ.map (Y 0) = P) {m : E} {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop
      ν) :
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => banachSum m (fun i : Fin n => canonSample i ω)) atTop ν := by
  intro f
  have hΦ : Measurable (fun ω i => Y i ω) := measurable_pi_iff.2 hY
  have hlaw : μ.map (fun ω i => Y i ω) = canonLaw P := by
    rw [map_seq_eq_infinitePi hY hind hid, hP]
  refine (hclt f).congr fun n => ?_
  have hS : Measurable fun y : ℕ → E => banachSum m (fun i : Fin n => y i) :=
    (measurable_banachSum m n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hfS := f.continuous.measurable.comp hS
  show outerExp μ (fun ω => f (banachSum m fun i : Fin n => Y i ω)) =
    outerExp (canonLaw P) (fun ω : ℕ → E => f (banachSum m fun i : Fin n => ω i))
  rw [outerExp_eq_integral (isBoundedMap_comp f _) (hfS.comp hΦ),
    outerExp_eq_integral (isBoundedMap_comp f _) hfS, ← hlaw]
  exact (integral_map hΦ.aemeasurable hfS.aestronglyMeasurable).symm

/-- **The CLT in `E` gives the empirical-process CLT for `dualClass b`** on the given space,
with limit `ι_*ν`, `ι = dualEmbed hb`. -/
theorem weakConv_empProcLInf_dualClass {b : ℕ → StrongDual ℝ E} (hb : ∀ k, ‖b k‖ ≤ 1)
    (hY : ∀ i, Measurable (Y i)) (hY1 : Integrable (Y 0) μ)
    (hGi : Integrable (fun z : E => ‖z‖) (μ.map (Y 0)))
    (hG : ∀ f ∈ dualClass b, ∀ z : E, |f z| ≤ ‖z‖) {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (Y 0)) hGi hG (fun i : Fin n => Y i ω)) atTop
      (ν.map (dualEmbed hb)) := by
  have hP : Integrable (fun z : E => z) (μ.map (Y 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hY1
  have hm : ∫ z, z ∂(μ.map (Y 0)) = ∫ ω, Y 0 ω ∂μ :=
    integral_map (hY 0).aemeasurable aestronglyMeasurable_id
  have heq : (fun n ω => empProcLInf (μ.map (Y 0)) hGi hG (fun i : Fin n => Y i ω)) =
      fun n ω => dualEmbed hb (banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) := by
    funext n ω
    rw [empProcLInf_dualClass hb hP, hm]
  rw [heq]
  exact hclt.map (continuous_dualEmbed hb)

/-- **Finite nets and asymptotic equicontinuity for `dualClass b` from the CLT in `E`**: the
hypotheses `hnet` and `haec` of the library's bootstrap theorems for Donsker classes, with
`P` the law of `Y₀`. Through `IsDonsker.isDonskerL2` on the canonical space (Theorem 1.5.7,
necessity, and Problem 2.1.2, p. 142), using tightness of `ν` (`E` is Polish), and
`Measure.le_map_apply` for the transfer back. -/
theorem net_and_equicontinuous_dualClass (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {b : ℕ → StrongDual ℝ E}
    (hb : ∀ k, ‖b k‖ ≤ 1) (hY1 : Integrable (Y 0) μ)
    (hY2w : ∀ L : StrongDual ℝ E, MemLp (fun ω => L (Y 0 ω)) 2 μ) {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hclt : WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) :
    (∀ ε : ℝ, 0 < ε → ∃ S : Finset (E → ℝ), (S : Set (E → ℝ)) ⊆ dualClass b ∧
      ∀ f ∈ dualClass b, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε) ∧
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ dualClass b, ∃ g ∈ dualClass b,
        eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η := by
  classical
  have hP : Integrable (fun z : E => z) (μ.map (Y 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hY1
  have hm : ∫ z, z ∂(μ.map (Y 0)) = ∫ ω, Y 0 ω ∂μ :=
    integral_map (hY 0).aemeasurable aestronglyMeasurable_id
  have hG := abs_le_norm_of_mem_dualClass hb
  have hFm : ∀ f ∈ dualClass b, Measurable f := by
    rintro _ ⟨k, rfl⟩
    exact (b k).continuous.measurable
  have hf2 : ∀ f ∈ dualClass b, MemLp f 2 (μ.map (Y 0)) := by
    rintro _ ⟨k, rfl⟩
    exact (memLp_map_measure_iff (b k).continuous.measurable.aestronglyMeasurable
      (hY 0).aemeasurable).2 (hY2w (b k))
  have hB := isPointwiseCenteredBounded_of_envelope hP.norm hG
  have hι := continuous_dualEmbed hb
  have hD : IsDonsker (μ.map (Y 0)) (dualClass b) := by
    refine ⟨hB, ν.map (dualEmbed hb), inferInstance,
      fun ε hε => ?_, ?_⟩
    · rcases lt_or_ge ε 1 with hε1 | hε1
      · have hr : ENNReal.ofReal (1 - ε) < ν univ := by
          rw [measure_univ]
          exact ENNReal.ofReal_lt_one.2 (by linarith)
        obtain ⟨K, -, ⟨hK, -⟩, hνK⟩ :=
          innerRegular_isCompact_isClosed_measurableSet_of_finite ν MeasurableSet.univ _ hr
        refine ⟨dualEmbed hb '' K, hK.image hι, hνK.le.trans ?_⟩
        exact (measure_mono (subset_preimage_image _ K)).trans
          (Measure.le_map_apply hι.measurable.aemeasurable _)
      · refine ⟨∅, isCompact_empty, ?_⟩
        rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
        exact zero_le
    · have hc := (weakConv_canonLaw_banachSum hY hind hid rfl (hm ▸ hclt)).map hι
      have heq : (fun n (ω : ℕ → E) => empProcLInfOf (μ.map (Y 0)) hB
          (fun i : Fin n => canonSample i ω)) = fun n ω =>
          dualEmbed hb (banachSum (∫ z, z ∂(μ.map (Y 0))) (fun i : Fin n => canonSample i ω)) := by
        funext n ω
        exact empProcLInfOf_dualClass hb hP hB _
      rw [heq]
      exact hc
  obtain ⟨-, hnet, haecC⟩ := hD.isDonskerL2 hFm hf2
    (fun _ hf => abs_integral_le_integral_of_envelope hP.norm hG hf)
  refine ⟨hnet, fun x hx η hη => ?_⟩
  obtain ⟨δ, hδ, hev⟩ := haecC x hx η hη
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  have hΦ : Measurable (fun ω i => Y i ω) := measurable_pi_iff.2 hY
  have := Measure.le_map_apply (μ := μ) hΦ.aemeasurable {ω' : ℕ → E | ∃ f ∈ dualClass b,
    ∃ g ∈ dualClass b, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
      x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => canonSample i ω')|}
  rw [map_seq_eq_infinitePi hY hind hid] at this
  exact this.trans hn

end Transfer

/-! ### The bootstrap central limit theorem in `E` -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E}

/-- **The almost sure bootstrap CLT in a separable Banach space** (Giné and Zinn (1990),
Theorem 2.4, p. 857, and Remark 2.5, p. 860, direction "CLT and `E‖Y₀‖² < ∞` ⇒ bootstrap almost
surely"; through van der Vaart and Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494): let
`Y₀, Y₁, …` be i.i.d. in a separable Banach space `E` with `E‖Y₀‖² < ∞` whose normalized sums
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly to `ν`. Then for almost every sample sequence the
conditional law of Efron's bootstrap sum given `Y₀, …, Y_{n−1}` converges to `ν` in the bounded
Lipschitz distance. The exceptional set is `μ`-null; its measurability is not asserted. -/
theorem ae_tendsto_dBL_banachBootLaw (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hY2 : MemLp (Y 0) 2 μ) {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν) atTop
      (𝓝 0) := by
  have := hclt.isProbabilityMeasure
  obtain ⟨b, hb, hiso⟩ := exists_isometry_dualEmbed (E := E)
  have hG := abs_le_norm_of_mem_dualClass hb
  have hG2 : MemLp (fun z : E => ‖z‖) 2 (μ.map (Y 0)) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id (hY 0).aemeasurable).2 hY2).norm
  obtain ⟨hnet, haec⟩ := net_and_equicontinuous_dualClass hY hind hid hb
    (hY2.integrable one_le_two) (fun L => L.comp_memLp' hY2) hclt
  obtain ⟨ν', hν', hw', hae⟩ := exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker hY
    hind hid (isPointwiseMeasurable_dualClass b) hG2 hG hnet haec
  have hw := weakConv_empProcLInf_dualClass hb hY (hY2.integrable one_le_two)
    (hG2.integrable one_le_two) hG hclt
  have hνeq : ν' = ν.map (dualEmbed hb) := hw'.unique hw
  filter_upwards [hae] with ω hω
  refine squeeze_zero (fun n => dBL_nonneg _ _) (fun n => ?_) hω
  rw [hνeq, bootLawLInf_dualClass hb]
  exact dBL_le_dBL_map_of_isometry _ _ hiso hiso.continuous.measurable

/-- **The bootstrap CLT in outer probability in a separable Banach space** (Giné and Zinn
(1990), Theorem 3.1, p. 862, direction (a) ⇒ (b), applied to a countable norming class, which is
in `M(P)` (p. 854); Giné and Zinn state no Banach-space form of it; through van der Vaart
and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494): let `Y₀, Y₁, …` be i.i.d. in a
separable Banach space `E` with `E‖Y₀‖ < ∞` and `E (L Y₀)² < ∞` for every continuous linear
functional `L`, whose normalized sums `n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly to `ν`.
Then `P*(d_BL(L*ₙ, ν) > ε) → 0` for every `ε > 0`, where `L*ₙ` is the conditional law of Efron's
bootstrap sum given `Y₀, …, Y_{n−1}`. Both moment conditions follow from the CLT (even under
the Bochner convention `∫ Y₀ = 0` for non-integrable `Y₀`, the CLT forces `E‖Y₀‖ < ∞` and then
`EY₀ = 0`); the library does not formalize that step (see the module docstring). -/
theorem tendsto_measure_dBL_banachBootLaw (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hY1 : Integrable (Y 0) μ)
    (hY2w : ∀ L : StrongDual ℝ E, MemLp (fun ω => L (Y 0 ω)) 2 μ) {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν})
      atTop (𝓝 0) := by
  have := hclt.isProbabilityMeasure
  obtain ⟨b, hb, hiso⟩ := exists_isometry_dualEmbed (E := E)
  have hG := abs_le_norm_of_mem_dualClass hb
  have hGi : Integrable (fun z : E => ‖z‖) (μ.map (Y 0)) :=
    ((integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hY1).norm
  have hf2 : ∀ f ∈ dualClass b, MemLp f 2 (μ.map (Y 0)) := by
    rintro _ ⟨k, rfl⟩
    exact (memLp_map_measure_iff (b k).continuous.measurable.aestronglyMeasurable
      (hY 0).aemeasurable).2 (hY2w (b k))
  obtain ⟨hnet, haec⟩ := net_and_equicontinuous_dualClass hY hind hid hb hY1 hY2w hclt
  obtain ⟨ν', hν', hw', hlim⟩ :=
    exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_pointwise hY hind hid
      (isPointwiseMeasurable_dualClass b) hGi hG hf2 hnet haec
  have hw := weakConv_empProcLInf_dualClass hb hY hY1 hGi hG hclt
  have hνeq : ν' = ν.map (dualEmbed hb) := hw'.unique hw
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim ε hε)
    (fun n => zero_le) (fun n => measure_mono fun ω hω => ?_)
  have hle : dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν ≤
      dBL (bootLawLInf hG (fun i : Fin n => Y i ω)) ν' := by
    rw [hνeq, bootLawLInf_dualClass hb]
    exact dBL_le_dBL_map_of_isometry _ _ hiso hiso.continuous.measurable
  exact lt_of_lt_of_le hω hle

end Main

end EmpiricalProcess
