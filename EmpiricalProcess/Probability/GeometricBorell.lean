/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BobkovSets
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

/-!
# The geometric Borell inequality

van der Vaart and Wellner (2023), Appendix A.2, Proposition A.2.13 (p. 612): for a zero-mean
Gaussian random element `X` of a separable Banach space with reproducing kernel Hilbert space
unit ball `𝔹₁`, every Borel set `A` and every `ε > 0`,
`P(X ∈ A + ε𝔹₁) ≥ Φ(Φ⁻¹(P(X ∈ A)) + ε)`. Throughout, `Φ` is the distribution function of
`N(0, 1)`, `Z = (Z₀, Z₁, …)` is an i.i.d. `N(0, 1)` sequence with law `gaussianSeq` on `ℝ^ℕ`, and
`X = ∑ⱼ Zⱼ hⱼ` is a Gaussian series in a real Banach space.

## Main results

* `map_seqJoin`, `gaussianSeq_eq_lintegral`: `N(0, 1)^ℕ` splits as `N(0, 1)^n ⊗ N(0, 1)^ℕ`
  (first `n` coordinates and the tail), with Fubini for sections `A_w ⊆ ℝⁿ` at the tail `w`.
* `exists_gaussianSeq_seqSection_lt_le`: the section probabilities `γₙ(A_w)` converge in
  probability (from below) to `P(A)`.
* `cdf_add_le_gaussianSeq_l2Thickening` (outer measure) and
  `exists_measurableSet_subset_l2Thickening` (a Borel subset): **the Gaussian isoperimetric
  inequality in `ℝ^ℕ` with the `ℓ²` distance**, `P(Z ∈ A) ≥ Φ(a) ⟹
  P(‖Z − A‖₂ < ε) ≥ Φ(a + ε)`; this is the core of the book's proof of Proposition A.2.13.
* `exists_measurableSet_subset_seriesPreimage_add_smul` (canonical space) and
  `exists_measurableSet_subset_preimage_add_smul` (any probability space): **Proposition A.2.13**
  for `X = ∑ⱼ Zⱼ hⱼ`, with `𝔹₁` the image of the open unit ball of `ℓ²` (`seriesUnitBall`).
* `exists_measurableSet_subset_seriesPreimage_single`: non-vacuity (`X = Z₀`, `A = (−∞, 0]`).

## Method

The book approximates `A₀ = {z : ∑ⱼ zⱼ hⱼ ∈ A}` from inside by compact sets, projects onto the
first `n` coordinates, applies Corollary A.2.12 in `ℝⁿ` and passes to the limit by the
portmanteau theorem. Here the first `n` coordinates are split off instead: for every tail `w`,
the `ℓ²`-enlargement of `A₀` contains `(A_w)^ε × {w}`, so by Corollary A.2.12 in `ℝⁿ`
(`GaussianIsoperimetry.gaussianIsoperimetricInequality`) and Fubini,
`P*(‖Z − A₀‖₂ < ε) ≥ Φ(a' + ε) P(γₙ(A_w) ≥ Φ(a'))`. The last probability tends to `1` for
`Φ(a') < P(A₀)`: a cylinder set `C` close to `A₀` has constant sections for large `n`, and
`E|γₙ(A_w) − γₙ(C_w)| ≤ P(A₀ Δ C)`. The Borel subset comes from compact subsets of `A₀`, whose
closed `ℓ²`-enlargements are closed in the product topology (the `ℓ²` distance is lower
semicontinuous there).

## Deviations from the book

* **Representation.** The Gaussian element is given by its series: `hX` assumes
  `X = ∑ⱼ Zⱼ hⱼ` almost surely, as limit of the partial sums. The book takes this
  representation, with `hⱼ` an orthonormal basis of the reproducing kernel Hilbert space, from
  van der Vaart and van Zanten (2008), *Reproducing kernel Hilbert spaces of Gaussian priors*,
  Section 4; it is proved in `GaussianSeriesRepresentation.lean`, and
  `GaussianBanachIsoperimetry.lean` derives the proposition for every Gaussian measure on a
  separable Banach space without this hypothesis. The sequence `hⱼ` is arbitrary (no
  orthonormality), `𝔹₁` is `seriesUnitBall h` (the open unit ball of the reproducing kernel
  Hilbert space of `X` for every such `hⱼ`), and the Banach space only needs to be complete.
* **Measurability.** The book reads `P(X ∈ A + ε𝔹₁)` in the completion of the law of `X`. Here
  the conclusion gives a measurable subset of the event of probability at least `Φ(a + ε)`
  (inner-measure form), which implies every such reading.
* **`Φ`-form.** The hypothesis `Φ(a) ≤ P(X ∈ A)` for a real `a` replaces `Φ⁻¹(P(X ∈ A))`; with
  `a = Φ⁻¹(P(X ∈ A))` it is the book's inequality, and for `P(X ∈ A) = 0` there is nothing to
  prove.
-/

namespace EmpiricalProcess
namespace GeometricBorell

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology symmDiff Pointwise

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- The law of an i.i.d. standard normal sequence, `N(0, 1)^ℕ` on `ℝ^ℕ`. -/
noncomputable abbrev gaussianSeq : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The standard Gaussian product measure `N(0, 1)^n` on `ℝ^n = Fin n → ℝ`. -/
noncomputable abbrev gaussianFin (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- Gluing the first `n` coordinates `x` and the tail `w` into one sequence. -/
def seqJoin (n : ℕ) (p : (Fin n → ℝ) × (ℕ → ℝ)) : ℕ → ℝ :=
  fun j => if h : j < n then p.1 ⟨j, h⟩ else p.2 (j - n)

lemma measurable_seqJoin (n : ℕ) : Measurable (seqJoin n) := by
  rw [measurable_pi_iff]
  intro j
  by_cases h : j < n
  · simp only [seqJoin, h, dite_true]; fun_prop
  · simp only [seqJoin, h, dite_false]; fun_prop

lemma seqJoin_preimage_pi (n : ℕ) (s : Finset ℕ) (t : ℕ → Set ℝ) :
    seqJoin n ⁻¹' (s : Set ℕ).pi t =
      (univ.pi fun i : Fin n => if (i : ℕ) ∈ s then t i else univ) ×ˢ
        ((Finset.image (fun j => j - n) (s.filter (n ≤ ·)) : Set ℕ).pi
          fun k => t (k + n)) := by
  ext ⟨x, w⟩
  simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, true_implies,
    Finset.coe_image, Finset.coe_filter, mem_image, mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro H
    refine ⟨fun i => ?_, fun k j hj hnj hk => ?_⟩
    · split_ifs with hi
      · have := H i hi
        simpa [seqJoin, i.2] using this
      · exact mem_univ _
    · subst hk
      have := H j hj
      have hj' : ¬ j < n := by omega
      simpa [seqJoin, hj', Nat.sub_add_cancel hnj] using this
  · rintro ⟨H1, H2⟩ j hj
    by_cases hjn : j < n
    · have := H1 ⟨j, hjn⟩
      simp only [hj, ite_true] at this
      simpa [seqJoin, hjn] using this
    · have := H2 (j - n) j hj (by omega) rfl
      simpa [seqJoin, hjn, Nat.sub_add_cancel (not_lt.1 hjn)] using this

/-- **Splitting `N(0, 1)^ℕ`.** Under `N(0, 1)^n ⊗ N(0, 1)^ℕ`, the glued sequence `seqJoin n`
has law `N(0, 1)^ℕ`. -/
theorem map_seqJoin (n : ℕ) :
    ((gaussianFin n).prod gaussianSeq).map (seqJoin n) = gaussianSeq := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have htail : ∀ k ∈ Finset.image (fun j => j - n) (s.filter (n ≤ ·)), MeasurableSet (t (k + n)) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
    rw [Nat.sub_add_cancel hnj]
    exact ht j hj
  rw [Measure.map_apply (measurable_seqJoin n)
    (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi), seqJoin_preimage_pi,
    Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ htail]
  have h1 : ∏ i : Fin n, gaussianReal 0 1 (if (i : ℕ) ∈ s then t i else univ) =
      ∏ j ∈ s.filter (· < n), gaussianReal 0 1 (t j) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => gaussianReal 0 1 (if j ∈ s then t j else univ))]
    have : s.filter (· < n) = (Finset.range n).filter (· ∈ s) := by
      ext j; simp [and_comm]
    rw [this, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : ∏ k ∈ Finset.image (fun j => j - n) (s.filter (n ≤ ·)), gaussianReal 0 1 (t (k + n))
      = ∏ j ∈ s.filter (fun j => ¬ j < n), gaussianReal 0 1 (t j) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr (by ext j; simp [not_lt]) fun j hj => ?_
      simp only [Finset.mem_filter] at hj
      rw [Nat.sub_add_cancel (not_lt.1 hj.2)]
    · intro a ha b hb hab
      simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb
      simp only at hab
      omega
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

/-- The section of `A ⊆ ℝ^ℕ` at the tail `w`: the first `n` coordinates completing `w` to a
point of `A`. -/
def seqSection (n : ℕ) (A : Set (ℕ → ℝ)) (w : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x | seqJoin n (x, w) ∈ A}

lemma measurableSet_seqSection (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) (w : ℕ → ℝ) :
    MeasurableSet (seqSection n A w) :=
  (measurable_seqJoin n).comp measurable_prodMk_right hA

lemma measurable_gaussianFin_seqSection (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    Measurable fun w => gaussianFin n (seqSection n A w) :=
  measurable_measure_prodMk_right ((measurable_seqJoin n) hA)

/-- Fubini for the splitting: `P(A) = ∫ γₙ(A_w) dP(w)`. -/
theorem gaussianSeq_eq_lintegral (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    gaussianSeq A = ∫⁻ w, gaussianFin n (seqSection n A w) ∂gaussianSeq := by
  conv_lhs => rw [← map_seqJoin n]
  rw [Measure.map_apply (measurable_seqJoin n) hA, Measure.prod_apply_symm
    ((measurable_seqJoin n) hA)]
  rfl

/-- Fubini for the splitting, for an arbitrary set (outer measure): `P*(T) ≥ ∫ γₙ(T_w) dP(w)`
(a lower Lebesgue integral when `w ↦ γₙ(T_w)` is not measurable). -/
theorem lintegral_le_gaussianSeq (n : ℕ) (T : Set (ℕ → ℝ)) :
    ∫⁻ w, gaussianFin n (seqSection n T w) ∂gaussianSeq ≤ gaussianSeq T := by
  rw [← measure_toMeasurable T, gaussianSeq_eq_lintegral n (measurableSet_toMeasurable _ T)]
  refine lintegral_mono fun w => measure_mono fun x hx => ?_
  exact subset_toMeasurable _ _ hx


lemma seqSection_cylinder {s : Finset ℕ} {S : Set ((i : s) → ℝ)} {n : ℕ}
    (hs : ∀ i ∈ s, i < n) (w : ℕ → ℝ) :
    seqSection n (cylinder (α := fun _ : ℕ => ℝ) s S) w =
      seqSection n (cylinder (α := fun _ : ℕ => ℝ) s S) 0 := by
  ext x
  simp only [seqSection, mem_ofPred_eq, mem_cylinder]
  have : s.restrict (seqJoin n (x, w)) = s.restrict (seqJoin n (x, 0)) := by
    funext i
    simp [Finset.restrict, seqJoin, hs i i.2]
  rw [this]

lemma seqSection_symmDiff (n : ℕ) (A C : Set (ℕ → ℝ)) (w : ℕ → ℝ) :
    seqSection n (C ∆ A) w = seqSection n C w ∆ seqSection n A w :=
  preimage_symmDiff _ _

/-- **The sections of a set have asymptotically constant measure.** For a Borel set
`A ⊆ ℝ^ℕ`, the conditional probability `γₙ(A_w)` of `A` given the coordinates after `n`
converges in probability to `P(A)`; here only the lower half: for `q < P(A)`,
`P(γₙ(A_w) < q) → 0`. -/
theorem exists_gaussianSeq_seqSection_lt_le {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) {q : ℝ}
    (hq : q < gaussianSeq.real A) {η : ℝ} (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, gaussianSeq.real {w | (gaussianFin n).real (seqSection n A w) < q} ≤ η := by
  set μ := gaussianSeq
  set d := (μ.real A - q) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hδ : 0 < d * min η 1 := mul_pos hd0 (lt_min hη one_pos)
  obtain ⟨C, hCcyl, hC⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) (isSetRing_measurableCylinders (α := fun _ : ℕ => ℝ))
    ⟨{univ}, countable_singleton _,
      by simpa using univ_mem_measurableCylinders (fun _ : ℕ => ℝ), by simp⟩
    generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hCcyl
  refine ⟨s.sup id + 1, fun n hn => ?_⟩
  have hs : ∀ i ∈ s, i < n := fun i hi =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hn
  set C := cylinder (α := fun _ : ℕ => ℝ) s S with hCdef
  have hCm : MeasurableSet C := hS.cylinder
  have hμC : μ.real C = (gaussianFin n).real (seqSection n C 0) := by
    rw [measureReal_def, gaussianSeq_eq_lintegral n hCm]
    simp_rw [hCdef, seqSection_cylinder hs]
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  have hsymm : μ.real (C ∆ A) ≤ d * min η 1 :=
    ENNReal.toReal_le_of_le_ofReal hδ.le hC.le
  have hcA := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hCm.nullMeasurableSet
    hA.nullMeasurableSet
  have hmin : min η 1 ≤ 1 := min_le_right _ _
  have hCA : μ.real A - d ≤ μ.real C := by
    have := (abs_le.1 hcA).1
    nlinarith
  have hsub : {w | (gaussianFin n).real (seqSection n A w) < q} ⊆
      {w | ENNReal.ofReal d ≤ gaussianFin n (seqSection n (C ∆ A) w)} := by
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    have h1 := abs_measureReal_sub_le_measureReal_symmDiff (μ := gaussianFin n)
      (measurableSet_seqSection n hCm w).nullMeasurableSet
      (measurableSet_seqSection n hA w).nullMeasurableSet
    rw [← seqSection_symmDiff] at h1
    have h2 := (abs_le.1 h1).2
    rw [seqSection_cylinder hs w, ← hμC] at h2
    refine ENNReal.ofReal_le_of_le_toReal ?_
    change d ≤ (gaussianFin n).real _
    linarith
  have hmeas : Measurable fun w => gaussianFin n (seqSection n (C ∆ A) w) :=
    measurable_gaussianFin_seqSection n (hCm.symmDiff hA)
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas.aemeasurable (μ := μ) (ENNReal.ofReal d)
  rw [← gaussianSeq_eq_lintegral n (hCm.symmDiff hA)] at hmarkov
  have hlt : ENNReal.ofReal d * μ {w | ENNReal.ofReal d ≤ gaussianFin n (seqSection n (C ∆ A) w)}
      ≤ ENNReal.ofReal d * ENNReal.ofReal η := by
    refine hmarkov.trans (hC.le.trans ?_)
    rw [← ENNReal.ofReal_mul hd0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hd0.le)
  have hle := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hd0).ne'
    ENNReal.ofReal_ne_top).1 hlt
  exact (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal hη.le hle)

/-- The Gaussian isoperimetric inequality on `ℝⁿ` with the product measure `N(0, 1)^n` and the
Euclidean distance. -/
theorem cdf_add_le_gaussianFin {n : ℕ} {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ (gaussianFin n).real B) :
    Φ (a + ε) ≤ (gaussianFin n).real
      {x | ∃ y ∈ B, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) < ε} := by
  have hmap := map_pi_eq_stdGaussian (ι := Fin n)
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  set B' : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' B
  have hB' : MeasurableSet B' := hB.preimage (by fun_prop)
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B' = (gaussianFin n).real B := by
    rw [← hmap, map_measureReal_apply hto hB']
    rfl
  have key := GaussianIsoperimetry.gaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin n))
    hB' hε (by rw [h1]; exact ha)
  rw [← hmap, map_measureReal_apply hto isOpen_thickening.measurableSet] at key
  convert key using 2
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_thickening_iff, B']
  constructor
  · rintro ⟨y, hy, hd⟩
    exact ⟨WithLp.toLp 2 y, by simpa using hy, hd⟩
  · rintro ⟨z, hz, hd⟩
    exact ⟨WithLp.ofLp z, hz, by simpa using hd⟩

/-- The squared `ℓ²` distance `∑ⱼ (zⱼ − aⱼ)²` between two real sequences, in `[0, ∞]`. -/
noncomputable def l2Dist2 (z a : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal ((z j - a j) ^ 2)

/-- The open `ℓ²`-enlargement `{z : ∃ a ∈ A, ‖z − a‖₂ < ε}` of a set `A ⊆ ℝ^ℕ`. -/
def l2Thickening (ε : ℝ) (A : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {z | ∃ a ∈ A, l2Dist2 z a < ENNReal.ofReal (ε ^ 2)}

lemma l2Dist2_seqJoin {n : ℕ} (x y : Fin n → ℝ) (w : ℕ → ℝ) :
    l2Dist2 (seqJoin n (x, w)) (seqJoin n (y, w)) =
      ENNReal.ofReal (dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    l2Dist2, tsum_eq_sum (s := Finset.range n)]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [seqJoin, i.2, Real.dist_eq, sq_abs]
  · intro j hj
    have : ¬ j < n := by simpa using hj
    simp [seqJoin, this]

lemma subset_seqSection_l2Thickening {n : ℕ} (A : Set (ℕ → ℝ)) (w : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    {x | ∃ y ∈ seqSection n A w, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) < ε} ⊆
      seqSection n (l2Thickening ε A) w := by
  rintro x ⟨y, hy, hd⟩
  refine ⟨seqJoin n (y, w), hy, ?_⟩
  rw [l2Dist2_seqJoin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact pow_lt_pow_left₀ hd dist_nonneg two_ne_zero

/-- If `p ∈ [0, 1]` and `p g ≤ r` for some `g ≥ 1 − η`, for every `η > 0`, then `p ≤ r`. -/
lemma le_of_forall_one_sub_le_mul {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ∀ η > 0, ∃ g, 1 - η ≤ g ∧ p * g ≤ r) : p ≤ r := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨g, hg, hpg⟩ := h η hη
  nlinarith

/-- **The Gaussian isoperimetric inequality in `ℝ^ℕ` with the `ℓ²` distance** (outer-measure
form; the core of the proof of Proposition A.2.13 in vdV&W (2023), p. 612). For
`Z = (Z₀, Z₁, …)` i.i.d. `N(0, 1)`, every Borel `A ⊆ ℝ^ℕ`, every real `a` and every `ε > 0`,
`P(Z ∈ A) ≥ Φ(a)` implies `P*(‖Z − A‖₂ < ε) ≥ Φ(a + ε)`. The event need not be
measurable; `gaussianSeq` of it is the outer measure. See
`exists_measurableSet_subset_l2Thickening` for a measurable subset of the same size. -/
theorem cdf_add_le_gaussianSeq_l2Thickening {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ gaussianSeq.real A) :
    Φ (a + ε) ≤ gaussianSeq.real (l2Thickening ε A) := by
  set μ := gaussianSeq
  set T := l2Thickening ε A
  have step : ∀ a', Φ a' < μ.real A → Φ (a' + ε) ≤ μ.real T := by
    intro a' ha'
    refine le_of_forall_one_sub_le_mul (cdf_nonneg _ _) (cdf_le_one _ _) fun η hη => ?_
    obtain ⟨n, hn⟩ : ∃ n, μ.real {w | (gaussianFin n).real (seqSection n A w) < Φ a'} ≤ η := by
      obtain ⟨N, hN⟩ := exists_gaussianSeq_seqSection_lt_le hA ha' hη
      exact ⟨N, hN N le_rfl⟩
    set bad := {w | (gaussianFin n).real (seqSection n A w) < Φ a'}
    have hbad : MeasurableSet bad :=
      measurableSet_lt (measurable_gaussianFin_seqSection n hA).ennreal_toReal measurable_const
    refine ⟨μ.real badᶜ, ?_, ?_⟩
    · rw [measureReal_compl hbad, probReal_univ]; linarith
    have hpt : ∀ w ∈ badᶜ, ENNReal.ofReal (Φ (a' + ε)) ≤ gaussianFin n (seqSection n T w) := by
      intro w hw
      simp only [bad, mem_compl_iff, mem_ofPred_eq, not_lt] at hw
      have := cdf_add_le_gaussianFin (measurableSet_seqSection n hA w) hε hw
      calc ENNReal.ofReal (Φ (a' + ε))
          ≤ ENNReal.ofReal ((gaussianFin n).real
              {x | ∃ y ∈ seqSection n A w, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) < ε}) :=
            ENNReal.ofReal_le_ofReal this
        _ ≤ gaussianFin n
              {x | ∃ y ∈ seqSection n A w, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) < ε} :=
            ENNReal.ofReal_toReal_le
        _ ≤ gaussianFin n (seqSection n T w) :=
            measure_mono (subset_seqSection_l2Thickening A w hε)
    have hlint : ENNReal.ofReal (Φ (a' + ε)) * μ badᶜ ≤ μ T := by
      calc ENNReal.ofReal (Φ (a' + ε)) * μ badᶜ
          = ∫⁻ w, badᶜ.indicator (fun _ => ENNReal.ofReal (Φ (a' + ε))) w ∂μ := by
            rw [lintegral_indicator_const hbad.compl]
        _ ≤ ∫⁻ w, gaussianFin n (seqSection n T w) ∂μ := by
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ badᶜ
            · rw [indicator_of_mem hw]; exact hpt w hw
            · rw [indicator_of_notMem hw]; exact zero_le
        _ ≤ μ T := lintegral_le_gaussianSeq n T
    have := ENNReal.toReal_mono (measure_ne_top μ T) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (cdf_nonneg _ _)] at this
  have hlim : Tendsto (fun a' => Φ (a' + ε)) (𝓝[<] a) (𝓝 (Φ (a + ε))) :=
    ((GaussianIsoperimetry.continuous_cdf_stdGaussian.comp
      (continuous_id.add continuous_const : Continuous fun x : ℝ => x + ε)).tendsto a).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun a' ha' =>
    step a' (lt_of_lt_of_le (GaussianIsoperimetry.strictMono_cdf_stdGaussian ha') ha))


/-! ### A measurable subset of the enlargement -/

lemma lowerSemicontinuous_l2Dist2 :
    LowerSemicontinuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => l2Dist2 p.1 p.2 :=
  lowerSemicontinuous_tsum fun j =>
    (ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => (p.1 j - p.2 j) ^ 2)).lowerSemicontinuous

/-- For compact `K ⊆ ℝ^ℕ` (product topology), the closed `ℓ²`-enlargement
`{z : ∃ a ∈ K, ‖z − a‖₂² ≤ r}` is closed. -/
lemma isClosed_setOf_exists_l2Dist2_le {K : Set (ℕ → ℝ)} (hK : IsCompact K) (r : ℝ≥0∞) :
    IsClosed {z | ∃ a ∈ K, l2Dist2 z a ≤ r} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosed {p : (ℕ → ℝ) × K | l2Dist2 p.1 p.2 ≤ r} := by
    have hf : LowerSemicontinuous fun p : (ℕ → ℝ) × K => l2Dist2 p.1 p.2 :=
      lowerSemicontinuous_tsum fun j => by
        have h1 : Continuous fun p : (ℕ → ℝ) × K => p.1 j :=
          (continuous_apply j).comp continuous_fst
        have h2 : Continuous fun p : (ℕ → ℝ) × K => (p.2 : ℕ → ℝ) j :=
          (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
        exact (ENNReal.continuous_ofReal.comp ((h1.sub h2).pow 2)).lowerSemicontinuous
    exact hf.isClosed_preimage r
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext z
  constructor
  · rintro ⟨a, ha, hz⟩
    exact ⟨(z, ⟨a, ha⟩), hz, rfl⟩
  · rintro ⟨⟨z', a, ha⟩, hz, rfl⟩
    exact ⟨a, ha, hz⟩

/-- **The Gaussian isoperimetric inequality in `ℝ^ℕ` with the `ℓ²` distance** (inner form; the
core of the proof of Proposition A.2.13 in vdV&W (2023), p. 612). For `Z = (Z₀, Z₁, …)`
i.i.d. `N(0, 1)`, every Borel `A ⊆ ℝ^ℕ`, every real `a` and every `ε > 0` with
`P(Z ∈ A) ≥ Φ(a)`, the event `{‖Z − A‖₂ < ε}` contains a Borel set of probability at least
`Φ(a + ε)`. -/
theorem exists_measurableSet_subset_l2Thickening {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ gaussianSeq.real A) :
    ∃ S, MeasurableSet S ∧ S ⊆ l2Thickening ε A ∧ Φ (a + ε) ≤ gaussianSeq.real S := by
  set μ := gaussianSeq
  set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hu
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hu1 : ∀ k, u k ≤ 1 := fun k => by
    simp only [hu]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hK : ∀ k, ∃ K ⊆ A, IsCompact K ∧ Φ (a - u k) ≤ μ.real K := by
    intro k
    have hlt : Φ (a - u k) < μ.real A :=
      lt_of_lt_of_le (GaussianIsoperimetry.strictMono_cdf_stdGaussian (by linarith [hu0 k])) ha
    obtain ⟨K, hKA, hKc, hKm⟩ := hA.exists_isCompact_lt_add (measure_ne_top μ A)
      (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne'
    refine ⟨K, hKA, hKc, ?_⟩
    have := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K,
      ENNReal.ofReal_ne_top⟩) hKm
    rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_pos.2 hlt).le] at this
    change μ.real A < μ.real K + (μ.real A - Φ (a - u k)) at this
    linarith
  choose K hKA hKc hKm using hK
  set e : ℕ → ℝ := fun k => ε - ε / 2 * u k with he
  have he0 : ∀ k, 0 < e k := fun k => by
    simp only [he]; nlinarith [hu1 k, hu0 k]
  have he1 : ∀ k, e k < ε := fun k => by
    simp only [he]; nlinarith [hu0 k]
  set S : ℕ → Set (ℕ → ℝ) := fun k => {z | ∃ y ∈ K k, l2Dist2 z y ≤ ENNReal.ofReal (e k ^ 2)}
  have hSc : ∀ k, IsClosed (S k) := fun k => isClosed_setOf_exists_l2Dist2_le (hKc k) _
  refine ⟨⋃ k, S k, MeasurableSet.iUnion fun k => (hSc k).measurableSet, ?_, ?_⟩
  · simp only [iUnion_subset_iff]
    rintro k z ⟨y, hy, hz⟩
    refine ⟨y, hKA k hy, hz.trans_lt ?_⟩
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact pow_lt_pow_left₀ (he1 k) (he0 k).le two_ne_zero
  · have hlow : ∀ k, Φ (a - u k + e k) ≤ μ.real (⋃ k, S k) := by
      intro k
      refine (cdf_add_le_gaussianSeq_l2Thickening (hKc k).measurableSet (he0 k)
        (hKm k)).trans ?_
      refine measureReal_mono ((show l2Thickening (e k) (K k) ⊆ S k from
        fun z ⟨y, hy, hz⟩ => ⟨y, hy, hz.le⟩).trans (subset_iUnion S k))
    have hu' : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k => Φ (a - u k + e k)) atTop (𝓝 (Φ (a + ε))) := by
      have h1 : Tendsto (fun k => a - u k + e k) atTop (𝓝 (a - 0 + (ε - ε / 2 * 0))) :=
        (tendsto_const_nhds.sub hu').add (tendsto_const_nhds.sub (hu'.const_mul _))
      simp only [sub_zero, mul_zero] at h1
      exact (GaussianIsoperimetry.continuous_cdf_stdGaussian.tendsto _).comp h1
    exact le_of_tendsto' hlim hlow

/-! ### Gaussian series in a Banach space -/

section Banach

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The coefficient sequences `z ∈ ℝ^ℕ` for which the series `∑ⱼ zⱼ hⱼ` converges in `B` (as the
limit of its partial sums `∑_{j<n} zⱼ hⱼ`) to a point of `A`. -/
def seriesPreimage (h : ℕ → B) (A : Set B) : Set (ℕ → ℝ) :=
  {z | ∃ y ∈ A, Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 y)}

/-- The image `{∑ⱼ αⱼ hⱼ : ∑ⱼ αⱼ² < 1}` of the open unit ball of `ℓ²` under the series map
(series converging in `B`). Whenever `X = ∑ⱼ Zⱼ hⱼ` converges almost surely, this is the open
unit ball `𝔹₁` of the reproducing kernel Hilbert space of `X` (that space is the image of `ℓ²`
with the quotient norm `‖y‖ = inf {‖α‖₂ : ∑ⱼ αⱼ hⱼ = y}`); `hⱼ` need not be orthonormal. -/
def seriesUnitBall (h : ℕ → B) : Set B :=
  {y | ∃ α : ℕ → ℝ, ∑' j, ENNReal.ofReal (α j ^ 2) < 1 ∧
    Tendsto (fun n => ∑ j ∈ Finset.range n, α j • h j) atTop (𝓝 y)}

lemma continuous_partialSum (h : ℕ → B) (n : ℕ) :
    Continuous fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z j • h j :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

variable [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]

omit [MeasurableSpace B] [BorelSpace B] in
lemma measurableSet_setOf_exists_tendsto_partialSum (h : ℕ → B) :
    MeasurableSet {z : ℕ → ℝ | ∃ y, Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop
      (𝓝 y)} :=
  StronglyMeasurable.measurableSet_exists_tendsto (l := atTop)
    (f := fun n (z : ℕ → ℝ) => ∑ j ∈ Finset.range n, z j • h j)
    fun n => (continuous_partialSum h n).stronglyMeasurable

lemma measurableSet_seriesPreimage (h : ℕ → B) {A : Set B} (hA : MeasurableSet A) :
    MeasurableSet (seriesPreimage h A) := by
  set L := {z : ℕ → ℝ | ∃ y, Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 y)}
  have hlim : Measurable fun z : ℕ → ℝ =>
      limUnder atTop (fun n => ∑ j ∈ Finset.range n, z j • h j) :=
    (StronglyMeasurable.limUnder (l := atTop)
      (f := fun n (z : ℕ → ℝ) => ∑ j ∈ Finset.range n, z j • h j)
      fun n => (continuous_partialSum h n).stronglyMeasurable).measurable
  have : seriesPreimage h A = L ∩ (fun z : ℕ → ℝ =>
      limUnder atTop (fun n => ∑ j ∈ Finset.range n, z j • h j)) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ⟨⟨y, hz⟩, by simpa [hz.limUnder_eq] using hy⟩
    · rintro ⟨⟨y, hz⟩, hzA⟩
      exact ⟨y, by simpa [mem_preimage, hz.limUnder_eq] using hzA, hz⟩
  rw [this]
  exact (measurableSet_setOf_exists_tendsto_partialSum h).inter (hlim hA)

omit [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- If the series of `z` converges to `y_z`, the series of `a ∈ seriesPreimage h A` converges to
a point of `A`, and `‖z − a‖₂ < ε`, then `y_z ∈ A + ε 𝔹₁`. -/
lemma mem_seriesPreimage_add_smul {h : ℕ → B} {A : Set B} {ε : ℝ} (hε : 0 < ε)
    {z : ℕ → ℝ} (hz : z ∈ l2Thickening ε (seriesPreimage h A)) {yz : B}
    (hyz : Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 yz)) :
    z ∈ seriesPreimage h (A + ε • seriesUnitBall h) := by
  obtain ⟨a', ⟨ya, hya, hta⟩, hd⟩ := hz
  refine ⟨yz, ?_, hyz⟩
  have hε2 : 0 < ε ^ 2 := by positivity
  set α : ℕ → ℝ := fun j => (z j - a' j) / ε
  have hα : ∑' j, ENNReal.ofReal (α j ^ 2) < 1 := by
    have : ∀ j, ENNReal.ofReal (α j ^ 2) =
        ENNReal.ofReal ((z j - a' j) ^ 2) * (ENNReal.ofReal (ε ^ 2))⁻¹ := by
      intro j
      rw [div_pow, ENNReal.ofReal_div_of_pos hε2, div_eq_mul_inv]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv,
      ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hε2).ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul]
    exact hd
  have hsum : ∀ n, ∑ j ∈ Finset.range n, α j • h j =
      ε⁻¹ • (∑ j ∈ Finset.range n, z j • h j - ∑ j ∈ Finset.range n, a' j • h j) := by
    intro n
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [α, ← sub_smul, smul_smul, div_eq_inv_mul]
  have hαt : Tendsto (fun n => ∑ j ∈ Finset.range n, α j • h j) atTop
      (𝓝 (ε⁻¹ • (yz - ya))) := by
    simp_rw [hsum]
    exact (hyz.sub hta).const_smul _
  have : yz = ya + ε • (ε⁻¹ • (yz - ya)) := by
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
  rw [this]
  exact Set.add_mem_add hya (Set.smul_mem_smul_set ⟨α, hα, hαt⟩)

/-- **Proposition A.2.13 (geometric Borell inequality) on the canonical space** (vdV&W (2023),
p. 612). Let `hⱼ` be any sequence in a real Banach space `B` such that the Gaussian series
`X(z) = ∑ⱼ zⱼ hⱼ` converges for `N(0, 1)^ℕ`-almost every `z`, and let `𝔹₁` be the image of the
open unit ball of `ℓ²` under the series map (`seriesUnitBall`). For every Borel `A ⊆ B`, every
`a` and every `ε > 0` with `P(X ∈ A) ≥ Φ(a)`, the event `{X ∈ A + ε 𝔹₁}` contains a Borel set of
probability at least `Φ(a + ε)`: `P_*(X ∈ A + ε𝔹₁) ≥ Φ(Φ⁻¹(P(X ∈ A)) + ε)`. The hypotheses
hold with a nontrivial conclusion for `X = Z₀`
(`exists_measurableSet_subset_seriesPreimage_single`). -/
theorem exists_measurableSet_subset_seriesPreimage_add_smul (h : ℕ → B)
    (hconv : ∀ᵐ z ∂gaussianSeq, ∃ y,
      Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 y))
    {A : Set B} (hA : MeasurableSet A) {a ε : ℝ} (hε : 0 < ε)
    (ha : Φ a ≤ gaussianSeq.real (seriesPreimage h A)) :
    ∃ S, MeasurableSet S ∧ S ⊆ seriesPreimage h (A + ε • seriesUnitBall h) ∧
      Φ (a + ε) ≤ gaussianSeq.real S := by
  obtain ⟨S0, hS0m, hS0, hS0μ⟩ :=
    exists_measurableSet_subset_l2Thickening (measurableSet_seriesPreimage h hA) hε ha
  set L := {z : ℕ → ℝ | ∃ y, Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 y)}
  have hL : gaussianSeq Lᶜ = 0 := ae_iff.1 hconv
  refine ⟨S0 ∩ L, hS0m.inter (measurableSet_setOf_exists_tendsto_partialSum h), ?_, ?_⟩
  · rintro z ⟨hz0, yz, hyz⟩
    exact mem_seriesPreimage_add_smul hε (hS0 hz0) hyz
  · rwa [measureReal_def, measure_inter_conull hL]

/-- **Proposition A.2.13 (geometric Borell inequality)** (vdV&W (2023), p. 612), for a Gaussian
random element given by its series representation. Let `Z₀, Z₁, …` be i.i.d. `N(0, 1)` on a
probability space, `hⱼ` a sequence in a real Banach space `B`, and `X` a map with
`X = ∑ⱼ Zⱼ hⱼ` almost surely (limit of the partial sums), and let `𝔹₁` be the image of the open
unit ball of `ℓ²` under the series map (`seriesUnitBall`). For every Borel `A ⊆ B`, `a` and
`ε > 0` with `P(X ∈ A) ≥ Φ(a)`, the event `{X ∈ A + ε 𝔹₁}` contains a measurable set of
probability at least `Φ(a + ε)`.

Every zero-mean Gaussian random element of a separable Banach space has such a representation
(the book cites van der Vaart and van Zanten (2008), Section 4, for this; here the representation
is the hypothesis `hX`). That fact is proved in `GaussianSeries.ae_tendsto_seriesVec_of_iIndepFun`
and `GaussianSeries.map_seriesLimit_of_iIndepFun`, and
`GaussianBanach.exists_measurableSet_subset_preimage_add_smul_of_map_eq` is the resulting form
without the hypothesis. For every such representation, `𝔹₁` is the open unit ball of the
reproducing kernel Hilbert space of `X`. -/
theorem exists_measurableSet_subset_preimage_add_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z P) (h : ℕ → B)
    {X : Ω → B}
    (hX : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop (𝓝 (X ω)))
    {A : Set B} (hA : MeasurableSet A) {a ε : ℝ} (hε : 0 < ε) (ha : Φ a ≤ P.real (X ⁻¹' A)) :
    ∃ S, MeasurableSet S ∧ S ⊆ X ⁻¹' (A + ε • seriesUnitBall h) ∧ Φ (a + ε) ≤ P.real S := by
  set Ψ : Ω → ℕ → ℝ := fun ω j => Z j ω
  have hΨ : Measurable Ψ := measurable_pi_iff.2 hZm
  have hlaw : P.map Ψ = gaussianSeq := by
    rw [hind.map_fun_eq_infinitePi_map hZm]
    simp_rw [hZ]
  set L := {z : ℕ → ℝ | ∃ y, Tendsto (fun n => ∑ j ∈ Finset.range n, z j • h j) atTop (𝓝 y)}
  have hLm : MeasurableSet L := measurableSet_setOf_exists_tendsto_partialSum h
  have hconv : ∀ᵐ z ∂gaussianSeq, z ∈ L := by
    have : ∀ᵐ z ∂(P.map Ψ), z ∈ L :=
      (ae_map_iff hΨ.aemeasurable hLm).2 (hX.mono fun ω hω => ⟨X ω, hω⟩)
    rwa [hlaw] at this
  have hpre : (X ⁻¹' A : Set Ω) =ᵐ[P] (Ψ ⁻¹' seriesPreimage h A : Set Ω) := by
    refine hX.mono fun ω hω => ⟨fun hxA => ⟨X ω, hxA, hω⟩, ?_⟩
    rintro ⟨y, hy, hyt⟩
    change X ω ∈ A
    rwa [tendsto_nhds_unique hω hyt]
  have ha' : Φ a ≤ gaussianSeq.real (seriesPreimage h A) := by
    rw [← hlaw, map_measureReal_apply hΨ (measurableSet_seriesPreimage h hA), measureReal_def,
      ← measure_congr hpre]
    exact ha
  obtain ⟨S0, hS0m, hS0, hS0μ⟩ :=
    exists_measurableSet_subset_seriesPreimage_add_smul h hconv hA hε ha'
  set N := toMeasurable P {ω | ¬ Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop
    (𝓝 (X ω))}
  have hN : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hX
  refine ⟨Ψ ⁻¹' S0 ∩ Nᶜ, (hΨ hS0m).inter (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rintro ω ⟨hω0, hωN⟩
    have hgood : Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • h j) atTop (𝓝 (X ω)) := by
      by_contra hc
      exact hωN (subset_toMeasurable _ _ hc)
    obtain ⟨y, hy, hyt⟩ := hS0 hω0
    show X ω ∈ A + ε • seriesUnitBall h
    rwa [tendsto_nhds_unique hgood hyt]
  · rw [measureReal_def, measure_inter_conull (by rwa [compl_compl]), ← measureReal_def, ← hlaw,
      map_measureReal_apply hΨ hS0m] at *
    exact hS0μ

end Banach


/-! ### Non-vacuity -/

/-- The coefficient sequence `e₀ = (1, 0, 0, …)` in `ℝ`, for which `∑ⱼ zⱼ e₀ⱼ = z₀`. -/
def seriesSingle : ℕ → ℝ := fun j => if j = 0 then 1 else 0

/-- The partial sums of the series `∑ⱼ zⱼ e₀ⱼ` (in `B = ℝ`) converge to `z₀`. -/
lemma tendsto_partialSum_single (z : ℕ → ℝ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, z j • seriesSingle j) atTop (𝓝 (z 0)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [seriesSingle, hj]) (fun h0 => absurd
    (Finset.mem_range.2 (by omega)) h0)]
  simp [seriesSingle]

/-- For `X = Z₀` (coefficients `e₀`), `P(X ≤ c) = Φ(c)`. -/
lemma gaussianSeq_real_seriesPreimage_seriesSingle_Iic (c : ℝ) :
    gaussianSeq.real (seriesPreimage seriesSingle (Iic c)) = Φ c := by
  have hpre : seriesPreimage seriesSingle (Iic c) = (fun z : ℕ → ℝ => z 0) ⁻¹' Iic c := by
    ext z
    constructor
    · rintro ⟨y, hy, hyt⟩
      show z 0 ∈ Iic c
      rw [tendsto_nhds_unique (tendsto_partialSum_single z) hyt]
      exact hy
    · intro hz
      exact ⟨z 0, hz, tendsto_partialSum_single z⟩
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic,
    Measure.infinitePi_map_eval, GaussianIsoperimetry.cdf_stdGaussian_eq_real]

/-- **Non-vacuity of Proposition A.2.13.** For `X = Z₀` (coefficients `e₀ = (1, 0, 0, …)`, in
`B = ℝ`) and `A = (−∞, 0]`, the hypotheses hold with `a = 0` (`P(X ≤ 0) = 1/2 = Φ(0)`) and the
conclusion is the nontrivial bound `P_*(X ∈ (−∞, 0] + ε 𝔹₁) ≥ Φ(ε) > 1/2`. -/
theorem exists_measurableSet_subset_seriesPreimage_single {ε : ℝ} (hε : 0 < ε) :
    ∃ S, MeasurableSet S ∧
      S ⊆ seriesPreimage seriesSingle (Iic 0 + ε • seriesUnitBall seriesSingle) ∧
      Φ ε ≤ gaussianSeq.real S := by
  have := exists_measurableSet_subset_seriesPreimage_add_smul seriesSingle
    (ae_of_all _ fun z => ⟨z 0, tendsto_partialSum_single z⟩) measurableSet_Iic hε
    (gaussianSeq_real_seriesPreimage_seriesSingle_Iic 0).ge
  simpa only [zero_add] using this

end GeometricBorell
end EmpiricalProcess
