/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzEmpiricalNorm
import EmpiricalProcess.Donsker.GaussianDominatedCLT
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# Products of Donsker classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10,
**Problem 2.10.8** (p. 295): "If both `𝓕` and `𝓖` are Donsker, then the class `𝓕 · 𝓖` of
products `x ↦ f(x) g(x)` is Glivenko–Cantelli in probability."

As printed the statement is false: a Donsker class may have unbounded means. The constants
`𝓕 = {c : c ∈ ℝ}` form a Donsker class (`𝔾ₙ ≡ 0`), and for a single function `g` the products
`{c g}` have `‖ℙₙ − P‖_{𝓕·𝓖} = ∞` whenever `(ℙₙ − P) g ≠ 0`. Under the uniform law on `Bool`
and `g = 1_{true}` this happens for every sample of odd size, so `𝓕 · 𝓖` is not
Glivenko–Cantelli in probability (`not_isWeakGlivenkoCantelli_image2_mul_const`).

The statement holds under the bounded means `‖P‖_𝓕, ‖P‖_𝓖 < ∞` that the book assumes in
Lemma 2.10.16 (p. 286), which is the tool for it: by polarization,
`f g = ((f + g)² − f² − g²)/2`, so `‖ℙₙ − P‖_{𝓕·𝓖}` is bounded by the uniform deviations over
the squares of `𝓕`, `𝓖` and the Donsker class `𝓕 + 𝓖`, and these tend to zero in probability by
Lemma 2.10.16 (`IsDonsker.isWeakGlivenkoCantelli_image2_mul`).

## Main results

* `isDonsker_range_const`: the constants are `P`-Donsker for every `P`.
* `not_isWeakGlivenkoCantelli_image2_mul_const`: **Problem 2.10.8 as printed is false**.
* `IsDonsker.isWeakGlivenkoCantelli_image2_mul`: **Problem 2.10.8 with bounded means**, for
  countable Donsker classes of measurable functions.
* `IsDonsker.isGlivenkoCantelli_image2_mul`: the same in the almost sure sense when, in addition,
  the classes have envelopes in `L₂(P)`.

## Deviations from the book

* **Bounded means** `sup_{f ∈ 𝓕} |P f| < ∞`, `sup_{g ∈ 𝓖} |P g| < ∞` are added; without them the
  statement fails (above). They are the hypotheses of Lemma 2.10.16.
* **Countable classes of measurable functions**, as in the library's form of Lemma 2.10.16
  (`IsDonsker.tendsto_measure_exists_abs_mean_sq_sub`), so that all suprema are measurable; the
  book allows arbitrary classes. No envelope moment is assumed.
* "Glivenko–Cantelli in probability" is the library's `IsWeakGlivenkoCantelli` (convergence in
  outer probability on the canonical product space).

## Non-vacuity

`isWeakGlivenkoCantelli_image2_mul_example`: for the half-line indicators
`{1_{(−∞, q]} : q ∈ ℚ}` under any law on `ℝ` (a countable Donsker class with bounded means), the
products `1_{(−∞, q]} 1_{(−∞, q']} = 1_{(−∞, min(q, q')]}` are Glivenko–Cantelli in
probability.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The constants -/

/-- **The constants are a Donsker class** for every `P`: `𝔾ₙ c = 0` for every constant `c`, so
`𝔾ₙ ≡ 0 ⇝ δ₀` in `ℓ^∞(𝓕)`; pointwise finiteness holds since `c − P c = 0`. The class is not
totally bounded in `L₂(P)` and its means are unbounded. -/
theorem isDonsker_range_const (P : Measure 𝒳) [IsProbabilityMeasure P] :
    IsDonsker P (range fun c : ℝ => fun _ : 𝒳 => c) := by
  have hB : IsPointwiseCenteredBounded P (range fun c : ℝ => fun _ : 𝒳 => c) := by
    intro x
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨_, c, rfl⟩, rfl⟩
    simp
  refine ⟨hB, Measure.dirac 0, inferInstance, fun ε _ => ⟨{0}, isCompact_singleton, ?_⟩, ?_⟩
  · rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have h0 : (fun n (ω : ℕ → 𝒳) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
        fun _ _ => 0 := by
      funext n ω
      ext ⟨_, c, rfl⟩
      simp [empProc]
    rw [h0]
    exact weakConv_const_dirac 0

/-! ### The counterexample to the printed statement -/

/-- `(ℙₙ − P)(c g) = c (ℙₙ − P) g`. -/
theorem empDev_const_mul (P : Measure 𝒳) {Ω : Type*} (X : ℕ → Ω → 𝒳) (n : ℕ) (c : ℝ)
    (g : 𝒳 → ℝ) (ω : Ω) :
    empDev P X n (fun x => c * g x) ω = c * empDev P X n g ω := by
  simp only [empDev, integral_const_mul, ← Finset.mul_sum]
  ring

/-- The indicator `1_{true}` on `Bool`. -/
def boolTrueIndicator : Bool → ℝ := fun b => if b then 1 else 0

theorem integral_boolTrueIndicator : ∫ b, boolTrueIndicator b ∂boolLaw = 2⁻¹ := by
  have hi : ∀ b : Bool, Integrable boolTrueIndicator (Measure.dirac b) := fun b =>
    integrable_dirac (by simp)
  rw [boolLaw, integral_smul_measure, integral_add_measure (hi true) (hi false),
    integral_dirac, integral_dirac]
  simp [boolTrueIndicator]

/-- For a sample of odd size, `(ℙₙ − P) 1_{true} ≠ 0` under the uniform law on `Bool`. -/
theorem empDev_boolTrueIndicator_ne_zero (k : ℕ) (ω : ℕ → Bool) :
    empDev boolLaw canonSample (2 * k + 1) boolTrueIndicator ω ≠ 0 := by
  classical
  rw [empDev, integral_boolTrueIndicator]
  have hsum : ∑ i ∈ Finset.range (2 * k + 1), boolTrueIndicator (canonSample i ω) =
      (((Finset.range (2 * k + 1)).filter fun i => ω i = true).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => by
      unfold boolTrueIndicator canonSample; split_ifs <;> simp_all
  rw [hsum]
  set m := ((Finset.range (2 * k + 1)).filter fun i => ω i = true).card
  intro h
  have hn : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (2 * m : ℝ) = 2 * k + 1 := by
    field_simp at h
    push_cast at h
    linarith
  have h3 : 2 * m = 2 * k + 1 := by exact_mod_cast h2
  omega

/-- **Problem 2.10.8 (van der Vaart and Wellner (2023), p. 295) is false as printed.** The
constants `𝓕 = {c : c ∈ ℝ}` and the singleton `𝓖 = {1_{true}}` are Donsker under the uniform law
on `Bool` (`isDonsker_range_const`, `isDonsker_singleton`), but the products `{c 1_{true}}` are
not Glivenko–Cantelli in probability: for every sample of odd size `(ℙₙ − P) 1_{true} ≠ 0`, so
`‖ℙₙ − P‖_{𝓕·𝓖} = ∞`. The statement holds with bounded means
(`IsDonsker.isWeakGlivenkoCantelli_image2_mul`). -/
theorem not_isWeakGlivenkoCantelli_image2_mul_const :
    IsDonsker boolLaw (range fun c : ℝ => fun _ : Bool => c) ∧
      IsDonsker boolLaw {boolTrueIndicator} ∧
      ¬ IsWeakGlivenkoCantelli boolLaw
        (image2 (· * ·) (range fun c : ℝ => fun _ : Bool => c) {boolTrueIndicator}) := by
  refine ⟨isDonsker_range_const _, isDonsker_singleton (measurable_of_finite _)
    (MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun b => by cases b <;> simp [boolTrueIndicator])), ?_⟩
  rintro ⟨-, hW⟩
  have hT := hW 1 one_pos
  have hev := hT.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from one_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hlt := hN (2 * N + 1) (by omega)
  refine absurd hlt (not_lt.2 (le_of_eq ?_))
  rw [eq_comm, ← measure_univ (μ := canonLaw boolLaw)]
  congr 1
  refine (eq_univ_of_forall fun ω => ?_)
  set d := empDev boolLaw canonSample (2 * N + 1) boolTrueIndicator ω
  have hd : d ≠ 0 := empDev_boolTrueIndicator_ne_zero N ω
  refine ⟨fun x => (2 / d) * boolTrueIndicator x, ⟨fun _ => 2 / d, mem_range_self _,
    boolTrueIndicator, mem_singleton _, rfl⟩, ?_⟩
  rw [empDev_const_mul, div_mul_cancel₀ _ hd]
  norm_num

/-! ### Problem 2.10.8 with bounded means -/

section Product

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The uniform deviation event `{∃ f ∈ 𝓗, δ < |ℙₙ f² − P f²|}` on `𝒳ⁿ`. -/
def sqDevEvent (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) (n : ℕ) (δ : ℝ) : Set (Fin n → 𝒳) :=
  {y | ∃ f ∈ 𝓗, δ < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P|}

omit [IsProbabilityMeasure P] in
theorem measurableSet_sqDevEvent {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ f ∈ 𝓗, Measurable f) (n : ℕ) (δ : ℝ) : MeasurableSet (sqDevEvent P 𝓗 n δ) := by
  have : sqDevEvent P 𝓗 n δ = ⋃ f ∈ 𝓗,
      {y : Fin n → 𝒳 | δ < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P|} := by
    ext y; simp [sqDevEvent]
  rw [this]
  refine MeasurableSet.biUnion hc fun f hf => measurableSet_lt measurable_const ?_
  exact continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((hm f hf).comp (measurable_pi_apply i)).pow_const 2)).sub_const _)

omit [IsProbabilityMeasure P] in
/-- Polarization: `f g = ((f + g)² − f² − g²)/2`, for the empirical deviations. -/
theorem abs_mean_mul_sub_le {n : ℕ} (y : Fin n → 𝒳) {f g : 𝒳 → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    |(n : ℝ)⁻¹ * ∑ i, f (y i) * g (y i) - ∫ x, f x * g x ∂P| ≤
      (|(n : ℝ)⁻¹ * ∑ i, (f + g) (y i) ^ 2 - ∫ x, (f + g) x ^ 2 ∂P| +
        |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P| +
        |(n : ℝ)⁻¹ * ∑ i, g (y i) ^ 2 - ∫ x, g x ^ 2 ∂P|) / 2 := by
  have hfg : Integrable (fun x => f x * g x) P := by
    refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  have hpol : ∀ x, f x * g x = ((f + g) x ^ 2 - f x ^ 2 - g x ^ 2) / 2 := fun x => by
    simp only [Pi.add_apply]; ring
  have hint : ∫ x, f x * g x ∂P =
      ((∫ x, (f + g) x ^ 2 ∂P) - (∫ x, f x ^ 2 ∂P) - ∫ x, g x ^ 2 ∂P) / 2 := by
    simp_rw [hpol]
    rw [integral_div, integral_sub (f := fun a => (f + g) a ^ 2 - f a ^ 2)
      (g := fun a => g a ^ 2) ((hf.add hg).integrable_sq.sub hf.integrable_sq)
      hg.integrable_sq, integral_sub (hf.add hg).integrable_sq hf.integrable_sq]
  have hsum : (n : ℝ)⁻¹ * ∑ i, f (y i) * g (y i) =
      ((n : ℝ)⁻¹ * ∑ i, (f + g) (y i) ^ 2 - (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 -
        (n : ℝ)⁻¹ * ∑ i, g (y i) ^ 2) / 2 := by
    simp_rw [hpol, ← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  rw [hsum, hint]
  set a := (n : ℝ)⁻¹ * ∑ i, (f + g) (y i) ^ 2 - ∫ x, (f + g) x ^ 2 ∂P
  set b := (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P
  set c := (n : ℝ)⁻¹ * ∑ i, g (y i) ^ 2 - ∫ x, g x ^ 2 ∂P
  have : ((n : ℝ)⁻¹ * ∑ i, (f + g) (y i) ^ 2 - (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 -
      (n : ℝ)⁻¹ * ∑ i, g (y i) ^ 2) / 2 - ((∫ x, (f + g) x ^ 2 ∂P) - (∫ x, f x ^ 2 ∂P) -
      ∫ x, g x ^ 2 ∂P) / 2 = (a - b - c) / 2 := by
    simp only [a, b, c]; ring
  rw [this, abs_div, abs_two]
  gcongr
  calc |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
    _ ≤ |a| + |b| + |c| := by gcongr; exact abs_sub _ _

/-- **Problem 2.10.8 (van der Vaart and Wellner (2023), p. 295) with bounded means**: if `𝓕`
and `𝓖` are countable `P`-Donsker classes of measurable functions with
`sup_{f ∈ 𝓕} |P f| < ∞` and `sup_{g ∈ 𝓖} |P g| < ∞`, then the class of products
`{x ↦ f(x) g(x)}` is Glivenko–Cantelli in probability. Through the polarization
`f g = ((f + g)² − f² − g²)/2` and Lemma 2.10.16 for `𝓕`, `𝓖` and `𝓕 + 𝓖`. The bounded means
cannot be dropped (`not_isWeakGlivenkoCantelli_image2_mul_const`); countability and measurability
are those of the library's form of Lemma 2.10.16. No envelope moment is assumed. -/
theorem IsDonsker.isWeakGlivenkoCantelli_image2_mul {𝓕 𝓖 : Set (𝒳 → ℝ)} (hF : IsDonsker P 𝓕)
    (hG : IsDonsker P 𝓖) (hFc : 𝓕.Countable) (hGc : 𝓖.Countable)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g) {M : ℝ}
    (hFM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hGM : ∀ g ∈ 𝓖, |∫ x, g x ∂P| ≤ M) :
    IsWeakGlivenkoCantelli P (image2 (· * ·) 𝓕 𝓖) := by
  obtain ⟨hF2, Fe, hFei, hFe⟩ := hF.isDonskerL2_and_exists_integrable_envelope hFc hFm hFM
  obtain ⟨hG2, Ge, hGei, hGe⟩ := hG.isDonskerL2_and_exists_integrable_envelope hGc hGm hGM
  have hint : ∀ h ∈ image2 (· * ·) 𝓕 𝓖, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine Integrable.mono' ((hF2.1 f hf).integrable_sq.add (hG2.1 g hg).integrable_sq)
      ((hF2.1 f hf).aestronglyMeasurable.mul (hG2.1 g hg).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    show ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  refine ⟨hint, fun x hx => ?_⟩
  -- empty classes
  rcases 𝓕.eq_empty_or_nonempty with rfl | hFne
  · simp only [image2_empty_left, mem_empty_iff_false, false_and, exists_false, ofPred_false,
      measure_empty]
    exact tendsto_const_nhds
  rcases 𝓖.eq_empty_or_nonempty with rfl | hGne
  · simp only [image2_empty_right, mem_empty_iff_false, false_and, exists_false, ofPred_false,
      measure_empty]
    exact tendsto_const_nhds
  have : Nonempty ↥(𝓕 ∪ 𝓖) := ⟨⟨hFne.some, Or.inl hFne.some_mem⟩⟩
  set E : 𝒳 → ℝ := fun z => |Fe z| + |Ge z| with hEdef
  have hEi : Integrable E P := hFei.abs.add hGei.abs
  have hE : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ E z := by
    rintro f (hf | hf) z
    · exact (hFe f hf z).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · exact (hGe f hf z).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hUm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f := by
    rintro f (hf | hf)
    · exact hFm f hf
    · exact hGm f hf
  set 𝓗 := image2 (· + ·) 𝓕 𝓖 with h𝓗
  have hH2 : IsDonskerL2 P 𝓗 := hF2.add hG2 hUm hEi hE
  have hHc : 𝓗.Countable := hFc.image2 hGc _
  have hHm : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hFm f hf).add (hGm g hg)
  have hHe : ∀ h ∈ 𝓗, ∀ z, |h z| ≤ |Fe z| + |Ge z| := by
    rintro _ ⟨f, hf, g, hg, rfl⟩ z
    exact (abs_add_le _ _).trans (add_le_add ((hFe f hf z).trans (le_abs_self _))
      ((hGe g hg z).trans (le_abs_self _)))
  have hδ : 0 < x / 2 := by positivity
  have tF := hF2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable hFc hFm hFei hFe hδ
  have tG := hG2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable hGc hGm hGei hGe hδ
  have tH := hH2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable hHc hHm hEi hHe hδ
  have hsum := (tH.add tF).add tG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  -- transfer to the product space `𝒳ⁿ`
  have hmap : (canonLaw P).map (fun ω (i : Fin n) => canonSample i ω) =
      Measure.pi fun _ : Fin n => P :=
    map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n
  have hpm : Measurable fun ω : ℕ → 𝒳 => fun i : Fin n => canonSample i ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample i
  set S := sqDevEvent P 𝓗 n (x / 2) ∪ sqDevEvent P 𝓕 n (x / 2) ∪ sqDevEvent P 𝓖 n (x / 2)
  have hSm : MeasurableSet S :=
    ((measurableSet_sqDevEvent hHc hHm n _).union (measurableSet_sqDevEvent hFc hFm n _)).union
      (measurableSet_sqDevEvent hGc hGm n _)
  have hsub : {ω | ∃ h ∈ image2 (· * ·) 𝓕 𝓖, x < |empDev P canonSample n h ω|} ⊆
      (fun ω (i : Fin n) => canonSample i ω) ⁻¹' S := by
    rintro ω ⟨_, ⟨f, hf, g, hg, rfl⟩, hlt⟩
    by_contra hS
    simp only [S, sqDevEvent, mem_preimage, mem_union, mem_ofPred_eq, not_or, not_exists,
      not_and, not_lt] at hS
    obtain ⟨⟨hSH, hSF⟩, hSG⟩ := hS
    have hle := abs_mean_mul_sub_le (P := P) (fun i : Fin n => canonSample i ω) (hF2.1 f hf)
      (hG2.1 g hg)
    have h1 := hSH (f + g) ⟨f, hf, g, hg, rfl⟩
    have h2 := hSF f hf
    have h3 := hSG g hg
    have heq : empDev P canonSample n (f * g) ω =
        (n : ℝ)⁻¹ * ∑ i : Fin n, f (canonSample i ω) * g (canonSample i ω) -
          ∫ x, f x * g x ∂P := by
      rw [empDev, Finset.sum_range (fun i => (f * g) (canonSample i ω))]
      rfl
    rw [heq] at hlt
    linarith
  calc canonLaw P {ω | ∃ h ∈ image2 (· * ·) 𝓕 𝓖, x < |empDev P canonSample n h ω|}
      ≤ canonLaw P ((fun ω (i : Fin n) => canonSample i ω) ⁻¹' S) := measure_mono hsub
    _ = (Measure.pi fun _ : Fin n => P) S := by rw [← hmap, Measure.map_apply hpm hSm]
    _ ≤ _ := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

/-- **Problem 2.10.8 almost surely**: under the hypotheses of
`IsDonsker.isWeakGlivenkoCantelli_image2_mul` and envelopes of `𝓕` and `𝓖` in `L₂(P)`, the
products are Glivenko–Cantelli in the almost sure sense (`IsGlivenkoCantelli`): the weak
property upgrades to the almost sure one for countable classes with an integrable envelope
(Lemma 2.4.6, `IsWeakGlivenkoCantelli.isGlivenkoCantelli`). -/
theorem IsDonsker.isGlivenkoCantelli_image2_mul {𝓕 𝓖 : Set (𝒳 → ℝ)} (hF : IsDonsker P 𝓕)
    (hG : IsDonsker P 𝓖) (hFc : 𝓕.Countable) (hGc : 𝓖.Countable)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g) {Fe Ge : 𝒳 → ℝ}
    (hFe2 : MemLp Fe 2 P) (hGe2 : MemLp Ge 2 P) (hFe : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ Fe z)
    (hGe : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ Ge z) :
    IsGlivenkoCantelli P (image2 (· * ·) 𝓕 𝓖) := by
  set M := max (∫ x, Fe x ∂P) (∫ x, Ge x ∂P)
  have hW := hF.isWeakGlivenkoCantelli_image2_mul hG hFc hGc hFm hGm (M := M)
    (fun f hf => (abs_integral_le_integral_of_envelope (hFe2.integrable one_le_two) hFe hf).trans
      (le_max_left _ _))
    (fun g hg => (abs_integral_le_integral_of_envelope (hGe2.integrable one_le_two) hGe hg).trans
      (le_max_right _ _))
  refine hW.isGlivenkoCantelli subset_rfl (hFc.image2 hGc _) ?_
    (fun h hh => ⟨fun _ => h, fun _ => hh, fun _ => tendsto_const_nhds⟩)
    ((hFe2.integrable_sq.add hGe2.integrable_sq).div_const 2) ?_
  · rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hFm f hf).mul (hGm g hg)
  · rintro _ ⟨f, hf, g, hg, rfl⟩ z
    have h1 := hFe f hf z
    have h2 := hGe g hg z
    show |f z * g z| ≤ (Fe z ^ 2 + Ge z ^ 2) / 2
    rw [abs_mul]
    nlinarith [abs_nonneg (f z), abs_nonneg (g z), sq_nonneg (Fe z - Ge z)]

end Product

/-! ### Non-vacuity -/

/-- **Non-vacuity of Problem 2.10.8 with bounded means**: the half-line indicators
`{1_{(−∞, q]} : q ∈ ℚ}` form a countable `P`-Donsker class of measurable functions with means in
`[0, 1]` under every law on `ℝ`, so their pairwise products are Glivenko–Cantelli in
probability. -/
theorem isWeakGlivenkoCantelli_image2_mul_example (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsWeakGlivenkoCantelli P (image2 (· * ·)
      (range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))
      (range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  have hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
    rintro _ ⟨q, rfl⟩ z
    by_cases hz : z ∈ Iic (q : ℝ) <;> simp [hz]
  have hchain : IsChain (· ⊆ ·) (subgraph '' 𝓕) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ _ ⟨_, ⟨q', rfl⟩, rfl⟩ -
    rcases le_total q q' with h | h
    · exact Or.inl fun p hp => lt_of_lt_of_le hp (monotone_ratIndicatorIic h p.1)
    · exact Or.inr fun p hp => lt_of_lt_of_le hp (monotone_ratIndicatorIic h p.1)
  have : Nonempty 𝓕 := ⟨⟨_, mem_range_self 0⟩⟩
  have hsep : IsPointwiseSeparable P 𝓕 𝓕 :=
    isPointwiseSeparable_of_forall subset_rfl (countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  have hD : IsDonsker P 𝓕 :=
    isDonsker_of_vc (isVCClass_of_isChain hchain) hm measurable_const hb (memLp_const 1) hsep
  have hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ 1 := fun f hf =>
    (abs_integral_le_integral_of_envelope (integrable_const (1 : ℝ)) hb hf).trans (by simp)
  exact hD.isWeakGlivenkoCantelli_image2_mul hD (countable_range _) (countable_range _) hm hm hM hM

end EmpiricalProcess
