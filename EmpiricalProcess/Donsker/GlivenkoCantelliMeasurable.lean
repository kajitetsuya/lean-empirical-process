/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse
import EmpiricalProcess.Symmetrization.PMeasurable

/-!
# Glivenko–Cantelli classes without countability (Lemma 2.4.6, Theorem 2.4.3)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4:
Lemma 2.4.6 (p. 188) for arbitrary classes, through permutation-symmetric measurable covers
(Problem 2.4.4, p. 189), and Theorem 2.4.3 (p. 186) for `P`-measurable classes
(Definition 2.3.3, p. 173).

## Main results

* `permsFixingFrom n`: the permutations of `ℕ` fixing every `i ≥ n`, a finite group
  (`finite_permsFixingFrom`).
* `symmCover μ n T`: the permutation-symmetric measurable cover `min_σ T* ∘ σ` of a map `T` that
  is invariant under the permutations of the first `n` coordinates (**Problem 2.4.4**, p. 189,
  on the sequence space): it is measurable for the symmetric σ-field `Σₙ`, dominates `T`
  everywhere and equals `T*` almost everywhere.
* `canonEmpiricalSupCover P 𝓕 n`: the symmetric cover of `‖ℙₙ − P‖_𝓕` on `(𝒳^∞, P^∞)`;
  `ae_le_condExp_canonEmpiricalSupCover`: **Lemma 2.4.6** for every class with an integrable
  envelope, `E[‖ℙₙ − P‖*_𝓕 | Σₙ₊₁] ≥ ‖ℙₙ₊₁ − P‖*_𝓕` almost surely for `n ≥ 1`, with the
  adapted versions of the covers the lemma asserts to exist.
* `isGlivenkoCantelli_iff_tendsto_outerLIntegral`: for any class with integrable members and an
  integrable envelope, `‖ℙₙ − P‖*_𝓕 → 0` almost surely if and only if `E*‖ℙₙ − P‖_𝓕 → 0`
  ("in that case both convergences are also in outer mean", p. 186, and the reverse
  submartingale argument of p. 187).
* `IsWeakGlivenkoCantelli.tendsto_outerLIntegral_canonEmpiricalSup`,
  `IsWeakGlivenkoCantelli.isGlivenkoCantelli_of_integrable`,
  `isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_integrable`: for any class with an
  integrable envelope, convergence in outer probability gives convergence in outer mean, and
  weak and almost sure Glivenko–Cantelli coincide (p. 187).
* `IsPMeasurableClass.tendsto_outerLIntegral_empiricalSup_of_hasRandomL1Entropy`,
  `IsPMeasurableClass.isGlivenkoCantelli_of_hasRandomL1Entropy`: **Theorem 2.4.3,
  sufficiency**, in outer mean and outer almost surely, for `P`-measurable classes.
* `IsPMeasurableClass.lintegral_symmetrizedSup_le_two_mul_add`: desymmetrization in mean
  (Lemma 2.3.6) for `P`-measurable classes.
* `IsPMeasurableClass.hasRandomL1Entropy_truncClass`: **Theorem 2.4.3, necessity**, for
  `P`-measurable classes; `IsPMeasurableClass.isGlivenkoCantelli_iff_hasRandomL1Entropy`: the
  equivalence; `IsPMeasurableClass.isWeakGlivenkoCantelli_iff_hasRandomL1Entropy`: the
  equivalence with the weak Glivenko–Cantelli property, as in the book's converse.

## Deviations from the book

* **Lemma 2.4.6.** The book assumes that the members of `𝓕` are measurable; no measurability
  of the members is used here. The envelope `F` is `P`-integrable and bounds the members
  everywhere (the book: `P* F < ∞`). The symmetric σ-field is `permInvariantSigma 𝒳 n`, as in
  `ae_le_condExp_canonEmpiricalSup`. The book's last assertion (almost sure convergence of the
  reverse submartingale to a constant in general) is in
  `EmpiricalProcess.Donsker.GlivenkoCantelliReverseLimit`; here the convergence to zero when
  the means tend to zero (`ae_tendsto_zero_of_reverse_submartingale`) is what is used.
* **Theorem 2.4.3.** The envelope `F` is measurable with `P F < ∞` (the book: `P* F < ∞`), so
  that `{F ≤ M}` is measurable. Packing numbers replace covering numbers. In the necessity part
  the book proves the stronger display (2.4.5), `E* log N(ε, 𝓕_M, L₂(ℙₙ)) = o(n)`; here only the
  convergence in outer probability of `n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ))` is derived, as in
  `IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`; (2.4.5) and the convergence in outer mean
  of the entropy are in `EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity`. The
  book's "both convergences are also in outer mean" is shown here for `‖ℙₙ − P‖_𝓕`
  (`isGlivenkoCantelli_iff_tendsto_outerLIntegral`). Necessity holds for
  every `M ∈ ℝ`. The weak Glivenko–Cantelli property suffices for necessity, as in the book,
  through `isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_integrable`.
* **Proofs.** Sufficiency: Lemma 2.3.1 with Fubini's theorem for `P`-measurable classes
  (`IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq_lintegral_prod`), the truncation at
  `F ≤ M` inside the symmetrized supremum, the finite-net bound at a fixed sample, and then the
  reverse submartingale of the symmetric covers for the almost sure convergence, as in the book.
  Necessity: the convergence in outer mean follows from the almost sure convergence by
  dominated convergence with the strong law of large numbers for `ℙₙ|F|` (instead of the
  Hoffmann-Jørgensen inequality), and the transfer from `(𝒳^∞, P^∞)` to `(𝒳ⁿ, Pⁿ)` uses the
  perfectness of the projection onto the first `n` coordinates
  (`measurableCover_canonLaw_comp_init_ae_eq`); desymmetrization, Gaussian multipliers and
  Sudakov's inequality then apply as in the pointwise measurable case.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Permutations of the first `n` coordinates -/

/-- The permutations of `ℕ` that fix every `i ≥ n`, i.e. the permutations of `{0, …, n − 1}`. -/
def permsFixingFrom (n : ℕ) : Set (Equiv.Perm ℕ) := {σ | ∀ i, n ≤ i → σ i = i}

theorem lt_of_mem_permsFixingFrom {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ permsFixingFrom n)
    {i : ℕ} (hi : i < n) : σ i < n := by
  by_contra h
  push Not at h
  have h1 : σ (σ i) = σ i := hσ (σ i) h
  have h2 : σ i = i := σ.injective h1
  omega

theorem finite_permsFixingFrom (n : ℕ) : (permsFixingFrom n).Finite := by
  refine Set.Finite.of_finite_image (f := fun (σ : Equiv.Perm ℕ) (i : Fin n) => σ i) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : Fin n => Set.Iio n) fun _ => Set.finite_Iio n).subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact fun i _ => lt_of_mem_permsFixingFrom hσ i.2
  · intro σ hσ τ hτ h
    ext i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · rw [hσ i (not_lt.1 hi), hτ i (not_lt.1 hi)]

theorem one_mem_permsFixingFrom (n : ℕ) : (1 : Equiv.Perm ℕ) ∈ permsFixingFrom n :=
  fun _ _ => rfl

theorem mul_mem_permsFixingFrom {n : ℕ} {σ τ : Equiv.Perm ℕ} (hσ : σ ∈ permsFixingFrom n)
    (hτ : τ ∈ permsFixingFrom n) : σ * τ ∈ permsFixingFrom n := fun i hi => by
  rw [Equiv.Perm.mul_apply, hτ i hi, hσ i hi]

theorem inv_mem_permsFixingFrom {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ permsFixingFrom n) :
    σ⁻¹ ∈ permsFixingFrom n := fun i hi => by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (hσ i hi).symm

theorem measurable_comp_perm (σ : Equiv.Perm ℕ) :
    Measurable fun ω : ℕ → 𝒳 => ω ∘ σ :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)

/-! ### Symmetric measurable covers (Problem 2.4.4) -/

section SymmCover

variable {μ : Measure (ℕ → 𝒳)} {n : ℕ} {T : (ℕ → 𝒳) → ℝ≥0∞}

/-- **The permutation-symmetric measurable cover** (Problem 2.4.4, p. 189, on the sequence
space): `ω ↦ min_σ T*(ω ∘ σ)` over the permutations `σ` of the first `n` coordinates. -/
noncomputable def symmCover (μ : Measure (ℕ → 𝒳)) (n : ℕ) (T : (ℕ → 𝒳) → ℝ≥0∞) :
    (ℕ → 𝒳) → ℝ≥0∞ :=
  fun ω => ⨅ σ ∈ permsFixingFrom n, measurableCover μ T (ω ∘ σ)

theorem measurable_symmCover : Measurable (symmCover μ n T) :=
  Measurable.biInf _ (finite_permsFixingFrom n).countable fun σ _ =>
    (measurable_measurableCover μ T).comp (measurable_comp_perm σ)

theorem le_symmCover (hT : ∀ σ ∈ permsFixingFrom n, ∀ ω, T (ω ∘ σ) = T ω) (ω : ℕ → 𝒳) :
    T ω ≤ symmCover μ n T ω :=
  le_iInf₂ fun σ hσ => (hT σ hσ ω).symm.le.trans (le_measurableCover μ T _)

theorem symmCover_ae_eq [IsFiniteMeasure μ] (hT : ∀ σ ∈ permsFixingFrom n, ∀ ω, T (ω ∘ σ) = T ω) :
    symmCover μ n T =ᵐ[μ] measurableCover μ T := by
  refine EventuallyLE.antisymm (Eventually.of_forall fun ω => ?_) ?_
  · exact iInf₂_le_of_le 1 (one_mem_permsFixingFrom n) le_rfl
  · have : Countable (permsFixingFrom n) := (finite_permsFixingFrom n).countable.to_subtype
    have h : ∀ σ : permsFixingFrom n,
        measurableCover μ T ≤ᵐ[μ] fun ω => measurableCover μ T (ω ∘ (σ : Equiv.Perm ℕ)) :=
      fun σ => measurableCover_ae_le
        ((measurable_measurableCover μ T).comp (measurable_comp_perm σ))
        (Eventually.of_forall fun ω => (hT σ σ.2 ω).symm.le.trans (le_measurableCover μ T _))
    filter_upwards [ae_all_iff.2 h] with ω hω
    exact le_iInf₂ fun σ hσ => hω ⟨σ, hσ⟩

theorem symmCover_comp_perm {σ : Equiv.Perm ℕ} (hσ : σ ∈ permsFixingFrom n) (ω : ℕ → 𝒳) :
    symmCover μ n T (ω ∘ σ) = symmCover μ n T ω := by
  unfold symmCover
  refine le_antisymm (le_iInf₂ fun τ hτ => ?_) (le_iInf₂ fun τ hτ => ?_)
  · refine iInf₂_le_of_le (σ⁻¹ * τ) (mul_mem_permsFixingFrom (inv_mem_permsFixingFrom hσ) hτ)
      (le_of_eq ?_)
    congr 1
    funext i
    simp
  · refine iInf₂_le_of_le (σ * τ) (mul_mem_permsFixingFrom hσ hτ) (le_of_eq ?_)
    congr 1

theorem measurable_symmCover_permInvariantSigma :
    Measurable[permInvariantSigma 𝒳 n] (symmCover μ n T) :=
  measurable_permInvariantSigma_of_comp_perm measurable_symmCover fun _ hσ ω =>
    symmCover_comp_perm hσ ω

end SymmCover

/-! ### Lemma 2.4.6 for arbitrary classes -/

section Reverse

variable (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ))

/-- The permutation-symmetric measurable cover of `‖ℙₙ − P‖_𝓕` on `(𝒳^∞, P^∞)`. -/
noncomputable def canonEmpiricalSupCover (n : ℕ) : (ℕ → 𝒳) → ℝ≥0∞ :=
  symmCover (canonLaw P) n (canonEmpiricalSup P 𝓕 n)

omit [IsProbabilityMeasure P] in
theorem canonEmpiricalSup_comp_perm_of_mem {n : ℕ} :
    ∀ σ ∈ permsFixingFrom n, ∀ ω : ℕ → 𝒳,
      canonEmpiricalSup P 𝓕 n (ω ∘ σ) = canonEmpiricalSup P 𝓕 n ω :=
  fun _ hσ ω => canonEmpiricalSup_comp_perm P 𝓕 hσ ω

theorem measurable_canonEmpiricalSupCover (n : ℕ) :
    Measurable (canonEmpiricalSupCover P 𝓕 n) := measurable_symmCover

theorem le_canonEmpiricalSupCover (n : ℕ) (ω : ℕ → 𝒳) :
    canonEmpiricalSup P 𝓕 n ω ≤ canonEmpiricalSupCover P 𝓕 n ω :=
  le_symmCover (canonEmpiricalSup_comp_perm_of_mem P 𝓕) ω

theorem canonEmpiricalSupCover_ae_eq (n : ℕ) :
    canonEmpiricalSupCover P 𝓕 n =ᵐ[canonLaw P]
      measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 n) :=
  symmCover_ae_eq (canonEmpiricalSup_comp_perm_of_mem P 𝓕)

theorem lintegral_canonEmpiricalSupCover (n : ℕ) :
    ∫⁻ ω, canonEmpiricalSupCover P 𝓕 n ω ∂canonLaw P =
      outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n) := by
  rw [outerLIntegral_eq_lintegral_measurableCover]
  exact lintegral_congr_ae (canonEmpiricalSupCover_ae_eq P 𝓕 n)

/-- **Lemma 2.4.6, integrated form, for arbitrary classes** (p. 188): for `n ≥ 1` and
`A ∈ Σₙ₊₁`, `∫_A ‖ℙₙ₊₁ − P‖*_𝓕 ≤ ∫_A ‖ℙₙ − P‖*_𝓕`, with the symmetric covers. -/
theorem setLIntegral_canonEmpiricalSupCover_succ_le {n : ℕ} (hn : 0 < n) {A : Set (ℕ → 𝒳)}
    (hA : MeasurableSet[permInvariantSigma 𝒳 (n + 1)] A) :
    ∫⁻ ω in A, canonEmpiricalSupCover P 𝓕 (n + 1) ω ∂canonLaw P ≤
      ∫⁻ ω in A, canonEmpiricalSupCover P 𝓕 n ω ∂canonLaw P := by
  set Z := canonEmpiricalSupCover P 𝓕 n with hZdef
  have hZm : Measurable Z := measurable_canonEmpiricalSupCover P 𝓕 n
  set U : (ℕ → 𝒳) → ℝ≥0∞ := fun ω =>
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (n + 1), Z (ω ∘ Equiv.swap j n) with hUdef
  have hUm : Measurable U := measurable_const.mul
    (Finset.measurable_sum _ fun j _ => hZm.comp (measurable_comp_perm _))
  have hTU : ∀ ω, canonEmpiricalSup P 𝓕 (n + 1) ω ≤ U ω := fun ω =>
    (canonEmpiricalSup_succ_le P 𝓕 hn ω).trans (by
      show _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (n + 1), Z (ω ∘ Equiv.swap j n)
      gcongr with j hj
      exact le_canonEmpiricalSupCover P 𝓕 n _)
  have hZU : canonEmpiricalSupCover P 𝓕 (n + 1) ≤ᵐ[canonLaw P] U :=
    (canonEmpiricalSupCover_ae_eq P 𝓕 (n + 1)).le.trans
      (measurableCover_ae_le hUm (Eventually.of_forall hTU))
  have hτ : ∀ j ∈ range (n + 1), MeasurePreserving (fun y : ℕ → 𝒳 => y ∘ Equiv.swap j n)
      (canonLaw P) (canonLaw P) := fun j _ => measurePreserving_comp_perm P _
  have hfix : ∀ j ∈ range (n + 1), ∀ i, n + 1 ≤ i → Equiv.swap j n i = i := fun j hj i hi =>
    Equiv.swap_apply_of_ne_of_ne (by have := mem_range.1 hj; omega) (by omega)
  have hcomp : ∀ j ∈ range (n + 1), ∫⁻ ω in A, Z (ω ∘ Equiv.swap j n) ∂canonLaw P =
      ∫⁻ ω in A, Z ω ∂canonLaw P := by
    intro j hj
    have hinv : (fun y : ℕ → 𝒳 => y ∘ Equiv.swap j n) ⁻¹' A = A := hA.2 _ (hfix j hj)
    calc ∫⁻ ω in A, Z (ω ∘ Equiv.swap j n) ∂canonLaw P
        = ∫⁻ ω in (fun y : ℕ → 𝒳 => y ∘ Equiv.swap j n) ⁻¹' A,
            Z (ω ∘ Equiv.swap j n) ∂canonLaw P := by rw [hinv]
      _ = _ := (hτ j hj).setLIntegral_comp_preimage hA.1 hZm
  calc ∫⁻ ω in A, canonEmpiricalSupCover P 𝓕 (n + 1) ω ∂canonLaw P
      ≤ ∫⁻ ω in A, U ω ∂canonLaw P := lintegral_mono_ae (ae_restrict_of_ae hZU)
    _ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (n + 1),
          ∫⁻ ω in A, Z (ω ∘ Equiv.swap j n) ∂canonLaw P := by
        rw [hUdef, lintegral_const_mul' _ _ (by simp), lintegral_finsetSum (range (n + 1))
          (f := fun j ω => Z (ω ∘ Equiv.swap j n))
          fun j hj => hZm.comp (hτ j hj).measurable]
    _ = ∫⁻ ω in A, Z ω ∂canonLaw P := by
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, card_range, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
          one_mul]

variable {P 𝓕}

/-- The symmetric covers are integrable under an integrable envelope. -/
theorem lintegral_canonEmpiricalSupCover_lt_top {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (n : ℕ) :
    ∫⁻ ω, canonEmpiricalSupCover P 𝓕 n ω ∂canonLaw P < ∞ := by
  have hg := integrable_envelopeMean P hFi n
  set g' := hg.1.aemeasurable.mk _ with hg'def
  have hg'm : Measurable g' := hg.1.aemeasurable.measurable_mk
  have hgg' := hg.1.aemeasurable.ae_eq_mk
  have hle : canonEmpiricalSup P 𝓕 n ≤ᵐ[canonLaw P] fun ω => ENNReal.ofReal (g' ω) := by
    filter_upwards [hgg'] with ω hω
    exact (canonEmpiricalSup_le_ofReal P hFi hF n ω).trans_eq (congrArg ENNReal.ofReal hω)
  calc ∫⁻ ω, canonEmpiricalSupCover P 𝓕 n ω ∂canonLaw P
      ≤ ∫⁻ ω, ENNReal.ofReal (g' ω) ∂canonLaw P :=
        lintegral_mono_ae ((canonEmpiricalSupCover_ae_eq P 𝓕 n).le.trans
          (measurableCover_ae_le (ENNReal.measurable_ofReal.comp hg'm) hle))
    _ < ∞ := ((integrable_congr hgg').1 hg).lintegral_lt_top

theorem integrable_toReal_canonEmpiricalSupCover {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (n : ℕ) :
    Integrable (fun ω => (canonEmpiricalSupCover P 𝓕 n ω).toReal) (canonLaw P) :=
  integrable_toReal_of_lintegral_ne_top (measurable_canonEmpiricalSupCover P 𝓕 n).aemeasurable
    (lintegral_canonEmpiricalSupCover_lt_top hFi hF n).ne

theorem ae_canonEmpiricalSupCover_lt_top {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (n : ℕ) :
    ∀ᵐ ω ∂canonLaw P, canonEmpiricalSupCover P 𝓕 n ω < ∞ :=
  ae_lt_top (measurable_canonEmpiricalSupCover P 𝓕 n)
    (lintegral_canonEmpiricalSupCover_lt_top hFi hF n).ne

theorem integral_toReal_canonEmpiricalSupCover {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (n : ℕ) :
    ∫ ω, (canonEmpiricalSupCover P 𝓕 n ω).toReal ∂canonLaw P =
      (outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)).toReal := by
  rw [integral_toReal (measurable_canonEmpiricalSupCover P 𝓕 n).aemeasurable
    (ae_canonEmpiricalSupCover_lt_top hFi hF n), lintegral_canonEmpiricalSupCover]

theorem setIntegral_toReal_canonEmpiricalSupCover_succ_le {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) {A : Set (ℕ → 𝒳)}
    (hA : MeasurableSet[permInvariantSigma 𝒳 (n + 1)] A) :
    ∫ ω in A, (canonEmpiricalSupCover P 𝓕 (n + 1) ω).toReal ∂canonLaw P ≤
      ∫ ω in A, (canonEmpiricalSupCover P 𝓕 n ω).toReal ∂canonLaw P := by
  rw [integral_toReal (measurable_canonEmpiricalSupCover P 𝓕 _).aemeasurable
      (ae_restrict_of_ae (ae_canonEmpiricalSupCover_lt_top hFi hF _)),
    integral_toReal (measurable_canonEmpiricalSupCover P 𝓕 _).aemeasurable
      (ae_restrict_of_ae (ae_canonEmpiricalSupCover_lt_top hFi hF _))]
  refine ENNReal.toReal_mono ?_ (setLIntegral_canonEmpiricalSupCover_succ_le P 𝓕 hn hA)
  exact ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
    (lintegral_canonEmpiricalSupCover_lt_top hFi hF n))

/-- **Lemma 2.4.6** (van der Vaart and Wellner 2023, p. 188) for an arbitrary class `𝓕` with an
integrable envelope `F`: the symmetric measurable covers `‖ℙₙ − P‖*_𝓕`
(`canonEmpiricalSupCover`, versions of the measurable covers of `‖ℙₙ − P‖_𝓕` that are adapted
to the symmetric σ-fields `Σₙ`, as the lemma asserts to exist) satisfy
`E[‖ℙₙ − P‖*_𝓕 | Σₙ₊₁] ≥ ‖ℙₙ₊₁ − P‖*_𝓕` almost surely for every `n ≥ 1`. The members of `𝓕`
need not be measurable (the book assumes they are); the envelope is `P`-integrable and bounds
the members everywhere. -/
theorem ae_le_condExp_canonEmpiricalSupCover {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    (fun ω => (canonEmpiricalSupCover P 𝓕 (n + 1) ω).toReal) ≤ᵐ[canonLaw P]
      (canonLaw P)[fun ω => (canonEmpiricalSupCover P 𝓕 n ω).toReal |
        permInvariantSigma 𝒳 (n + 1)] :=
  ae_le_condExp_of_setIntegral_le (Y := fun k ω => (canonEmpiricalSupCover P 𝓕 k ω).toReal)
    antitone_permInvariantSigma permInvariantSigma_le
    (fun _ => measurable_symmCover_permInvariantSigma.ennreal_toReal.stronglyMeasurable)
    (integrable_toReal_canonEmpiricalSupCover hFi hF)
    (fun _ hk _ hs => setIntegral_toReal_canonEmpiricalSupCover_succ_le hFi hF hk hs) hn

/-- **Outer almost sure convergence from convergence in outer mean** (p. 187, through
Lemma 2.4.6): for an arbitrary class with integrable members and an integrable envelope, if
`E*‖ℙₙ − P‖_𝓕 → 0` on `(𝒳^∞, P^∞)`, then `𝓕` is `P`-Glivenko–Cantelli. The symmetric covers
form a nonnegative reverse submartingale with means tending to zero
(`ae_tendsto_zero_of_reverse_submartingale`), and they are measurable majorants. -/
theorem isGlivenkoCantelli_of_tendsto_outerLIntegral (hint : ∀ f ∈ 𝓕, Integrable f P)
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hmean : Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop
      (𝓝 0)) : IsGlivenkoCantelli P 𝓕 := by
  have hYmean : Tendsto (fun k => ∫ ω, (canonEmpiricalSupCover P 𝓕 k ω).toReal ∂canonLaw P)
      atTop (𝓝 0) := by
    simp only [integral_toReal_canonEmpiricalSupCover hFi hF]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmean
    rw [ENNReal.toReal_zero] at this
    exact this
  have hY0 := ae_tendsto_zero_of_reverse_submartingale
    (Y := fun k ω => (canonEmpiricalSupCover P 𝓕 k ω).toReal)
    antitone_permInvariantSigma permInvariantSigma_le
    (fun _ => measurable_symmCover_permInvariantSigma.ennreal_toReal.stronglyMeasurable)
    (integrable_toReal_canonEmpiricalSupCover hFi hF) (fun _ _ => ENNReal.toReal_nonneg)
    (n₀ := 1) (fun _ hk _ hs => setIntegral_toReal_canonEmpiricalSupCover_succ_le hFi hF hk hs)
    hYmean
  refine ⟨hint, canonEmpiricalSupCover P 𝓕, measurable_canonEmpiricalSupCover P 𝓕,
    le_canonEmpiricalSupCover P 𝓕, ?_⟩
  filter_upwards [hY0, ae_all_iff.2 (ae_canonEmpiricalSupCover_lt_top hFi hF)] with ω h1 h2
  exact (ENNReal.tendsto_toReal_iff (fun k => (h2 k).ne) ENNReal.zero_ne_top).1
    (by simpa using h1)

/-- `E*‖ℙₙ − P‖_𝓕` is the same on `(𝒳^∞, P^∞)` and on `(𝒳ⁿ, Pⁿ)` for `n ≥ 1` (perfectness of
the projection onto the first `n` coordinates, Lemma 1.2.5, p. 10). -/
theorem outerLIntegral_canonEmpiricalSup_eq {n : ℕ} (hn : 0 < n) :
    outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n) =
      outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) := by
  have heq : canonEmpiricalSup P 𝓕 n = fun ω => empiricalSup P 𝓕 n (fun i => ω i) :=
    funext fun ω => iSup_congr fun f => iSup_congr fun _ => ofReal_abs_empDev_eq P hn f ω
  rw [heq, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae (measurableCover_canonLaw_comp_init_ae_eq P n _),
    (measurePreserving_canonLaw_init P n).lintegral_comp (measurable_measurableCover _ _),
    ← outerLIntegral_eq_lintegral_measurableCover]

/-- **Convergence in outer mean of a Glivenko–Cantelli class** (Theorem 2.4.3, p. 186: "in
that case both convergences are also in outer mean"), for an arbitrary class with an integrable
envelope: `E*‖ℙₙ − P‖_𝓕 → 0` on `(𝒳^∞, P^∞)`. The measurable majorants of the
Glivenko–Cantelli property are cut down by the envelope bound `ℙₙ|F| + P|F|`, and dominated
convergence with the strong law of large numbers for `ℙₙ|F|` applies
(`tendsto_lintegral_zero_of_le_of_tendsto`); the book uses the Hoffmann-Jørgensen inequality. -/
theorem IsGlivenkoCantelli.tendsto_outerLIntegral_canonEmpiricalSup
    (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 0) := by
  obtain ⟨-, Δ, hΔm, hΔ, hae⟩ := hGC
  set F' : 𝒳 → ℝ := hFi.1.aemeasurable.mk F with hF'def
  have hF'm : Measurable F' := hFi.1.aemeasurable.measurable_mk
  have hFF' : F =ᵐ[P] F' := hFi.1.aemeasurable.ae_eq_mk
  set H : 𝒳 → ℝ := fun z => |F' z| with hHdef
  have hHm : Measurable H := continuous_abs.measurable.comp hF'm
  have hHi : Integrable H P := ((integrable_congr hFF').1 hFi).abs
  set c : ℝ := ∫ z, H z ∂P with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun z => abs_nonneg _
  have hcF : ∫ z, |F z| ∂P = c := integral_congr_ae (hFF'.fun_comp abs)
  set G : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun n ω => ENNReal.ofReal (empDev P canonSample n H ω + 2 * c)
    with hGdef
  have hGm : ∀ n, Measurable (G n) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_empDev P measurable_canonSample n hHm).add_const _)
  set Y : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun n ω => min (Δ n ω) (G n ω) with hYdef
  have hYm : ∀ n, Measurable (Y n) := fun n => (hΔm n).min (hGm n)
  have hTY : ∀ n, canonEmpiricalSup P 𝓕 n ≤ᵐ[canonLaw P] Y n := fun n => by
    filter_upwards [ae_forall_coord_of_ae hFF'] with ω hω
    refine le_min (hΔ n ω) ((canonEmpiricalSup_le_ofReal P hFi hF n ω).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [hcF]
    unfold empDev canonSample
    simp only [hHdef, hω]
    ring
  have hle : ∀ n, outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n) ≤
      ∫⁻ ω, Y n ω ∂canonLaw P := fun n => by
    rw [outerLIntegral_eq_lintegral_measurableCover]
    exact lintegral_mono_ae (measurableCover_ae_le (hYm n) (hTY n))
  have hHint : ∀ i, ∫ ω, H (ω i) ∂canonLaw P = c := fun i =>
    integral_comp_eval_canonLaw P hHm.aestronglyMeasurable i
  have hHinti : ∀ i, Integrable (fun ω : ℕ → 𝒳 => H (ω i)) (canonLaw P) := fun i =>
    integrable_comp_eval_canonLaw P hHi i
  have hempDev : ∀ n ω, empDev P canonSample n H ω + 2 * c =
      (n : ℝ)⁻¹ * ∑ i : Fin n, H (ω i) + c := fun n ω => by
    unfold empDev canonSample
    rw [Fin.sum_univ_eq_sum_range (fun i => H (ω i)) n, ← hcdef]
    ring
  have hlim : Tendsto (fun n => ∫⁻ ω, Y n ω ∂canonLaw P) atTop (𝓝 0) := by
    refine tendsto_lintegral_zero_of_le_of_tendsto (G := G)
      (g := fun _ => ENNReal.ofReal (2 * c)) (fun n => (hYm n).aemeasurable)
      (fun n => (hGm n).aemeasurable) (fun n => Eventually.of_forall fun ω => min_le_right _ _)
      ?_ ?_ ?_ (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [hae] with ω hω
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
        (fun _ => zero_le) fun n => min_le_left _ _
    · have h := ae_tendsto_empDev (μ := canonLaw P) measurable_canonSample
        (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P) hHm
        (by rw [map_canonSample]; exact hHi)
      rw [map_canonSample] at h
      filter_upwards [h] with ω hω
      have := ENNReal.tendsto_ofReal (hω.add_const (2 * c))
      rwa [zero_add] at this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hint : Integrable (fun ω : ℕ → 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, H (ω i) + c)
          (canonLaw P) :=
        ((integrable_finsetSum Finset.univ fun (i : Fin n) _ => hHinti (i : ℕ)).const_mul
          _).add (integrable_const c)
      simp only [hGdef, hempDev]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        have : 0 ≤ ∑ i : Fin n, H (ω i) := Finset.sum_nonneg fun i _ => abs_nonneg _
        positivity), integral_add ((integrable_finsetSum Finset.univ fun (i : Fin n) _ =>
          hHinti (i : ℕ)).const_mul _) (integrable_const c), integral_const_mul,
        integral_finsetSum Finset.univ fun (i : Fin n) _ => hHinti (i : ℕ)]
      simp only [hHint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        integral_const, probReal_univ, one_smul, lintegral_const, measure_univ, mul_one]
      congr 1
      field_simp
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

/-- **Glivenko–Cantelli classes and convergence in outer mean**: a class with integrable members
and an integrable envelope is `P`-Glivenko–Cantelli if and only if `E*‖ℙₙ − P‖_𝓕 → 0`. No
measurability of the class is needed. -/
theorem isGlivenkoCantelli_iff_tendsto_outerLIntegral (hint : ∀ f ∈ 𝓕, Integrable f P)
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔
      Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 0) :=
  ⟨fun h => h.tendsto_outerLIntegral_canonEmpiricalSup hFi hF,
    isGlivenkoCantelli_of_tendsto_outerLIntegral hint hFi hF⟩

/-- The same equivalence with the outer means on `(𝒳ⁿ, Pⁿ)`. -/
theorem isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi (hint : ∀ f ∈ 𝓕, Integrable f P)
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ Tendsto (fun n =>
      outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n)) atTop (𝓝 0) := by
  rw [isGlivenkoCantelli_iff_tendsto_outerLIntegral hint hFi hF]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact outerLIntegral_canonEmpiricalSup_eq hn

/-- **Convergence in outer mean of a weak Glivenko–Cantelli class** (p. 187), for an arbitrary
class with an integrable envelope `F`: if `‖ℙₙ − P‖*_𝓕 → 0` in outer probability, then
`E*‖ℙₙ − P‖_𝓕 → 0`. The book argues with the Hoffmann-Jørgensen inequality
(Proposition A.1.5); here the uniform integrability coming from the envelope is used: with
`h_K = (|F| − K)⁺`, the cover of `‖ℙₙ − P‖_𝓕` is at most `ℙₙ h_K + K + P|F|` almost surely, so
`E*‖ℙₙ − P‖_𝓕 ≤ δ + P h_K + (K + P|F|) P*(‖ℙₙ − P‖_𝓕 > δ)`. -/
theorem IsWeakGlivenkoCantelli.tendsto_outerLIntegral_canonEmpiricalSup
    (hW : IsWeakGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 0) := by
  set F' : 𝒳 → ℝ := hFi.1.aemeasurable.mk F with hF'def
  have hF'm : Measurable F' := hFi.1.aemeasurable.measurable_mk
  have hFF' : F =ᵐ[P] F' := hFi.1.aemeasurable.ae_eq_mk
  set c : ℝ := ∫ z, |F' z| ∂P with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun z => abs_nonneg _
  have hcF : ∫ z, |F z| ∂P = c := integral_congr_ae (hFF'.fun_comp abs)
  set h : ℕ → 𝒳 → ℝ := fun K z => max (|F' z| - K) 0 with hhdef
  have hhm : ∀ K, Measurable (h K) := fun K =>
    ((continuous_abs.measurable.comp hF'm).sub measurable_const).max measurable_const
  have hhi : ∀ K, Integrable (h K) P := fun K =>
    ((integrable_congr hFF').1 hFi).abs.mono' (hhm K).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [K.cast_nonneg (α := ℝ)]) (abs_nonneg _))
  have hh0 : ∀ K z, 0 ≤ h K z := fun K z => le_max_right _ _
  have hhlim : Tendsto (fun K : ℕ => ENNReal.ofReal (∫ z, h K z ∂P)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun z => |F' z|)
      (fun K => (hhm K).aestronglyMeasurable) ((integrable_congr hFF').1 hFi).abs
      (fun K => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [K.cast_nonneg (α := ℝ)]) (abs_nonneg _))
      (Eventually.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|F' z|⌉₊] with K hK
        have : |F' z| ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hK)
        simp only [hhdef]
        rw [max_eq_right (by linarith)])
    have h2 := ENNReal.tendsto_ofReal this
    simpa using h2
  -- the almost sure bound on the covers
  set B : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun K n ω =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ range n, h K (ω i)) + ENNReal.ofReal (K + c) with hBdef
  have hBm : ∀ K n, Measurable (B K n) := fun K n =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ =>
      (hhm K).comp (measurable_pi_apply i)))).add measurable_const
  have hTB : ∀ K n, canonEmpiricalSup P 𝓕 n ≤ᵐ[canonLaw P] B K n := fun K n => by
    filter_upwards [ae_forall_coord_of_ae hFF'] with ω hω
    refine (canonEmpiricalSup_le_ofReal P hFi hF n ω).trans ?_
    rw [hcF]
    show _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ range n, h K (ω i)) + ENNReal.ofReal (K + c)
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hh0 K _)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ∑ i ∈ range n, |F (ω i)| ≤ ∑ i ∈ range n, h K (ω i) + n * (K : ℝ) := by
      have : ∀ i ∈ range n, |F (ω i)| ≤ h K (ω i) + K := fun i _ => by
        simp only [hhdef, hω i]; linarith [le_max_left (|F' (ω i)| - K) 0]
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hnK : (n : ℝ)⁻¹ * (n * (K : ℝ)) ≤ K := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, |F (ω i)| + c
        ≤ (n : ℝ)⁻¹ * (∑ i ∈ range n, h K (ω i) + n * (K : ℝ)) + c := by gcongr
      _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, h K (ω i) + (K + c) := by rw [mul_add]; linarith
  have hmeanh : ∀ K n : ℕ, 0 < n →
      ∫⁻ ω, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ range n, h K (ω i)) ∂canonLaw P =
        ENNReal.ofReal (∫ z, h K z ∂P) := by
    intro K n hn
    have hBi : Integrable (fun ω : ℕ → 𝒳 => (n : ℝ)⁻¹ * ∑ i ∈ range n, h K (ω i))
        (canonLaw P) :=
      (integrable_finsetSum _ fun i _ => integrable_comp_eval_canonLaw P (hhi K) i).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall fun ω =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hh0 K _)), integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_comp_eval_canonLaw P (hhi K) i]
    simp only [integral_comp_eval_canonLaw P (hhm K).aestronglyMeasurable, Finset.sum_const,
      card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  -- the bound for each `δ`, `K` and `n > 0`
  have hmain : ∀ (δ : ℝ) (K n : ℕ), 0 < δ → 0 < n →
      outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n) ≤ ENNReal.ofReal δ +
        (ENNReal.ofReal (∫ z, h K z ∂P) + ENNReal.ofReal (K + c) *
          canonLaw P {ω | ∃ f ∈ 𝓕, δ < |empDev P canonSample n f ω|}) := by
    intro δ K n hδ hn
    set Z := canonEmpiricalSupCover P 𝓕 n
    have hZm : Measurable Z := measurable_canonEmpiricalSupCover P 𝓕 n
    have hZB : Z ≤ᵐ[canonLaw P] B K n := (canonEmpiricalSupCover_ae_eq P 𝓕 n).le.trans
      (measurableCover_ae_le (hBm K n) (hTB K n))
    set A : Set (ℕ → 𝒳) := {ω | ENNReal.ofReal δ < Z ω} with hAdef
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hZm
    have hA : canonLaw P A ≤ canonLaw P {ω | ∃ f ∈ 𝓕, δ < |empDev P canonSample n f ω|} := by
      have h1 : canonLaw P A =
          canonLaw P {ω | ENNReal.ofReal δ < canonEmpiricalSup P 𝓕 n ω} := by
        rw [measure_lt_eq_measure_lt_measurableCover (T := canonEmpiricalSup P 𝓕 n)]
        refine measure_congr ?_
        filter_upwards [canonEmpiricalSupCover_ae_eq P 𝓕 n] with ω hω
        show (ENNReal.ofReal δ < canonEmpiricalSupCover P 𝓕 n ω) ↔ _
        rw [hω]
      rw [h1]
      refine measure_mono fun ω hω => ?_
      obtain ⟨g, h2⟩ := lt_iSup_iff.1
        (show ENNReal.ofReal δ < canonEmpiricalSup P 𝓕 n ω from hω)
      obtain ⟨hg, h3⟩ := lt_iSup_iff.1 h2
      exact ⟨g, hg, (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1⟩
    have hpt : Z ≤ᵐ[canonLaw P] fun ω => ENNReal.ofReal δ + A.indicator (B K n) ω := by
      filter_upwards [hZB] with ω hω
      by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA]; exact le_add_left hω
      · rw [indicator_of_notMem hωA, add_zero]
        exact not_lt.1 hωA
    calc outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)
        = ∫⁻ ω, Z ω ∂canonLaw P := (lintegral_canonEmpiricalSupCover P 𝓕 n).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal δ + A.indicator (B K n) ω) ∂canonLaw P :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal δ + ∫⁻ ω in A, B K n ω ∂canonLaw P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator hAm]
      _ ≤ ENNReal.ofReal δ + (ENNReal.ofReal (∫ z, h K z ∂P) +
            ENNReal.ofReal (K + c) * canonLaw P A) := by
          gcongr
          rw [hBdef, lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
          gcongr
          rw [← hmeanh K n hn]
          exact setLIntegral_le_lintegral _ _
      _ ≤ _ := by gcongr
  -- the limit
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨K, hK⟩ := (hhlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (by positivity : (0 : ℝ) < r / 3)))).exists
  have hW' := ENNReal.Tendsto.const_mul (hW.2 (r / 3) (by positivity))
    (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (K + c))
  rw [mul_zero] at hW'
  filter_upwards [hW'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (by positivity : (0 : ℝ) < r / 3))), eventually_gt_atTop 0] with n hn hn0
  calc outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)
      ≤ _ := hmain (r / 3) K n (by positivity) hn0
    _ ≤ ENNReal.ofReal (r / 3) + (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) := by
        gcongr
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ η := hrη.le

/-- **Weak Glivenko–Cantelli classes are Glivenko–Cantelli** (p. 187, through Lemma 2.4.6,
p. 188), for an arbitrary class with an integrable envelope: convergence of `‖ℙₙ − P‖*_𝓕` to
zero in outer probability implies outer almost sure convergence. No measurability of the class
is needed (the book: `P`-measurable classes in Theorem 2.4.3, measurable members in
Lemma 2.4.6). -/
theorem IsWeakGlivenkoCantelli.isGlivenkoCantelli_of_integrable
    (hW : IsWeakGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) : IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_tendsto_outerLIntegral hW.1 hFi hF
    (hW.tendsto_outerLIntegral_canonEmpiricalSup hFi hF)

/-- **Weak and almost sure Glivenko–Cantelli coincide** (p. 187) for every class with an
integrable envelope. -/
theorem isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_integrable {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ IsWeakGlivenkoCantelli P 𝓕 :=
  ⟨IsGlivenkoCantelli.isWeakGlivenkoCantelli,
    fun hW => hW.isGlivenkoCantelli_of_integrable hFi hF⟩

end Reverse

/-! ### Theorem 2.4.3 for `P`-measurable classes -/

section PMeasurable

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- The truncation inside the symmetrized supremum: with `A = {F ≤ M}`,
`‖ℙₙ°‖_𝓕 ≤ ‖ℙₙ°‖_{𝓕_M} + n⁻¹ ∑ |F(xᵢ)| 1_{Aᶜ}(xᵢ)`. -/
theorem symmetrizedSup_le_truncClass_add {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (M : ℝ) (n : ℕ) (p : (Fin n → 𝒳) × (Fin n → Bool)) :
    symmetrizedSup 𝓕 n p ≤ symmetrizedSup (truncClass 𝓕 F M) n p +
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, {z | F z ≤ M}ᶜ.indicator (fun z => |F z|) (p.1 i)) := by
  refine iSup₂_le fun f hf => ?_
  set A : Set 𝒳 := {z | F z ≤ M}
  have hsplit : (n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * f (p.1 i) =
      (n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * A.indicator f (p.1 i) +
        (n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * Aᶜ.indicator f (p.1 i) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, indicator_self_add_compl_apply]
  rw [hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le
    (f := fun h (_ : h ∈ truncClass 𝓕 F M) => ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * h (p.1 i)‖ₑ)
    (A.indicator f) ⟨f, hf, rfl⟩ le_rfl) ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) hn
  have hb : |boolSign (p.2 i)| = 1 := by cases p.2 i <;> simp
  rw [abs_mul, hb, one_mul]
  by_cases hz : p.1 i ∈ Aᶜ
  · rw [indicator_of_mem hz, indicator_of_mem hz]; exact hF f hf _ |>.trans (le_abs_self _)
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, abs_zero]

/-- **Theorem 2.4.3, sufficiency, in outer mean, for `P`-measurable classes** (p. 186): if `𝓕` is
`P`-measurable (Definition 2.3.3, p. 173), has a measurable envelope `F` with `P F < ∞`, and every
truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`, `M > 0`, satisfies the random `L₁` entropy
condition, then `E*‖ℙₙ − P‖_𝓕 → 0` on `(𝒳ⁿ, Pⁿ)`. The proof is the book's: symmetrization with
Fubini's theorem for `P`-measurable classes, truncation, and the finite-net bound at a fixed
sample (`tendsto_lintegral_symmetrizedSup_of_hasRandomL1Entropy`). -/
theorem IsPMeasurableClass.tendsto_outerLIntegral_empiricalSup_of_hasRandomL1Entropy
    (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n))
      atTop (𝓝 0) := by
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    integrable_of_measurable_of_abs_le (h.1 f hf) hFi (hF f hf)
  set tail : ℕ → 𝒳 → ℝ := fun k => {z | F z ≤ (k : ℝ) + 1}ᶜ.indicator (fun z => |F z|)
    with htaildef
  have htailm : ∀ k, Measurable (tail k) := fun k =>
    (continuous_abs.measurable.comp hFm).indicator
      (measurableSet_le hFm measurable_const).compl
  have htail0 : ∀ k z, 0 ≤ tail k z := fun k z => by
    simp only [htaildef]
    by_cases hz : z ∈ {z | F z ≤ (k : ℝ) + 1}ᶜ
    · rw [indicator_of_mem hz]; exact abs_nonneg _
    · rw [indicator_of_notMem hz]
  set L : ℕ → ℝ≥0∞ := fun k => ∫⁻ z, ENNReal.ofReal (tail k z) ∂P with hLdef
  have hL : Tendsto L atTop (𝓝 0) := by
    have h1 := tendsto_integral_indicator_compl_le P hFm (continuous_abs.measurable.comp hFm)
      hFi.abs
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    exact ofReal_integral_eq_lintegral_ofReal (f := tail k)
      (hFi.abs.indicator (measurableSet_le hFm measurable_const).compl)
      (Eventually.of_forall (htail0 k))
  -- the bound at sample size `n > 0` and truncation level `k + 1`
  have hbound : ∀ k : ℕ, ∀ n : ℕ, 0 < n →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) ≤
        2 * (∫⁻ x, ∫⁻ e, symmetrizedSup (truncClass 𝓕 F ((k : ℝ) + 1)) n (x, e)
          ∂(rademacherMeasure n) ∂(Measure.pi fun _ : Fin n => P) + L k) := by
    intro k n hn
    set Pn := Measure.pi fun _ : Fin n => P
    set B : (Fin n → 𝒳) → ℝ≥0∞ := fun x =>
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, tail k (x i)) with hBdef
    have hBm : Measurable B := ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ => (htailm k).comp (measurable_pi_apply i)))
    have hBint : ∫⁻ x, B x ∂Pn = L k := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have he : ∀ x : Fin n → 𝒳, B x = ENNReal.ofReal (n : ℝ)⁻¹ *
          ∑ i, ENNReal.ofReal (tail k (x i)) := fun x => by
        show ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, tail k (x i)) = _
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun i _ => htail0 k _]
      simp only [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
      swap
      · intro i _
        exact ENNReal.measurable_ofReal.comp ((htailm k).comp (measurable_pi_apply i))
      have hi : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal (tail k (x i)) ∂Pn = L k := fun i =>
        (measurePreserving_eval (μ := fun _ : Fin n => P) i).lintegral_comp
          (ENNReal.measurable_ofReal.comp (htailm k))
      simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast,
        ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _), one_mul]
    calc outerLIntegral Pn (empiricalSup P 𝓕 n)
        ≤ 2 * outerLIntegral (Pn.prod (rademacherMeasure n)) (symmetrizedSup 𝓕 n) :=
          EmpiricalProcess.outerLIntegral_empiricalSup_le P h.1 h𝓕i n
      _ = 2 * ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) ∂Pn := by
          rw [h.outerLIntegral_symmetrizedSup_eq_lintegral_prod n]
      _ ≤ 2 * ∫⁻ x, (∫⁻ e, symmetrizedSup (truncClass 𝓕 F ((k : ℝ) + 1)) n (x, e)
            ∂(rademacherMeasure n) + B x) ∂Pn := by
          gcongr with x
          calc ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
              ≤ ∫⁻ e, (symmetrizedSup (truncClass 𝓕 F ((k : ℝ) + 1)) n (x, e) + B x)
                  ∂(rademacherMeasure n) :=
                lintegral_mono fun e => symmetrizedSup_le_truncClass_add hF _ n (x, e)
            _ = _ := by
                rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
                  mul_one]
      _ = 2 * (∫⁻ x, ∫⁻ e, symmetrizedSup (truncClass 𝓕 F ((k : ℝ) + 1)) n (x, e)
            ∂(rademacherMeasure n) ∂Pn + L k) := by
          rw [lintegral_add_right' _ hBm.aemeasurable, hBint]
  -- the limit
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have h2L : Tendsto (fun k => 2 * L k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL (Or.inr ENNReal.ofNat_ne_top) (a := 2)
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 h2L) _ hη2).exists
  have hMpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS := tendsto_lintegral_symmetrizedSup_of_hasRandomL1Entropy P
    (𝓑 := truncClass 𝓕 F ((k : ℝ) + 1))
    (by rintro _ ⟨f, hf, rfl⟩; exact (h.1 f hf).indicator (measurableSet_le hFm measurable_const))
    hMpos (abs_le_of_mem_truncClass hF hMpos.le) (hent _ hMpos)
  have h2S := ENNReal.Tendsto.const_mul hS (Or.inr ENNReal.ofNat_ne_top) (a := 2)
  rw [mul_zero] at h2S
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h2S) _ hη2, eventually_gt_atTop 0] with n hn hn0
  calc outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n)
      ≤ _ := hbound k n hn0
    _ = 2 * ∫⁻ x, ∫⁻ e, symmetrizedSup (truncClass 𝓕 F ((k : ℝ) + 1)) n (x, e)
          ∂(rademacherMeasure n) ∂(Measure.pi fun _ : Fin n => P) + 2 * L k := mul_add _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn hk
    _ = η := ENNReal.add_halves η

/-- **Theorem 2.4.3, sufficiency, for `P`-measurable classes** (p. 186): under the hypotheses of
`IsPMeasurableClass.tendsto_outerLIntegral_empiricalSup_of_hasRandomL1Entropy`, `𝓕` is
`P`-Glivenko–Cantelli (`‖ℙₙ − P‖*_𝓕 → 0` almost surely); the almost sure convergence follows
from the convergence in outer mean through the reverse submartingale of the symmetric covers
(Lemma 2.4.6, `isGlivenkoCantelli_of_tendsto_outerLIntegral`), as in the book. -/
theorem IsPMeasurableClass.isGlivenkoCantelli_of_hasRandomL1Entropy
    (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    IsGlivenkoCantelli P 𝓕 :=
  (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi
    (fun f hf => integrable_of_measurable_of_abs_le (h.1 f hf) hFi (hF f hf)) hFi hF).2
    (h.tendsto_outerLIntegral_empiricalSup_of_hasRandomL1Entropy hFm hFi hF hent)

/-- **Desymmetrization in mean** (Lemma 2.3.6, p. 175, as used in the proof of Theorem 2.4.3,
p. 187) for a `P`-measurable class of integrable functions with `|P f| ≤ c`:
`E_X E_ε ‖ℙₙ°‖_𝓕 ≤ 2 E*‖ℙₙ − P‖_𝓕 + c n^{-1/2}`. -/
theorem IsPMeasurableClass.lintegral_symmetrizedSup_le_two_mul_add (h : IsPMeasurableClass P 𝓕)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {c : ℝ} (hc : ∀ f ∈ 𝓕, |∫ z, f z ∂P| ≤ c) (n : ℕ) :
    ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) +
        ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
  set Pn := Measure.pi fun _ : Fin n => P
  set ρ := rademacherMeasure n
  have hb : Measurable boolSign := measurable_of_countable _
  have hUm : Measurable fun p : (Fin n → 𝒳) × (Fin n → Bool) =>
      ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hb.comp ((measurable_pi_apply i).comp measurable_snd))).eNorm
  have hTm : Measurable fun p : (Fin n → 𝒳) × (Fin n → Bool) =>
      ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ := measurable_const.mul hUm
  have hT : ∫⁻ p, ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ ∂(Pn.prod ρ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
    rw [lintegral_const_mul _ hUm]
    gcongr
    rw [lintegral_prod _ hUm.aemeasurable]
    calc ∫⁻ x, ∫⁻ e, ‖(n : ℝ)⁻¹ * ∑ i, boolSign ((x, e).2 i)‖ₑ ∂ρ ∂Pn
        ≤ ∫⁻ _x, ENNReal.ofReal (√(n : ℝ))⁻¹ ∂Pn :=
          lintegral_mono fun x => lintegral_enorm_inv_mul_sum_boolSign_le n
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂ρ ∂Pn
      = outerLIntegral (Pn.prod ρ) (symmetrizedSup 𝓕 n) :=
        (h.outerLIntegral_symmetrizedSup_eq_lintegral_prod n).symm
    _ ≤ outerLIntegral (Pn.prod ρ) (fun p => symmetrizedSupCentered 𝓕 n
          (fun _ f => ∫ y, f y ∂P) p + ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ) :=
        outerLIntegral_mono fun p =>
          symmetrizedSup_le_symmetrizedSupCentered_add 𝓕 (fun f => ∫ y, f y ∂P) hc p
    _ ≤ outerLIntegral (Pn.prod ρ) (symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P)) +
          outerLIntegral (Pn.prod ρ) (fun p =>
            ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ) :=
        outerLIntegral_add_le _ _
    _ ≤ 2 * outerLIntegral Pn (empiricalSup P 𝓕 n) +
          ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
        gcongr
        · exact outerLIntegral_symmetrizedSupCentered_le P h.1 h𝓕i n
        · rw [outerLIntegral_of_measurable hTm]; exact hT

/-- The symmetrized empirical process of a `P`-measurable Glivenko–Cantelli class converges to
zero in mean (proof of Theorem 2.4.3, p. 187): `E_X E_ε ‖n⁻¹ ∑ εᵢ δ_{Xᵢ}‖_𝓕 → 0`, for a class with
an integrable envelope. -/
theorem IsPMeasurableClass.tendsto_lintegral_symmetrizedSup (h : IsPMeasurableClass P 𝓕)
    (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  have hmean := (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi hGC.1 hFi hF).1 hGC
  set c : ℝ := ∫ z, |F z| ∂P
  have hc : ∀ f ∈ 𝓕, |∫ z, f z ∂P| ≤ c := fun f hf =>
    abs_integral_le_integral_abs.trans (integral_mono (hGC.1 f hf).abs hFi.abs
      fun z => (hF f hf z).trans (le_abs_self _))
  have hsqrt : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rwa [Real.sqrt_zero] at this
    have := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at this
    simpa only [Real.sqrt_inv] using this
  have hlim : Tendsto (fun n => 2 * outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empiricalSup P 𝓕 n) + ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul hmean (Or.inr ENNReal.ofNat_ne_top) (a := 2)).add
      (ENNReal.Tendsto.const_mul hsqrt (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => h.lintegral_symmetrizedSup_le_two_mul_add hGC.1 hc n

/-- **Theorem 2.4.3, necessity, for `P`-measurable classes** (p. 186; proof p. 187): if `𝓕` is
`P`-measurable (Definition 2.3.3, p. 173), has a measurable envelope `F` with `P F < ∞` and is
`P`-Glivenko–Cantelli, then for every `M` the truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`
satisfies the random `L₁` entropy condition. The proof follows
`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass` (whose docstring lists the deviations from
the book), with the convergence in mean of the symmetrized process from
`IsPMeasurableClass.tendsto_lintegral_symmetrizedSup` and Markov's inequality for the almost
everywhere measurable symmetrized means. The book proves the stronger display (2.4.5),
`E* log N(ε, 𝓕_M, L₂(ℙₙ)) = o(n)`; only the convergence in outer probability of
`n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ))` is proved here; (2.4.5) and the convergence in outer mean of the
entropy are `IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`. -/
theorem IsPMeasurableClass.hasRandomL1Entropy_truncClass (h : IsPMeasurableClass P 𝓕)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) (M : ℝ) : HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  intro ε hε δ hδ
  have h𝓕m : ∀ f ∈ 𝓕, Measurable f := h.1
  -- the constants
  set c₁ : ℝ := (1 - Real.exp (-1)) / √2 with hc₁def
  set c₂ : ℝ := Real.exp 1 * √(2 * Real.pi) with hc₂def
  have hc₁ : 0 < c₁ := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [hc₁def]; exact div_pos (by linarith) (by positivity)
  have hc₂ : 0 < c₂ := by positivity
  set τ : ℝ := c₁ * ε * √(δ / 2) with hτdef
  have hτ : 0 < τ := by rw [hτdef]; have := Real.sqrt_pos.2 (half_pos hδ); positivity
  set B : ℝ := max M 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  set K : ℝ := (B + 1) / τ with hKdef
  have hK : 0 < K := by positivity
  have hq : B / (4 * K) ≤ τ / 4 := by
    rw [hKdef, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  set η : ℝ := 3 * τ / (4 * K) with hηdef
  have hη : 0 < η := by positivity
  -- the symmetrized means
  set R : ∀ n : ℕ, (Fin n → 𝒳) → ℝ≥0∞ := fun n x =>
    ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) with hRdef
  have hRm : ∀ n, AEMeasurable (R n) (Measure.pi fun _ : Fin n => P) := fun n =>
    (h.aemeasurable_symmetrizedSup n).lintegral_prod_right'
  have hRlim := h.tendsto_lintegral_symmetrizedSup hGC hFi hF
  -- for large `n`, a large packing number forces a large symmetrized mean
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.exp 1 * √(2 * Real.pi) + 1 ≤ Real.exp (δ * n / 2) := by
    have := (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (half_pos hδ))).eventually_ge_atTop (Real.exp 1 * √(2 * Real.pi) + 1)
    filter_upwards [this] with n hn
    simp only [Function.comp_apply] at hn
    rwa [show δ * n / 2 = δ / 2 * n by ring]
  have hsub : ∀ᶠ n : ℕ in atTop, {x : Fin n → 𝒳 | ENNReal.ofReal (Real.exp (δ * n)) <
      (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) : ℝ≥0∞)} ⊆
      {x | ENNReal.ofReal η ≤ R n x} := by
    filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn0 x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    set u : ℝ := Real.exp (δ * n / 2) with hudef
    have hu1 : 1 ≤ u := le_trans (by linarith [hc₂.le]) hn
    have hu2 : Real.exp (δ * n) = u ^ 2 := by
      rw [hudef, sq, ← Real.exp_add]; ring_nf
    set m : ℕ := ⌊Real.exp (δ * n)⌋₊ with hmdef
    have hmlt : Real.exp (δ * n) < m + 1 := Nat.lt_floor_add_one _
    have hmu : c₂ * u ≤ m := by
      have : c₂ * u ≤ u ^ 2 - 1 := by nlinarith
      linarith [hu2]
    have hm : c₂ ≤ m := le_trans (le_mul_of_one_le_right hc₂.le hu1) hmu
    have hD : ((m + 1 : ℕ) : ℕ∞) ≤
        lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) := by
      have hlt : ((m : ℕ) : ℕ∞) < lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
          (truncClass 𝓕 F M) := by
        by_contra hle
        push Not at hle
        refine absurd hx (not_lt.2 ((ENat.toENNReal_le.2 hle).trans ?_))
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_pos _).le)
      exact_mod_cast Order.add_one_le_of_lt hlt
    have hmain := ofReal_mul_sqrt_log_le_of_le_lpPackingNumber hn0 x h𝓕m hFm hF M hε.le hK hm hD
    have hlog : δ * n / 2 ≤ Real.log (m / c₂) := by
      rw [Real.le_log_iff_exp_le (div_pos (hc₂.trans_le hm) hc₂), ← hudef, le_div_iff₀ hc₂]
      linarith
    have hlow : τ * √(n : ℝ) ≤ c₁ * ε * √(Real.log (m / c₂)) := by
      rw [hτdef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal τ ≤ ENNReal.ofReal √(n : ℝ) *
        (ENNReal.ofReal K * R n x + ENNReal.ofReal (B / (4 * K))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
      exact (ENNReal.ofReal_le_ofReal hlow).trans hmain
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hnR)).ne'
      ENNReal.ofReal_ne_top).1 h1
    have h3 : ENNReal.ofReal (3 * τ / 4) + ENNReal.ofReal (τ / 4) ≤
        ENNReal.ofReal K * R n x + ENNReal.ofReal (τ / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      calc ENNReal.ofReal (3 * τ / 4 + τ / 4) = ENNReal.ofReal τ := by ring_nf
        _ ≤ _ := h2.trans (by gcongr)
    have h4 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
    have h5 : ENNReal.ofReal K * ENNReal.ofReal η = ENNReal.ofReal (3 * τ / 4) := by
      rw [← ENNReal.ofReal_mul hK.le, hηdef]
      congr 1
      field_simp
    rw [← h5] at h4
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top).1 h4
  -- Markov's inequality
  have hmarkov : Tendsto (fun n => (∫⁻ x, R n x ∂(Measure.pi fun _ : Fin n => P)) /
      ENNReal.ofReal η) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hRlim (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
    rwa [ENNReal.zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmarkov
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with n hn
  exact (measure_mono hn).trans (meas_ge_le_lintegral_div (hRm n)
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top)

/-- **Theorem 2.4.3 for `P`-measurable classes** (p. 186), the equivalence: a `P`-measurable class
(Definition 2.3.3, p. 173) with a measurable envelope `F`, `P F < ∞`, is `P`-Glivenko–Cantelli if
and only if every truncated class `𝓕_M`, `M > 0`, satisfies the random `L₁` entropy condition;
in that case `E*‖ℙₙ − P‖_𝓕 → 0` (`isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi`). The
docstrings of the two directions list the deviations from the book. -/
theorem IsPMeasurableClass.isGlivenkoCantelli_iff_hasRandomL1Entropy
    (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) :=
  ⟨fun hGC M _ => h.hasRandomL1Entropy_truncClass hFm hFi hF hGC M,
    h.isGlivenkoCantelli_of_hasRandomL1Entropy hFm hFi hF⟩

/-- **Theorem 2.4.3** (p. 186) for `P`-measurable classes with the weak Glivenko–Cantelli
property, as in the book's converse: a `P`-measurable class with a measurable envelope `F`,
`P F < ∞`, has `‖ℙₙ − P‖*_𝓕 → 0` in outer probability if and only if every truncated class
`𝓕_M`, `M > 0`, satisfies the random `L₁` entropy condition. -/
theorem IsPMeasurableClass.isWeakGlivenkoCantelli_iff_hasRandomL1Entropy
    (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsWeakGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  rw [← isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_integrable hFi hF]
  exact h.isGlivenkoCantelli_iff_hasRandomL1Entropy hFm hFi hF

end PMeasurable

/-! ### Non-vacuity -/

/-- The class `diracSpikes` is `P`-measurable for the point mass at `0` (it is pointwise
separable relative to `L₁`, though not pointwise measurable). -/
theorem isPMeasurableClass_diracSpikes :
    IsPMeasurableClass (Measure.dirac (0 : ℝ)) diracSpikes :=
  isPointwiseSeparableLp_diracSpikes.isPMeasurableClass fun _ hf =>
    measurable_of_mem_diracSpikes hf

/-- The truncations of `diracSpikes` satisfy the random `L₁` entropy condition under the point
mass at `0`, directly: almost surely every observation is `0`, every member vanishes at `0`, and
then the `L₁(ℙₙ)` packing number is at most `1`. -/
theorem hasRandomL1Entropy_truncClass_diracSpikes (M : ℝ) :
    HasRandomL1Entropy (Measure.dirac (0 : ℝ)) (truncClass diracSpikes (fun _ => 1) M) := by
  intro ε hε δ hδ
  have hmem0 : ∀ a ∈ truncClass diracSpikes (fun _ => 1) M, Measurable a ∧ a 0 = 0 := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨(measurable_of_mem_diracSpikes hf).indicator
      (measurableSet_le measurable_const measurable_const), ?_⟩
    have hf0 : f 0 = 0 := by
      rcases hf with rfl | ⟨t, ht, rfl⟩
      · rfl
      · exact indicator_of_notMem (show (0 : ℝ) ∉ ({t} : Set ℝ) from
          fun h => (ne_of_lt (mem_Ioi.1 ht)) (mem_singleton_iff.1 h)) _
    by_cases h0 : (0 : ℝ) ∈ {z : ℝ | (fun _ => (1 : ℝ)) z ≤ M}
    · show {z : ℝ | (fun _ => (1 : ℝ)) z ≤ M}.indicator f 0 = 0
      rw [indicator_of_mem h0, hf0]
    · show {z : ℝ | (fun _ => (1 : ℝ)) z ≤ M}.indicator f 0 = 0
      rw [indicator_of_notMem h0]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  symm
  refine measure_mono_null (t := ⋃ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' {0}ᶜ) ?_
    (measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ ?_)
  · intro x hx
    by_contra hall
    simp only [mem_iUnion, Set.mem_preimage, mem_compl_iff, mem_singleton_iff, not_exists,
      not_not] at hall
    simp only [mem_ofPred_eq] at hx
    have hD : lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
        (truncClass diracSpikes (fun _ => 1) M) ≤ (1 : ℕ) := by
      refine lpPackingNumber_le_of_forall_finset fun S hS hsep =>
        Finset.card_le_one.2 fun a ha b hb => by_contra fun hne => ?_
      have h1 : ENNReal.ofReal ε < eLpNorm (a - b) 1 (empiricalMeasure x) := hsep ha hb hne
      obtain ⟨ham, ha0⟩ := hmem0 a (hS ha)
      obtain ⟨hbm, hb0⟩ := hmem0 b (hS hb)
      rw [eLpNorm_one_empiricalMeasure hn x (ham.sub hbm)] at h1
      simp [hall, ha0, hb0] at h1
    refine absurd hx (not_lt.2 ((ENat.toENNReal_le.2 hD).trans ?_))
    rw [Nat.cast_one, ENat.toENNReal_one, ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by positivity)
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp

/-- **Non-vacuity of Theorem 2.4.3 for `P`-measurable classes** (both directions): the
truncations of `diracSpikes` satisfy the random `L₁` entropy condition
(`hasRandomL1Entropy_truncClass_diracSpikes`, proved directly), so the class is
Glivenko–Cantelli through the sufficiency part; conversely its Glivenko–Cantelli property gives
the entropy condition through the necessity part. -/
example : IsGlivenkoCantelli (Measure.dirac (0 : ℝ)) diracSpikes :=
  isPMeasurableClass_diracSpikes.isGlivenkoCantelli_of_hasRandomL1Entropy measurable_const
    (integrable_const 1) (fun _ hf => abs_le_one_of_mem_diracSpikes hf) fun M _ =>
      hasRandomL1Entropy_truncClass_diracSpikes M

example (M : ℝ) :
    HasRandomL1Entropy (Measure.dirac (0 : ℝ)) (truncClass diracSpikes (fun _ => 1) M) :=
  isPMeasurableClass_diracSpikes.hasRandomL1Entropy_truncClass measurable_const
    (integrable_const 1) (fun _ hf => abs_le_one_of_mem_diracSpikes hf)
    isGlivenkoCantelli_diracSpikes M

/-- **Non-vacuity of Lemma 2.4.6 for arbitrary classes**, for the half-lines under any `P`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    (fun ω => (canonEmpiricalSupCover P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
        (n + 1) ω).toReal) ≤ᵐ[canonLaw P]
      (canonLaw P)[fun ω => (canonEmpiricalSupCover P
        (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n ω).toReal |
          permInvariantSigma ℝ (n + 1)] :=
  ae_le_condExp_canonEmpiricalSupCover (integrable_const (1 : ℝ)) (by
    rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]) hn

/-- **Non-vacuity of the convergence in outer mean**: the half-lines have
`E*‖ℙₙ − P‖ → 0` under every `P` on `ℝ`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    Tendsto (fun n => outerLIntegral (canonLaw P)
      (canonEmpiricalSup P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n)) atTop
      (𝓝 0) :=
  (isGlivenkoCantelli_Iic P).tendsto_outerLIntegral_canonEmpiricalSup (integrable_const (1 : ℝ))
    (by
      rintro _ ⟨t, rfl⟩ z
      by_cases hz : z ∈ Iic t
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz])

end EmpiricalProcess
