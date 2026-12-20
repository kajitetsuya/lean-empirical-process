/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Unions

/-!
# Donsker sequences and elliptical classes

van der Vaart and Wellner (2023), §2.13.1–2.13.2 (Theorems 2.13.1 and 2.13.2, pp. 323–325).

## Main results

* `isDonskerL2_range_of_summable_centred`: **Theorem 2.13.1**, `L₂(P)` form, under the book's
  centred condition `∑ᵢ P(fᵢ − Pfᵢ)² < ∞` plus bounded means `Pfᵢ` (necessary for `L₂(P)`
  total boundedness), for any countable family, without measurability.
  `isDonskerL2_range_of_summable`: the uncentred special case `∑ᵢ P fᵢ² < ∞` (which forces
  `Pfᵢ → 0`). `isDonsker_range_of_summable`: the book's form for the book's predicate
  `IsDonsker` (no bound on the means), with pointwise finiteness as an explicit hypothesis.
* `ellipticalClass f`: the pointwise limits of `∑_{i<N} cᵢ fᵢ` with `∑ cᵢ² ≤ 1` (p. 324).
* `isDonskerL2_ellipticalClass_of_riesz`: **Theorem 2.13.2 in the library's general form**:
  orthogonality is replaced by a lower Riesz bound
  `∑_{i<N} aᵢ² P fᵢ² ≤ B P(∑_{i<N} aᵢ fᵢ)²`; `isDonskerL2_ellipticalClass` is the book's
  orthogonal case (`B = 1`, `integral_sq_sum_of_orthogonal`). `isDonsker_ellipticalClass_of_riesz`
  and `isDonsker_ellipticalClass`: the same for the book's predicate, under `∑ᵢ fᵢ(x)² < ∞`.
* Tools of independent use: `integral_empProc_sq_le`, `lintegral_ofReal_empProc_sq_le`
  (`E 𝔾ₙ(g)² ≤ P g²`); `memLp_and_eLpNorm_sub_partialSum_le`, `tendsto_eLpNorm_partialSum_sub`,
  `tendsto_sum_mul_empProc` (a pointwise convergent series `∑ aᵢ fᵢ` with `∑ aᵢ² < ∞`,
  `∑ P fᵢ² < ∞` converges in `L₂(P)`, with an explicit tail bound, and `𝔾ₙ` passes through it);
  `memLp_iSup_abs_of_summable`, `memLp_sqrt_tsum_sq` (`L₂` envelopes).
* Non-vacuity: `isDonsker_range_geometric` (`{rⁱ g}`, `|r| < 1`);
  `isDonsker_ellipticalClass_single` (the sequence `(g, 0, 0, …)`);
  `isDonsker_ellipticalClass_disjoint` (disjoint indicators `aᵢ 1_{Aᵢ}`, infinite-dimensional)
  and its instance `isDonsker_ellipticalClass_dyadic` on Lebesgue measure on `[0, 1]` with
  `Aᵢ = (2^{-i-1}, 2^{-i}]` and `aᵢ = (3/2)^{i/2}` (unbounded envelope).

## Deviations and conventions (the library's own)

* Both theorems are proved for `IsDonskerL2` and transferred to `IsDonsker` through the bridge
  `IsDonskerL2.isDonsker`, which needs measurable members and an integrable envelope.
* The hypotheses `fᵢ ∈ L₂(P)` (`h2`) are needed separately from `∑ᵢ P fᵢ² < ∞`: the Bochner
  integral of a non-integrable function is `0`, so the summability alone says nothing.
* Pointwise finiteness (part of the definition of a Donsker class, p. 130) is not implied by
  the book's hypotheses in either theorem. For 2.13.1 it is assumed (`hB`); counterexample:
  `fᵢ = i 1_{x₀}` with `{x₀}` measurable and `P{x₀} = 0`. For 2.13.2 it is replaced by
  `∑ᵢ fᵢ(x)² < ∞` for every `x` (`hpt`), which for the elliptical class is equivalent to
  pointwise finiteness: `|Ph| ≤ (∑ᵢ P fᵢ²)^{1/2}` for every member, and conversely the members
  with `cᵢ ∝ fᵢ(x)` for `i < N` give `sup_h |h(x)| ≥ (∑_{i<N} fᵢ(x)²)^{1/2}` (only the
  sufficiency is formalized). Counterexample to the book's statement: `fᵢ = i 1_{x₀}` as above
  is orthogonal with `∑ᵢ P fᵢ² = 0` but `∑ᵢ fᵢ(x₀)² = ∞`.
* Theorem 2.13.1: the book's proof uses the partition criterion Theorem 1.5.6 (not in the
  library); the proof here is direct (Chebyshev on the tail plus finitely many witness pairs).
* Theorem 2.13.2: the book bounds the head by Cauchy–Schwarz with weights `1/P fᵢ²`, undefined
  when `P fᵢ² = 0`; the library uses `P fᵢ² + δ²`. The book bounds `E sup` over pairs, which
  needs measurability of the supremum; here every pair is dominated by one measurable random
  variable not depending on the pair, and Markov's inequality is applied to it. The book's
  identification of the pointwise sum with the `L₂(P)` sum (stated without proof) is
  `memLp_and_eLpNorm_sub_partialSum_le` (Fatou's lemma). Series converge as partial sums, as
  in the book.

## See also

The `ℓ¹` series class `{∑ cᵢ fᵢ : ∑ |cᵢ| ≤ 1}` before Theorem 2.13.2 (p. 324):
`isDonsker_l1SeriesClass` in `EmpiricalProcess.Donsker.ConvexHullDonsker`.

## Not formalized

* The remarks after Theorem 2.13.2: the `bᵢ`-parametrized form with an orthonormal `ψᵢ` (it is
  the elliptical class of `bᵢ ψᵢ`), necessity of `∑ bᵢ² < ∞` (Dudley 1967b, cited), and the
  limit law of the series representation (the representation `‖𝔾ₙ‖²_𝓕 = ∑ bᵢ² 𝔾ₙ(ψᵢ)²` itself
  is in `EmpiricalProcess.Donsker.EllipticalSeries`); Examples 2.13.3–2.13.5 (Cramér–von Mises,
  Watson, Anderson–Darling: Fourier and Legendre expansions); Problems 2.13.1–2.13.2.
* §2.13.3, Theorem 2.13.6 (necessary conditions for classes of sets; the book cites Giné and
  Zinn (1984) and Talagrand (1988) without proof).
* §2.12 is not in this file: see `EmpiricalProcess.Donsker.Sequential`,
  `EmpiricalProcess.Donsker.SequentialConverse` (Theorem 2.12.1) and
  `EmpiricalProcess.Donsker.PartialSum` (Theorem 2.12.6).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Second moments of the empirical process -/

/-- `E 𝔾ₙ(g)² = Var_P(g) ≤ P g²` under `Pⁿ`. -/
theorem integral_empProc_sq_le {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) :
    ∫ y, empProc P g y ^ 2 ∂(Measure.pi fun _ : Fin n => P) ≤ ∫ x, g x ^ 2 ∂P := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set c := ∫ x, g x ∂P with hc
  have hY : ∀ _ : Fin n, MemLp (fun x => g x - c) 2 P := fun _ => hg.sub (memLp_const c)
  set S : (Fin n → 𝒳) → ℝ := ∑ i : Fin n, fun y => g (y i) - c with hS
  have hYi : ∀ i : Fin n, MemLp (fun y : Fin n → 𝒳 => g (y i) - c) 2 Pn := fun i =>
    (hY i).comp_measurePreserving (measurePreserving_eval (fun _ => P) i)
  have hSmem : MemLp S 2 Pn := memLp_finsetSum' _ fun i _ => hYi i
  have hT : (fun y => empProc P g y) = fun y => (Real.sqrt n)⁻¹ * S y := by
    funext y; simp [empProc, hS, Finset.sum_apply, hc]
  have hTmem : MemLp (fun y => empProc P g y) 2 Pn := by
    rw [hT]; exact hSmem.const_mul _
  have hgi : ∀ i : Fin n, ∫ y, g (y i) ∂Pn = c := fun i => by
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable), hmp.map_eq]
  have hmean : ∫ y, empProc P g y ∂Pn = 0 := by
    rw [hT, integral_const_mul]
    have : ∫ y, S y ∂Pn = 0 := by
      simp only [hS, Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hYi i).integrable one_le_two]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_sub ((hYi i).integrable one_le_two |>.add (integrable_const c) |>.congr
        (Eventually.of_forall fun y => by simp)) (integrable_const c), hgi i]
      simp
    rw [this, mul_zero]
  have hvarS : Var[S; Pn] = n * Var[g; P] := by
    have h1 := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ x => g x - c) hY
    rw [hS, h1]
    simp [variance_sub_const hg.aestronglyMeasurable c]
  have hvarT : Var[fun y => empProc P g y; Pn] ≤ ∫ x, g x ^ 2 ∂P := by
    rw [hT, variance_const_mul, hvarS]
    have hv : Var[g; P] ≤ ∫ x, g x ^ 2 ∂P := by
      simpa using variance_le_expectation_sq (μ := P) hg.aestronglyMeasurable
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact integral_nonneg fun x => sq_nonneg _
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [inv_pow, Real.sq_sqrt hn'.le, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      exact hv
  rw [variance_of_integral_eq_zero hTmem.aestronglyMeasurable.aemeasurable hmean] at hvarT
  exact hvarT

/-- `𝔾ₙ g ∈ L₂(Pⁿ)` for `g ∈ L₂(P)`. -/
theorem memLp_empProc_two {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) :
    MemLp (fun y => empProc P g y) 2 (Measure.pi fun _ : Fin n => P) := by
  set c := ∫ x, g x ∂P with hc
  have hYi : ∀ i : Fin n, MemLp (fun y : Fin n → 𝒳 => g (y i) - c) 2
      (Measure.pi fun _ : Fin n => P) := fun i =>
    (hg.sub (memLp_const c)).comp_measurePreserving (measurePreserving_eval (fun _ => P) i)
  have hT : (fun y => empProc P g y) =
      fun y => (Real.sqrt n)⁻¹ * (∑ i : Fin n, fun y : Fin n → 𝒳 => g (y i) - c) y := by
    funext y; simp [empProc, Finset.sum_apply, hc]
  rw [hT]
  exact (memLp_finsetSum' _ fun i _ => hYi i).const_mul _

/-- `E ofReal(𝔾ₙ(g)²) ≤ ofReal(P g²)` under `Pⁿ`. -/
theorem lintegral_ofReal_empProc_sq_le {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (empProc P g y ^ 2) ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (∫ x, g x ^ 2 ∂P) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_empProc_two hg n).integrable_sq
    (Eventually.of_forall fun y => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_empProc_sq_le hg n)

omit [IsProbabilityMeasure P] in
/-- `‖g‖_{P,2} = √(P g²)` for `g ∈ L₂(P)`. -/
theorem eLpNorm_two_eq_ofReal_sqrt {g : 𝒳 → ℝ} (hg : MemLp g 2 P) :
    eLpNorm g 2 P = ENNReal.ofReal √(∫ x, g x ^ 2 ∂P) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have heq : ∫ x, ‖g x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, g x ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

omit [IsProbabilityMeasure P] in
/-- `‖g‖_{P,2} < δ` when `P g² < δ²`. -/
theorem eLpNorm_lt_of_integral_sq_lt {g : 𝒳 → ℝ} (hg : MemLp g 2 P) {δ : ℝ} (hδ : 0 < δ)
    (hlt : ∫ x, g x ^ 2 ∂P < δ ^ 2) : eLpNorm g 2 P < ENNReal.ofReal δ := by
  rw [eLpNorm_two_eq_ofReal_sqrt hg, ENNReal.ofReal_lt_ofReal_iff hδ]
  exact (Real.sqrt_lt' hδ).2 hlt

/-! ### Theorem 2.13.1: Donsker sequences -/

/-- **Theorem 2.13.1** (p. 323), `L₂(P)` form, for a countable family: if `fᵢ ∈ L₂(P)` and
`∑ᵢ P fᵢ² < ∞`, then `{fᵢ}` satisfies `IsDonskerL2`. The book's proof partitions `{fᵢ}` into
`m` singletons and a tail and applies Theorem 1.5.6; the proof here is the library's own and
direct: the tail is controlled by Chebyshev's inequality and a union bound, the finitely many
head pairs (and one tail witness per head element) by Chebyshev's inequality. No measurability
is needed. -/
theorem isDonskerL2_range_of_summable {ι : Type*} [Countable ι] {f : ι → 𝒳 → ℝ}
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) :
    IsDonskerL2 P (range f) := by
  classical
  have hint : ∀ i, Integrable (f i) P := fun i => (h2 i).integrable one_le_two
  have hsq0 : ∀ i, 0 ≤ ∫ x, f i x ^ 2 ∂P := fun i => integral_nonneg fun x => sq_nonneg _
  refine ⟨?_, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact h2 i
  · -- nets: finitely many `fᵢ` have `P fᵢ² ≥ (ε/2)²`
    have hr : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
    have hfin : {i | ¬ (∫ x, f i x ^ 2 ∂P < (ε / 2) ^ 2)}.Finite :=
      Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hr))
    set H := hfin.toFinset with hH
    have hsmall : ∀ i, i ∉ H → eLpNorm (f i - 0) 2 P < ENNReal.ofReal (ε / 2) := by
      intro i hi
      rw [sub_zero]
      refine eLpNorm_lt_of_integral_sq_lt (h2 i) (half_pos hε) ?_
      by_contra h
      exact hi (hfin.mem_toFinset.2 h)
    by_cases hT : ∃ j, j ∉ H
    · obtain ⟨j, hj⟩ := hT
      refine ⟨(insert j H).image f, ?_, ?_⟩
      · rw [Finset.coe_image]; exact image_subset_range _ _
      · rintro _ ⟨i, rfl⟩
        by_cases hi : i ∈ H
        · refine ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi), ?_⟩
          rw [sub_self, eLpNorm_zero]; exact ENNReal.ofReal_pos.2 hε
        · exact ⟨f j, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
            eLpNorm_sub_lt_of_half hε (hsmall i hi) (hsmall j hj)⟩
    · push Not at hT
      refine ⟨H.image f, ?_, ?_⟩
      · rw [Finset.coe_image]; exact image_subset_range _ _
      · rintro _ ⟨i, rfl⟩
        refine ⟨f i, Finset.mem_image_of_mem _ (hT i), ?_⟩
        rw [sub_self, eLpNorm_zero]; exact ENNReal.ofReal_pos.2 hε
  -- asymptotic equicontinuity
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨r, -, hrpos, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hrpos
  have hx4 : 0 < x / 4 := by positivity
  have hx2 : 0 < x / 2 := by positivity
  set u : ι → ℝ := fun i => (∫ z, f i z ^ 2 ∂P) / (x / 4) ^ 2 with hu
  have hus : Summable u := hs.div_const _
  have hu0 : ∀ i, 0 ≤ u i := fun i => div_nonneg (hsq0 i) (sq_nonneg _)
  obtain ⟨s0, hs0⟩ := ((tendsto_tsum_compl_atTop_zero u).eventually
    (gt_mem_nhds (half_pos hr0))).exists
  set M : ℕ := s0.card * s0.card + s0.card with hM
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  set δ := x / 2 * √(r / 2 / (M + 1)) with hδdef
  have hδ : 0 < δ := mul_pos hx2 (Real.sqrt_pos.2 (by positivity))
  -- tail witnesses
  let w : ι → ι := fun j =>
    if h : ∃ i, i ∉ s0 ∧ eLpNorm (f i - f j) 2 P < ENNReal.ofReal δ then h.choose else j
  have hw : ∀ j, (∃ i, i ∉ s0 ∧ eLpNorm (f i - f j) 2 P < ENNReal.ofReal δ) →
      w j ∉ s0 ∧ eLpNorm (f (w j) - f j) 2 P < ENNReal.ofReal δ := fun j h => by
    simp only [w, h, ↓reduceDIte]; exact h.choose_spec
  set W : Finset ((𝒳 → ℝ) × (𝒳 → ℝ)) :=
    (((s0 ×ˢ s0).image fun p => (f p.1, f p.2)) ∪ s0.image fun j => (f (w j), f j)).filter
      fun p => eLpNorm (p.1 - p.2) 2 P < ENNReal.ofReal δ with hW
  have hWmem : ∀ p ∈ W, MemLp (p.1 - p.2) 2 P ∧ eLpNorm (p.1 - p.2) 2 P < ENNReal.ofReal δ := by
    intro p hp
    obtain ⟨hp, hpδ⟩ := Finset.mem_filter.1 hp
    refine ⟨?_, hpδ⟩
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp; exact (h2 _).sub (h2 _)
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp; exact (h2 _).sub (h2 _)
  have hWcard : (W.card : ℝ) ≤ M := by
    have h1 : W.card ≤ M := by
      refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
      rw [hM, ← Finset.card_product]
      exact add_le_add Finset.card_image_le Finset.card_image_le
    exact_mod_cast h1
  refine ⟨δ, hδ, Eventually.of_forall fun n => ?_⟩
  set G : ι → (ℕ → 𝒳) → ℝ := fun i ω => empProc P (f i) (fun k : Fin n => canonSample k ω)
    with hG
  set Et := ⋃ i : {i // i ∉ s0}, {ω : ℕ → 𝒳 | x / 4 ≤ |G i ω|} with hEt
  set Eh := ⋃ p ∈ W, {ω : ℕ → 𝒳 |
    x / 2 ≤ |empProc P (p.1 - p.2) (fun k : Fin n => canonSample k ω)|} with hEh
  have hEt_le : canonLaw P Et ≤ ENNReal.ofReal (r / 2) := by
    refine (measure_iUnion_le _).trans ?_
    calc ∑' i : {i // i ∉ s0}, canonLaw P {ω : ℕ → 𝒳 | x / 4 ≤ |G i ω|}
        ≤ ∑' i : {i // i ∉ s0}, ENNReal.ofReal (u i) :=
          ENNReal.tsum_le_tsum fun i => measure_le_abs_empProc_canonSample_le (h2 i) hx4 n
      _ = ENNReal.ofReal (∑' i : {i // i ∉ s0}, u i) :=
          (ENNReal.ofReal_tsum_of_nonneg (f := fun i : {i // i ∉ s0} => u i)
            (fun i => hu0 i) (hus.subtype _)).symm
      _ ≤ ENNReal.ofReal (r / 2) := ENNReal.ofReal_le_ofReal hs0.le
  have hEh_le : canonLaw P Eh ≤ ENNReal.ofReal (r / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ p ∈ W, canonLaw P {ω : ℕ → 𝒳 |
        x / 2 ≤ |empProc P (p.1 - p.2) (fun k : Fin n => canonSample k ω)|} ≤
        ENNReal.ofReal (r / 2 / (M + 1)) := by
      intro p hp
      obtain ⟨hm, hpδ⟩ := hWmem p hp
      refine (measure_le_abs_empProc_canonSample_le hm hx2 n).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hsq := integral_sq_lt_of_eLpNorm_lt hm hδ hpδ
      rw [div_le_iff₀ (by positivity)]
      calc ∫ z, (p.1 - p.2) z ^ 2 ∂P ≤ δ ^ 2 := hsq.le
        _ = r / 2 / (M + 1) * (x / 2) ^ 2 := by
            rw [hδdef, mul_pow, Real.sq_sqrt (by positivity)]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hM1]
    nlinarith
  have hGsub : ∀ i j ω, empProc P (f i - f j) (fun k : Fin n => canonSample k ω) =
      G i ω - G j ω := fun i j ω => empProc_sub (hint i) (hint j) _
  -- the cross case: `i` in the tail, `j` in the head
  have hcross : ∀ ω i j, i ∉ s0 → j ∈ s0 → eLpNorm (f i - f j) 2 P < ENNReal.ofReal δ →
      x < |G i ω - G j ω| → ω ∈ Et ∪ Eh := by
    intro ω i j hi hj hij hlt
    obtain ⟨hwj, hwδ⟩ := hw j ⟨i, hi, hij⟩
    by_cases hh : x / 2 ≤ |G (w j) ω - G j ω|
    · refine Or.inr (mem_iUnion₂.2 ⟨(f (w j), f j), ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hj), hwδ⟩
      · show x / 2 ≤ |empProc P (f (w j) - f j) _|
        rw [hGsub]; exact hh
    · push Not at hh
      have h3 := abs_sub_le (G i ω) (G (w j) ω) (G j ω)
      by_cases h4 : x / 4 ≤ |G i ω|
      · exact Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, h4⟩)
      · push Not at h4
        refine Or.inl (mem_iUnion.2 ⟨⟨w j, hwj⟩, show x / 4 ≤ |G (w j) ω| from ?_⟩)
        have h5 := abs_sub (G i ω) (G (w j) ω)
        linarith
  have hinc : {ω : ℕ → 𝒳 | ∃ f' ∈ range f, ∃ g' ∈ range f,
      eLpNorm (f' - g') 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f' - g') (fun k : Fin n => canonSample k ω)|} ⊆ Et ∪ Eh := by
    rintro ω ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, hlt⟩
    rw [hGsub] at hlt
    by_cases hi : i ∈ s0 <;> by_cases hj : j ∈ s0
    · refine Or.inr (mem_iUnion₂.2 ⟨(f i, f j), ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩), hij⟩
      · show x / 2 ≤ |empProc P (f i - f j) _|
        rw [hGsub]; linarith
    · rw [eLpNorm_sub_comm] at hij
      rw [abs_sub_comm] at hlt
      exact hcross ω j i hj hi hij hlt
    · exact hcross ω i j hi hj hij hlt
    · have h5 := abs_sub (G i ω) (G j ω)
      by_cases h4 : x / 4 ≤ |G i ω|
      · exact Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, h4⟩)
      · push Not at h4
        exact Or.inl (mem_iUnion.2 ⟨⟨j, hj⟩, show x / 4 ≤ |G j ω| by linarith⟩)
  refine (measure_mono hinc).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hEt_le hEh_le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact hr.le

/-- `‖c‖_{P,2} = |c|` for a constant under a probability measure. -/
theorem eLpNorm_two_const_of_prob (c : ℝ) :
    eLpNorm (fun _ : 𝒳 => c) 2 P = ENNReal.ofReal |c| := by
  rw [eLpNorm_two_eq_ofReal_sqrt (memLp_const c)]
  simp [Real.sqrt_sq_eq_abs]

/-- Centring does not increase the `L₂(P)` norm: `‖u − Pu‖_{P,2} ≤ ‖u‖_{P,2}`. -/
theorem eLpNorm_sub_integral_le {u : 𝒳 → ℝ} (hu : MemLp u 2 P) :
    eLpNorm (fun x => u x - ∫ z, u z ∂P) 2 P ≤ eLpNorm u 2 P := by
  rw [eLpNorm_two_eq_ofReal_sqrt
    (show MemLp (fun x => u x - ∫ z, u z ∂P) 2 P from hu.sub (memLp_const _)),
    eLpNorm_two_eq_ofReal_sqrt hu]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have h1 := variance_le_expectation_sq (μ := P) hu.aestronglyMeasurable
  rw [variance_eq_integral hu.aestronglyMeasurable.aemeasurable] at h1
  simpa using h1

/-- **Theorem 2.13.1** (p. 323), `L₂(P)` form, under the book's centred condition: if
`fᵢ ∈ L₂(P)`, `∑ᵢ P(fᵢ − Pfᵢ)² < ∞` and the means `Pfᵢ` are bounded, then `{fᵢ}` satisfies
`IsDonskerL2`. Bounded means are necessary for the `L₂(P)` total boundedness in `IsDonskerL2`
(they are not needed for the book's predicate; see `isDonsker_range_of_summable`). The
proof applies `isDonskerL2_range_of_summable` to `gᵢ = fᵢ − Pfᵢ`: `𝔾ₙ(fᵢ − fⱼ) = 𝔾ₙ(gᵢ − gⱼ)`
and `‖gᵢ − gⱼ‖_{P,2} ≤ ‖fᵢ − fⱼ‖_{P,2}`; nets come from a net for `{gᵢ}` and a finite net
of the means. -/
theorem isDonskerL2_range_of_summable_centred {ι : Type*} [Countable ι] {f : ι → 𝒳 → ℝ}
    (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, (f i x - ∫ z, f i z ∂P) ^ 2 ∂P)
    (hmean : BddAbove (range fun i => |∫ x, f i x ∂P|)) :
    IsDonskerL2 P (range f) := by
  classical
  set m : ι → ℝ := fun i => ∫ x, f i x ∂P with hm
  set g : ι → 𝒳 → ℝ := fun i x => f i x - m i with hg
  have hg2 : ∀ i, MemLp (g i) 2 P := fun i => (h2 i).sub (memLp_const _)
  have hint : ∀ i, Integrable (f i) P := fun i => (h2 i).integrable one_le_two
  obtain ⟨-, hnetg, haecg⟩ := isDonskerL2_range_of_summable hg2 hs
  -- `gᵢ − gⱼ` is the centring of `fᵢ − fⱼ`
  have hgsub : ∀ i j, g i - g j = fun x => (f i - f j) x - ∫ z, (f i - f j) z ∂P := by
    intro i j; funext x
    simp only [hg, hm, Pi.sub_apply, integral_sub (hint i) (hint j)]; ring
  have hgnorm : ∀ i j, eLpNorm (g i - g j) 2 P ≤ eLpNorm (f i - f j) 2 P := fun i j => by
    rw [hgsub]; exact eLpNorm_sub_integral_le ((h2 i).sub (h2 j))
  have hGsub : ∀ i j {n : ℕ} (y : Fin n → 𝒳),
      empProc P (g i - g j) y = empProc P (f i - f j) y := by
    intro i j n y
    rw [hgsub]
    simp only [empProc, integral_sub ((hint i).sub (hint j)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨fun _ ⟨i, hi⟩ => hi ▸ h2 i, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · -- nets
    obtain ⟨Mb, hMb⟩ := hmean
    have hMb' : ∀ i, m i ∈ Icc (-Mb) Mb := fun i =>
      abs_le.1 (hMb ⟨i, rfl⟩)
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨t, htsub, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded
      ((isCompact_Icc (a := -Mb) (b := Mb)).totallyBounded.subset
        (show range m ⊆ Icc (-Mb) Mb by rintro _ ⟨i, rfl⟩; exact hMb' i)) (ε / 4) hε4
    obtain ⟨S, hSsub, hSnet⟩ := hnetg (ε / 4) hε4
    have hsel : ∀ i, ∃ s ∈ S, eLpNorm (g i - s) 2 P < ENNReal.ofReal (ε / 4) :=
      fun i => hSnet (g i) ⟨i, rfl⟩
    have htsel : ∀ i, ∃ τ ∈ t, dist (m i) τ < ε / 4 := fun i => by
      obtain ⟨τ, hτ, hd⟩ := mem_iUnion₂.1 (htcov ⟨i, rfl⟩)
      exact ⟨τ, hτ, Metric.mem_ball.1 hd⟩
    choose sel hselS hseld using hsel
    choose tsel htselt htseld using htsel
    set key : ι → (𝒳 → ℝ) × ℝ := fun i => (sel i, tsel i) with hkey
    have hkfin : (range key).Finite :=
      ((S.finite_toSet).prod htfin).subset (by
        rintro _ ⟨i, rfl⟩; exact ⟨hselS i, htselt i⟩)
    let φ : (𝒳 → ℝ) × ℝ → 𝒳 → ℝ := fun κ =>
      if h : ∃ i, key i = κ then f h.choose else 0
    refine ⟨hkfin.toFinset.image φ, ?_, ?_⟩
    · intro u hu
      rw [Finset.coe_image] at hu
      obtain ⟨κ, hκ, rfl⟩ := hu
      have hκ' : ∃ i, key i = κ := hkfin.mem_toFinset.1 hκ
      simp only [φ, hκ', ↓reduceDIte]
      exact ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hex : ∃ j, key j = key i := ⟨i, rfl⟩
      set j := hex.choose with hj
      have hjk : key j = key i := hex.choose_spec
      refine ⟨f j, Finset.mem_image.2 ⟨key i, hkfin.mem_toFinset.2 ⟨i, rfl⟩, by
        simp only [φ, hex, ↓reduceDIte]; try rfl⟩, ?_⟩
      have hsj : sel j = sel i := congrArg Prod.fst hjk
      have htj : tsel j = tsel i := congrArg Prod.snd hjk
      have hgij : eLpNorm (g i - g j) 2 P < ENNReal.ofReal (ε / 2) := by
        have h1 := hseld i
        have h2' := hseld j
        rw [hsj] at h2'
        have e : ε / 2 / 2 = ε / 4 := by ring
        exact eLpNorm_sub_lt_of_half (a := g i) (b := sel i) (c := g j) (half_pos hε)
          (by rw [e]; exact h1) (by rw [e]; exact h2')
      have hmij : |m i - m j| < ε / 2 := by
        have h1 := htseld i
        have h2' := htseld j
        rw [htj] at h2'
        rw [Real.dist_eq] at h1 h2'
        have := abs_sub_le (m i) (tsel i) (m j)
        rw [abs_sub_comm (tsel i) (m j)] at this
        linarith
      have hsplit : f i - f j = (g i - g j) + fun _ => m i - m j := by
        funext x; simp only [hg, Pi.add_apply, Pi.sub_apply]; ring
      rw [hsplit]
      calc eLpNorm ((g i - g j) + fun _ => m i - m j) 2 P
          ≤ eLpNorm (g i - g j) 2 P + eLpNorm (fun _ : 𝒳 => m i - m j) 2 P :=
            eLpNorm_add_le one_le_two
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            rw [eLpNorm_two_const_of_prob]
            exact ENNReal.add_lt_add hgij ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hmij)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · -- equicontinuity, transferred from `{gᵢ}`
    obtain ⟨δ, hδ, hev⟩ := haecg x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
    rintro ω ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, hlt⟩
    exact ⟨g i, ⟨i, rfl⟩, g j, ⟨j, rfl⟩, (hgnorm i j).trans_lt hij, by rwa [hGsub]⟩

omit [IsProbabilityMeasure P] in
/-- **Envelope of a square-summable family** (the library's): if `∑ᵢ P gᵢ² < ∞` for a
countable family of measurable functions with `supᵢ |gᵢ(x)| < ∞` for every `x`, the envelope
`G = supᵢ |gᵢ|` is measurable and in `L₂(P)`, since `G² ≤ ∑ᵢ gᵢ²`. -/
theorem memLp_iSup_abs_of_summable {ι : Type*} [Countable ι] [Nonempty ι] {g : ι → 𝒳 → ℝ}
    (hm : ∀ i, Measurable (g i)) (h2 : ∀ i, MemLp (g i) 2 P)
    (hs : Summable fun i => ∫ x, g i x ^ 2 ∂P)
    (hbdd : ∀ x, BddAbove (range fun i => |g i x|)) :
    Measurable (fun x => ⨆ i, |g i x|) ∧ MemLp (fun x => ⨆ i, |g i x|) 2 P := by
  set G := fun x => ⨆ i, |g i x| with hGdef
  have hGm : Measurable G := Measurable.iSup fun i => continuous_abs.measurable.comp (hm i)
  refine ⟨hGm, (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2
    ⟨(hGm.pow_const 2).aestronglyMeasurable, ?_⟩⟩
  refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).2 ?_
  have hpt : ∀ x, ENNReal.ofReal (G x ^ 2) ≤ ∑' i, ENNReal.ofReal (g i x ^ 2) := by
    intro x
    by_cases ht : ∑' i, ENNReal.ofReal (g i x ^ 2) = ⊤
    · rw [ht]; exact le_top
    set S := (∑' i, ENNReal.ofReal (g i x ^ 2)).toReal
    have hle : ∀ i, |g i x| ≤ √S := fun i => Real.abs_le_sqrt
      ((ENNReal.ofReal_le_iff_le_toReal ht).1
        (ENNReal.le_tsum (f := fun i => ENNReal.ofReal (g i x ^ 2)) i))
    have hG0 : 0 ≤ G x :=
      (abs_nonneg (g (Classical.arbitrary ι) x)).trans (le_ciSup (hbdd x) _)
    have hGS : G x ≤ √S := ciSup_le hle
    rw [← ENNReal.ofReal_toReal ht]
    refine ENNReal.ofReal_le_ofReal ?_
    calc G x ^ 2 ≤ √S ^ 2 := pow_le_pow_left₀ hG0 hGS 2
      _ = S := Real.sq_sqrt ENNReal.toReal_nonneg
  calc ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂P ≤ ∫⁻ x, ∑' i, ENNReal.ofReal (g i x ^ 2) ∂P :=
        lintegral_mono hpt
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (g i x ^ 2) ∂P :=
        lintegral_tsum fun i =>
          (ENNReal.measurable_ofReal.comp ((hm i).pow_const 2)).aemeasurable
    _ = ∑' i, ENNReal.ofReal (∫ x, g i x ^ 2 ∂P) := by
        congr 1; funext i
        exact (ofReal_integral_eq_lintegral_ofReal (h2 i).integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∑' i, ∫ x, g i x ^ 2 ∂P) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x => sq_nonneg _) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Theorem 2.13.1** (p. 323), for the book's predicate `IsDonsker`: a countable family of
square-integrable measurable functions with `∑ᵢ P(fᵢ − Pfᵢ)² < ∞` is `P`-Donsker.

Deviation (an omission in the book's statement): the definition of a Donsker class (p. 130)
requires `supᵢ |fᵢ(x) − Pfᵢ| < ∞` for every `x`, which does not follow from the summability
(take `fᵢ = i 1_{x₀}` with `{x₀}` measurable and `P{x₀} = 0`); it is the hypothesis `hB`.
The proof applies `isDonskerL2_range_of_summable` to the centred family `gᵢ = fᵢ − Pfᵢ`, the bridge
`IsDonskerL2.isDonsker` with the `L₂(P)` envelope `supᵢ |gᵢ|`
(`memLp_iSup_abs_of_summable`), and the bounded linear image `fᵢ = Pfᵢ + gᵢ`
(`IsDonsker.linearImage`). -/
theorem isDonsker_range_of_summable {ι : Type*} [Countable ι] [Nonempty ι] {f : ι → 𝒳 → ℝ}
    (hm : ∀ i, Measurable (f i)) (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, (f i x - ∫ z, f i z ∂P) ^ 2 ∂P)
    (hB : IsPointwiseCentredBounded P (range f)) : IsDonsker P (range f) := by
  classical
  set g : ι → 𝒳 → ℝ := fun i x => f i x - ∫ z, f i z ∂P with hg
  have hgm : ∀ i, Measurable (g i) := fun i => (hm i).sub_const _
  have hg2 : ∀ i, MemLp (g i) 2 P := fun i => (h2 i).sub (memLp_const _)
  have hD : IsDonskerL2 P (range g) := isDonskerL2_range_of_summable hg2 hs
  have hbdd : ∀ x, BddAbove (range fun i => |g i x|) := by
    intro x
    obtain ⟨b, hb⟩ := hB x
    exact ⟨b, by rintro _ ⟨i, rfl⟩; exact hb ⟨⟨f i, mem_range_self i⟩, rfl⟩⟩
  obtain ⟨-, hG2⟩ := memLp_iSup_abs_of_summable hgm hg2 hs hbdd
  have hDg : IsDonsker P (range g) := by
    have : Nonempty (range g) := ⟨⟨g (Classical.arbitrary ι), mem_range_self _⟩⟩
    refine hD.isDonsker ?_ (hG2.integrable one_le_two) ?_
    · rintro _ ⟨i, rfl⟩; exact hgm i
    · rintro _ ⟨i, rfl⟩ z; exact le_ciSup (hbdd z) i
  have hpick : ∀ c : range f, ∃ i, f i = c := fun c => c.2
  choose idx hidx using hpick
  refine hDg.linearImage (k := 1) (fun _ _ => 1) (fun c _ => ⟨g (idx c), mem_range_self _⟩)
    (fun c => ∫ z, f (idx c) z ∂P) (M := 1) (fun _ _ => by simp)
    (fun c _ => (hg2 _).integrable one_le_two) ?_
  intro c x
  conv_lhs => rw [← hidx c]
  simp only [Fin.sum_univ_one, one_mul, hg]
  ring

/-! ### Theorem 2.13.2: elliptical classes -/

/-- **The elliptical class** of a sequence `fᵢ` (§2.13.2, p. 324): all pointwise limits `h` of
partial sums `∑_{i<N} cᵢ fᵢ` with `∑ᵢ cᵢ² ≤ 1`. As in the book, convergence of the series is
ordinary (partial sums), not absolute. -/
def ellipticalClass (f : ℕ → 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  {h | ∃ c : ℕ → ℝ, Summable (fun i => c i ^ 2) ∧ ∑' i, c i ^ 2 ≤ 1 ∧
    ∀ x, Tendsto (fun N => ∑ i ∈ Finset.range N, c i * f i x) atTop (𝓝 (h x))}

omit [IsProbabilityMeasure P] in
/-- `‖∑ᵢ aᵢ fᵢ‖_{P,2} ≤ ∑ᵢ |aᵢ| ‖fᵢ‖_{P,2}` for a finite linear combination. -/
theorem eLpNorm_sum_mul_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {f : ι → 𝒳 → ℝ}
    (h2 : ∀ i ∈ s, MemLp (f i) 2 P) :
    eLpNorm (fun x => ∑ i ∈ s, a i * f i x) 2 P ≤
      ENNReal.ofReal (∑ i ∈ s, |a i| * √(∫ x, f i x ^ 2 ∂P)) := by
  have heq : (fun x => ∑ i ∈ s, a i * f i x) = ∑ i ∈ s, a i • f i := by
    funext x; simp [Finset.sum_apply]
  rw [heq]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [eLpNorm_const_smul, eLpNorm_two_eq_ofReal_sqrt (h2 i hi), Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (abs_nonneg _)]

/-- Cauchy–Schwarz: `∑ |aᵢ| √bᵢ ≤ √(∑ aᵢ²) √(∑ bᵢ)` for `bᵢ ≥ 0`. -/
theorem sum_abs_mul_sqrt_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, |a i| * √(b i) ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |a i|) (fun i => √(b i))
  simpa [sq_abs, Real.sq_sqrt (hb _)] using this

omit [IsProbabilityMeasure P] in
/-- Partial sums of `L₂(P)` functions are in `L₂(P)`. -/
theorem memLp_partialSum {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P) (a : ℕ → ℝ) (N : ℕ) :
    MemLp (fun x => ∑ i ∈ Finset.range N, a i * f i x) 2 P := by
  have heq : (fun x => ∑ i ∈ Finset.range N, a i * f i x) = ∑ i ∈ Finset.range N, a i • f i := by
    funext x; simp [Finset.sum_apply]
  rw [heq]
  exact memLp_finsetSum' _ fun i _ => (h2 i).const_smul (a i)

omit [IsProbabilityMeasure P] in
/-- **Series in `L₂(P)`** (the library's; first step of the proof of Theorem 2.13.2, p. 324): if
`∑ᵢ P fᵢ² < ∞`, `∑ᵢ aᵢ² < ∞` and the partial sums `∑_{i<N} aᵢ fᵢ` converge pointwise to `u`,
then `u ∈ L₂(P)` and `‖u − ∑_{i<M} aᵢ fᵢ‖_{P,2} ≤ (∑ᵢ aᵢ²)^{1/2} (∑_{i≥M} P fᵢ²)^{1/2}`. No
orthogonality is used: the bound is Fatou's lemma, the triangle inequality and Cauchy–Schwarz. -/
theorem memLp_and_eLpNorm_sub_partialSum_le {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) {a : ℕ → ℝ} (ha : Summable fun i => a i ^ 2)
    {u : 𝒳 → ℝ}
    (hu : ∀ x, Tendsto (fun N => ∑ i ∈ Finset.range N, a i * f i x) atTop (𝓝 (u x))) :
    MemLp u 2 P ∧ ∀ M, eLpNorm (u - fun x => ∑ i ∈ Finset.range M, a i * f i x) 2 P ≤
      ENNReal.ofReal (√(∑' i, a i ^ 2) * √(∑' k, ∫ x, f (k + M) x ^ 2 ∂P)) := by
  set s : ℕ → 𝒳 → ℝ := fun N x => ∑ i ∈ Finset.range N, a i * f i x with hsdef
  have hsm : ∀ N, MemLp (s N) 2 P := memLp_partialSum h2 a
  have hσ0 : ∀ i, 0 ≤ ∫ x, f i x ^ 2 ∂P := fun i => integral_nonneg fun x => sq_nonneg _
  have hua : AEStronglyMeasurable u P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => (hsm N).aestronglyMeasurable) (Eventually.of_forall hu)
  have hbound : ∀ M, eLpNorm (u - s M) 2 P ≤
      ENNReal.ofReal (√(∑' i, a i ^ 2) * √(∑' k, ∫ x, f (k + M) x ^ 2 ∂P)) := by
    intro M
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun N => s N - s M)
      (fun N => ((hsm N).sub (hsm M)).aestronglyMeasurable) (u - s M)
      (hua.sub (hsm M).aestronglyMeasurable)
      (Eventually.of_forall fun x => (hu x).sub_const _)).trans ?_
    refine liminf_le_of_frequently_le' ((eventually_ge_atTop M).mono fun N hN => ?_).frequently
    have heq : s N - s M = fun x => ∑ i ∈ Finset.Ico M N, a i * f i x := by
      funext x
      simp only [hsdef, Pi.sub_apply]
      rw [← Finset.sum_range_add_sum_Ico _ hN]
      ring
    rw [heq]
    refine (eLpNorm_sum_mul_le _ a fun i _ => h2 i).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (sum_abs_mul_sqrt_le _ a _ hσ0).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · exact ha.sum_le_tsum _ (fun i _ => sq_nonneg _)
    · rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [add_comm M]
      exact ((summable_nat_add_iff M).2 hs).sum_le_tsum _ (fun i _ => hσ0 _)
  have h0 : u - s 0 = u := by funext x; simp [hsdef]
  have hlt : eLpNorm u 2 P < ⊤ := by
    have := hbound 0
    rw [h0] at this
    exact this.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp u 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt
  exact ⟨hmem, hbound⟩

omit [IsProbabilityMeasure P] in
/-- The partial sums converge to `u` in `L₂(P)` (under the hypotheses of
`memLp_and_eLpNorm_sub_partialSum_le`). -/
theorem tendsto_eLpNorm_partialSum_sub {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) {a : ℕ → ℝ} (ha : Summable fun i => a i ^ 2)
    {u : 𝒳 → ℝ}
    (hu : ∀ x, Tendsto (fun N => ∑ i ∈ Finset.range N, a i * f i x) atTop (𝓝 (u x))) :
    Tendsto (fun N => eLpNorm ((fun x => ∑ i ∈ Finset.range N, a i * f i x) - u) 2 P) atTop
      (𝓝 0) := by
  have hb := (memLp_and_eLpNorm_sub_partialSum_le h2 hs ha hu).2
  have hlim : Tendsto (fun M => ENNReal.ofReal (√(∑' i, a i ^ 2) *
      √(∑' k, ∫ x, f (k + M) x ^ 2 ∂P))) atTop (𝓝 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_sum_nat_add fun i => ∫ x, f i x ^ 2 ∂P)).const_mul √(∑' i, a i ^ 2)
    rw [Real.sqrt_zero, mul_zero] at h1
    have h2' := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [ENNReal.ofReal_zero] at h2'
    exact h2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun M => ?_
  rw [eLpNorm_sub_comm]
  exact hb M

/-- **The empirical process of a series** (the library's): under the hypotheses of
`memLp_and_eLpNorm_sub_partialSum_le`, `𝔾ₙ u = limₙ ∑_{i<N} aᵢ 𝔾ₙ fᵢ` at every sample. -/
theorem tendsto_sum_mul_empProc {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) {a : ℕ → ℝ} (ha : Summable fun i => a i ^ 2)
    {u : 𝒳 → ℝ}
    (hu : ∀ x, Tendsto (fun N => ∑ i ∈ Finset.range N, a i * f i x) atTop (𝓝 (u x)))
    {n : ℕ} (y : Fin n → 𝒳) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, a i * empProc P (f i) y) atTop
      (𝓝 (empProc P u y)) := by
  have hu2 := (memLp_and_eLpNorm_sub_partialSum_le h2 hs ha hu).1
  have hL := tendsto_eLpNorm_partialSum_sub h2 hs ha hu
  have heq : ∀ N, ∑ i ∈ Finset.range N, a i * empProc P (f i) y =
      empProc P (fun x => ∑ i ∈ Finset.range N, a i * f i x) y := by
    intro N
    have : (fun x => ∑ i ∈ Finset.range N, a i * f i x) =
        ∑ i ∈ Finset.range N, (fun x => a i * f i x) := by
      funext x; simp [Finset.sum_apply]
    rw [this, empProc_finset_sum P _ (fun i _ => ((h2 i).integrable one_le_two).const_mul (a i))]
    exact Finset.sum_congr rfl fun i _ => (empProc_const_mul (a i) (f i) y).symm
  simp_rw [heq]
  unfold empProc
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => (hu (y j)).sub ?_)
  exact tendsto_integral_of_eLpNorm_two (memLp_partialSum h2 a) hu2 hL

omit [IsProbabilityMeasure P] in
/-- **Orthogonality gives the Riesz identity**: if `P fᵢ fⱼ = 0` for `i ≠ j`, then
`P(∑ᵢ aᵢ fᵢ)² = ∑ᵢ aᵢ² P fᵢ²` for finite sums. -/
theorem integral_sq_sum_of_orthogonal {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {f : ι → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (horth : ∀ i j, i ≠ j → ∫ x, f i x * f j x ∂P = 0) :
    ∫ x, (∑ i ∈ s, a i * f i x) ^ 2 ∂P = ∑ i ∈ s, a i ^ 2 * ∫ x, f i x ^ 2 ∂P := by
  classical
  have hint : ∀ i j, Integrable (fun x => f i x * f j x) P := fun i j =>
    (h2 i).integrable_mul (h2 j)
  have hexp : ∀ x, (∑ i ∈ s, a i * f i x) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * (f i x * f j x) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [horth i j (Ne.symm hji), mul_zero])
    (fun h => absurd hi h)]
  have : ∫ x, f i x * f i x ∂P = ∫ x, f i x ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  rw [this]
  ring

/-- **Theorem 2.13.2** (p. 324), the library's general form, `L₂(P)` version: let `fᵢ` be
measurable with `∑ᵢ P fᵢ² < ∞`, and let `{fᵢ}` satisfy the lower Riesz bound
`∑_{i<N} aᵢ² P fᵢ² ≤ B P(∑_{i<N} aᵢ fᵢ)²` for all coefficients and `N`. Then the elliptical
class satisfies `IsDonskerL2`. Orthogonality (`P fᵢ fⱼ = 0`, the book's hypothesis) gives
`B = 1` (`integral_sq_sum_of_orthogonal`); see `isDonskerL2_ellipticalClass`.

The proof follows the book's. Total boundedness: the tail `∑_{i≥M} cᵢ fᵢ` is uniformly small
(`memLp_and_eLpNorm_sub_partialSum_le`) and the head ranges over a compact set of `ℝ^M`. The
modulus: for `a = c − d`, `bᵢ = 𝔾ₙ fᵢ`, and the library's weights `wᵢ = P fᵢ² + δ²` (the book
divides by `P fᵢ²`, which may vanish),
`|∑ aᵢ bᵢ|² ≤ 2 (∑_{i<k} aᵢ² wᵢ)(∑_{i<k} bᵢ²/wᵢ) + 2 (∑_{i≥k} aᵢ²)(∑_{i≥k} bᵢ²)`
with `∑_{i<k} aᵢ² wᵢ ≤ (B + 4) δ²` and `∑ aᵢ² ≤ 4`; the expectation of the right side is at
most `2 (B + 4) δ² k + 8 ∑_{i≥k} P fᵢ²` (as `E 𝔾ₙ(fᵢ)² ≤ P fᵢ²`), and Markov's inequality
concludes. The bound holds for every `n`, not only eventually. -/
theorem isDonskerL2_ellipticalClass_of_riesz {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) {B : ℝ}
    (hB : 0 ≤ B)
    (hriesz : ∀ (a : ℕ → ℝ) (N : ℕ), ∑ i ∈ Finset.range N, a i ^ 2 * ∫ x, f i x ^ 2 ∂P ≤
      B * ∫ x, (∑ i ∈ Finset.range N, a i * f i x) ^ 2 ∂P) :
    IsDonskerL2 P (ellipticalClass f) := by
  classical
  set σ2 : ℕ → ℝ := fun i => ∫ x, f i x ^ 2 ∂P with hσ2
  have hσ0 : ∀ i, 0 ≤ σ2 i := fun i => integral_nonneg fun x => sq_nonneg _
  set T : ℕ → ℝ := fun k => ∑' j, σ2 (j + k) with hT
  have hTlim : Tendsto T atTop (𝓝 0) := tendsto_sum_nat_add σ2
  refine ⟨fun h hh => ?_, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨c, hc, -, hcx⟩ := hh
    exact (memLp_and_eLpNorm_sub_partialSum_le h2 hs hc hcx).1
  · -- total boundedness
    obtain ⟨M, hM⟩ := (hTlim.eventually (gt_mem_nhds
      (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))).exists
    set Sg := ∑ i ∈ Finset.range M, √(σ2 i) with hSg
    have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    set ε' := ε / 2 / (Sg + 1) with hε'def
    have hε' : 0 < ε' := by positivity
    set K : Set (Fin M → ℝ) := {v | ∑ i, v i ^ 2 ≤ 1} with hK
    have hKb : K ⊆ Metric.closedBall 0 1 := by
      intro v hv
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hv
    obtain ⟨t, htK, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded
      ((isCompact_closedBall (0 : Fin M → ℝ) 1).totallyBounded.subset hKb) ε' hε'
    set φ : (Fin M → ℝ) → 𝒳 → ℝ := fun v x => ∑ i : Fin M, v i * f i x with hφdef
    have hφ : ∀ v ∈ K, φ v ∈ ellipticalClass f := by
      intro v hv
      set c' : ℕ → ℝ := fun i => if h : i < M then v ⟨i, h⟩ else 0 with hc'
      have hzero : ∀ i ∉ Finset.range M, c' i = 0 := fun i hi => by
        simp [hc', not_lt.1 (fun h => hi (Finset.mem_range.2 h))]
      have hfin : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range M, c' i * g i = ∑ i : Fin M, v i * g i := by
        intro g
        rw [← Fin.sum_univ_eq_sum_range (fun i => c' i * g i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hc', i.isLt]
      refine ⟨c', summable_of_ne_finset_zero (s := Finset.range M) fun i hi => by
        rw [hzero i hi]; ring, ?_, fun x => ?_⟩
      · rw [tsum_eq_sum (s := Finset.range M) fun i hi => by rw [hzero i hi]; ring]
        have := hfin c'
        have hsq : ∑ i ∈ Finset.range M, c' i ^ 2 = ∑ i : Fin M, v i ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => c' i ^ 2)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hc', i.isLt]
        rw [hsq]; exact hv
      · refine tendsto_atTop_of_eventually_const (i₀ := M) fun N hN => ?_
        rw [← Finset.sum_range_add_sum_Ico _ hN,
          Finset.sum_eq_zero (s := Finset.Ico M N) fun i hi => by
            rw [hzero i (fun h => (Finset.mem_Ico.1 hi).1.not_gt (Finset.mem_range.1 h)),
              zero_mul],
          add_zero, hfin fun i => f i x]
    refine ⟨htfin.toFinset.image φ, ?_, ?_⟩
    · intro g hg
      rw [Finset.coe_image] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      exact hφ v (htK (htfin.mem_toFinset.1 hv))
    · rintro h ⟨c, hc, hc1, hcx⟩
      have hv0 : (fun i : Fin M => c i) ∈ K := by
        show ∑ i : Fin M, c i ^ 2 ≤ 1
        rw [Fin.sum_univ_eq_sum_range (fun i => c i ^ 2)]
        exact (hc.sum_le_tsum _ fun i _ => sq_nonneg _).trans hc1
      obtain ⟨v, hvt, hvd⟩ := mem_iUnion₂.1 (hcov hv0)
      refine ⟨φ v, Finset.mem_image_of_mem _ (htfin.mem_toFinset.2 hvt), ?_⟩
      have hclose : ∀ i : Fin M, |c i - v i| < ε' := by
        intro i
        have := (dist_pi_lt_iff hε').1 (Metric.mem_ball.1 hvd) i
        rwa [Real.dist_eq] at this
      have h1 : eLpNorm (h - fun x => ∑ i ∈ Finset.range M, c i * f i x) 2 P <
          ENNReal.ofReal (ε / 2) := by
        refine ((memLp_and_eLpNorm_sub_partialSum_le h2 hs hc hcx).2 M).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2 ?_)
        have hc1' : √(∑' i, c i ^ 2) ≤ 1 := Real.sqrt_le_one.2 hc1
        calc √(∑' i, c i ^ 2) * √(T M) ≤ 1 * √(T M) :=
              mul_le_mul_of_nonneg_right hc1' (Real.sqrt_nonneg _)
          _ < ε / 2 := by rw [one_mul]; exact (Real.sqrt_lt' (half_pos hε)).2 hM
      have h2' : eLpNorm (φ v - fun x => ∑ i ∈ Finset.range M, c i * f i x) 2 P <
          ENNReal.ofReal (ε / 2) := by
        have heq : (φ v - fun x => ∑ i ∈ Finset.range M, c i * f i x) =
            fun x => ∑ i : Fin M, (v i - c i) * f i x := by
          funext x
          simp only [hφdef, Pi.sub_apply]
          rw [← Fin.sum_univ_eq_sum_range (fun i => c i * f i x), ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        refine (eLpNorm_sum_mul_le Finset.univ (fun i : Fin M => v i - c i)
          (f := fun i : Fin M => f i) fun i _ => h2 i).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2 ?_)
        calc ∑ i : Fin M, |v i - c i| * √(∫ x, f i x ^ 2 ∂P)
            ≤ ∑ i : Fin M, ε' * √(σ2 i) := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact (hclose i).le)
                (Real.sqrt_nonneg _)
          _ = ε' * Sg := by
              rw [← Finset.mul_sum, hSg, Fin.sum_univ_eq_sum_range (fun i => √(σ2 i))]
          _ < ε / 2 := by
              rw [hε'def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [half_pos hε]
      exact eLpNorm_sub_lt_of_half hε h1 h2'
  -- the asymptotic equicontinuity
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨r, -, hrpos, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hrpos
  obtain ⟨k, hk⟩ := (hTlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < r * x ^ 2 / 16 by positivity))).exists
  set δ := √(r * x ^ 2 / (4 * (B + 4) * (k + 1))) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = r * x ^ 2 / (4 * (B + 4) * (k + 1)) := Real.sq_sqrt (by positivity)
  set C := 2 * (B + 4) * δ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set wt : ℕ → ℝ := fun i => σ2 i + δ ^ 2 with hwt
  have hwt0 : ∀ i, 0 < wt i := fun i => add_pos_of_nonneg_of_pos (hσ0 i) (by positivity)
  have hT0 : 0 ≤ T k := tsum_nonneg fun j => hσ0 _
  have hsk : Summable fun j => σ2 (j + k) := (summable_nat_add_iff k).2 hs
  refine ⟨δ, hδ, Eventually.of_forall fun n => ?_⟩
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set b : ℕ → (Fin n → 𝒳) → ℝ := fun i y => empProc P (f i) y with hb
  set R : (Fin n → 𝒳) → ℝ≥0∞ := fun y =>
    ∑ i ∈ Finset.range k, ENNReal.ofReal (C / wt i) * ENNReal.ofReal (b i y ^ 2) +
      8 * ∑' j, ENNReal.ofReal (b (j + k) y ^ 2) with hR
  have hbm : ∀ i, Measurable fun y => ENNReal.ofReal (b i y ^ 2) := fun i =>
    ENNReal.measurable_ofReal.comp ((measurable_empProc P (hm i) n).pow_const 2)
  have hR1m : Measurable fun y => ∑ i ∈ Finset.range k,
      ENNReal.ofReal (C / wt i) * ENNReal.ofReal (b i y ^ 2) :=
    Finset.measurable_sum _ fun i _ => (hbm i).const_mul _
  have hRm : Measurable R :=
    hR1m.add ((Measurable.tsum fun j => hbm (j + k)).const_mul _)
  -- the expectation of `R`
  have hRint : ∫⁻ y, R y ∂Pn ≤ ENNReal.ofReal (C * k + 8 * T k) := by
    have hb2 : ∀ i, ∫⁻ y, ENNReal.ofReal (b i y ^ 2) ∂Pn ≤ ENNReal.ofReal (σ2 i) := fun i =>
      lintegral_ofReal_empProc_sq_le (h2 i) n
    rw [hR, lintegral_add_left hR1m, lintegral_finsetSum _ fun i _ => (hbm i).const_mul _,
      lintegral_const_mul _ (Measurable.tsum fun j => hbm (j + k)),
      lintegral_tsum fun j => (hbm (j + k)).aemeasurable,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
    refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
    · calc ∑ i ∈ Finset.range k, ∫⁻ y, ENNReal.ofReal (C / wt i) *
            ENNReal.ofReal (b i y ^ 2) ∂Pn
          ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal C := Finset.sum_le_sum fun i _ => by
            rw [lintegral_const_mul _ (hbm i)]
            refine (mul_le_mul' le_rfl (hb2 i)).trans ?_
            rw [← ENNReal.ofReal_mul (div_nonneg hC0 (hwt0 i).le)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ (hwt0 i)]
            exact mul_le_mul_of_nonneg_left (by simp [hwt]; positivity) hC0
        _ = ENNReal.ofReal (C * k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
    · calc ∑' j, ∫⁻ y, ENNReal.ofReal (b (j + k) y ^ 2) ∂Pn
          ≤ ∑' j, ENNReal.ofReal (σ2 (j + k)) := ENNReal.tsum_le_tsum fun j => hb2 (j + k)
        _ = ENNReal.ofReal (T k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j => hσ0 _) hsk).symm
  have hCk : C * k + 8 * T k ≤ r * x ^ 2 := by
    have h1 : C * k ≤ r * x ^ 2 / 2 := by
      rw [hC, hδ2]
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hB4 : (0 : ℝ) < B + 4 := by positivity
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : 2 * (B + 4) * (r * x ^ 2 / (4 * (B + 4) * (k + 1))) * k * 2 =
          r * x ^ 2 * (k / (k + 1)) := by field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hk1).2 (by linarith))
    linarith
  have hmarkov : Pn {y | ENNReal.ofReal (x ^ 2) ≤ R y} ≤ ENNReal.ofReal r := by
    refine (meas_ge_le_lintegral_div hRm.aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (hRint.trans ?_)
    rw [← ENNReal.ofReal_mul hr0.le]
    exact ENNReal.ofReal_le_ofReal hCk
  -- the pointwise bound
  have hkey : ∀ y : Fin n → 𝒳, ∀ h ∈ ellipticalClass f, ∀ g ∈ ellipticalClass f,
      eLpNorm (h - g) 2 P < ENNReal.ofReal δ → x < |empProc P (h - g) y| →
      ENNReal.ofReal (x ^ 2) ≤ R y := by
    rintro y h ⟨c, hc, hc1, hcx⟩ g ⟨d, hd, hd1, hdx⟩ hhg hlt
    set a : ℕ → ℝ := fun i => c i - d i with ha
    have hale : ∀ i, a i ^ 2 ≤ 2 * c i ^ 2 + 2 * d i ^ 2 := fun i => by
      simp only [ha]; nlinarith [sq_nonneg (c i + d i)]
    have hrhs : Summable fun i => 2 * c i ^ 2 + 2 * d i ^ 2 :=
      (hc.mul_left 2).add (hd.mul_left 2)
    have has : Summable fun i => a i ^ 2 :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) hale hrhs
    have ha4 : ∑' i, a i ^ 2 ≤ 4 := by
      calc ∑' i, a i ^ 2 ≤ ∑' i, (2 * c i ^ 2 + 2 * d i ^ 2) := has.tsum_le_tsum hale hrhs
        _ = 2 * ∑' i, c i ^ 2 + 2 * ∑' i, d i ^ 2 := by
            rw [(hc.mul_left 2).tsum_add (hd.mul_left 2), tsum_mul_left, tsum_mul_left]
        _ ≤ 4 := by linarith
    have hu : ∀ z, Tendsto (fun N => ∑ i ∈ Finset.range N, a i * f i z) atTop
        (𝓝 ((h - g) z)) := fun z =>
      ((hcx z).sub (hdx z)).congr fun N => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    have hL := tendsto_eLpNorm_partialSum_sub h2 hs has hu
    have hlim := tendsto_sum_mul_empProc h2 hs has hu y
    -- the Riesz bound along the head
    have hrieszN : ∀ N, ∑ i ∈ Finset.range N, a i ^ 2 * σ2 i ≤ B * δ ^ 2 := by
      intro N
      obtain ⟨ρ, hρ, hρlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hhg
      obtain ⟨N', hN'⟩ := ((eventually_ge_atTop N).and
        ((ENNReal.tendsto_nhds_zero.1 hL) ρ (by exact_mod_cast hρ))).exists
      have hsN : eLpNorm (fun z => ∑ i ∈ Finset.range N', a i * f i z) 2 P <
          ENNReal.ofReal δ := by
        calc eLpNorm (fun z => ∑ i ∈ Finset.range N', a i * f i z) 2 P
            ≤ eLpNorm (h - g) 2 P +
                eLpNorm ((fun z => ∑ i ∈ Finset.range N', a i * f i z) - (h - g)) 2 P := by
              have := eLpNorm_add_le (p := 2) (μ := P) (f := h - g)
                (g := (fun z => ∑ i ∈ Finset.range N', a i * f i z) - (h - g)) one_le_two
              simpa using this
          _ ≤ eLpNorm (h - g) 2 P + ρ := add_le_add le_rfl hN'.2
          _ < ENNReal.ofReal δ := hρlt
      have hint2 := integral_sq_lt_of_eLpNorm_lt (memLp_partialSum h2 a N') hδ hsN
      calc ∑ i ∈ Finset.range N, a i ^ 2 * σ2 i
          ≤ ∑ i ∈ Finset.range N', a i ^ 2 * σ2 i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hN'.1)
              fun i _ _ => mul_nonneg (sq_nonneg _) (hσ0 i)
        _ ≤ B * ∫ z, (∑ i ∈ Finset.range N', a i * f i z) ^ 2 ∂P := hriesz a N'
        _ ≤ B * δ ^ 2 := mul_le_mul_of_nonneg_left hint2.le hB
    -- the bound on the partial sums
    have hbound : ∀ N, k ≤ N →
        ENNReal.ofReal ((∑ i ∈ Finset.range N, a i * empProc P (f i) y) ^ 2) ≤ R y := by
      intro N hN
      set p := ∑ i ∈ Finset.range k, a i * b i y with hp_def
      set q := ∑ i ∈ Finset.Ico k N, a i * b i y with hq_def
      set H := ∑ i ∈ Finset.range k, b i y ^ 2 / wt i with hH_def
      set Q := ∑ i ∈ Finset.Ico k N, b i y ^ 2 with hQ_def
      have hsplit : ∑ i ∈ Finset.range N, a i * empProc P (f i) y = p + q :=
        (Finset.sum_range_add_sum_Ico _ hN).symm
      have hsw : ∀ i, √(wt i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hwt0 i)).ne'
      have hp : p ^ 2 ≤ (∑ i ∈ Finset.range k, a i ^ 2 * wt i) * H := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun i => a i * √(wt i))
          (fun i => b i y / √(wt i))
        have e1 : ∀ i, a i * √(wt i) * (b i y / √(wt i)) = a i * b i y := fun i => by
          field_simp [hsw i]
        have e2 : ∀ i, (a i * √(wt i)) ^ 2 = a i ^ 2 * wt i := fun i => by
          rw [mul_pow, Real.sq_sqrt (hwt0 i).le]
        have e3 : ∀ i, (b i y / √(wt i)) ^ 2 = b i y ^ 2 / wt i := fun i => by
          rw [div_pow, Real.sq_sqrt (hwt0 i).le]
        simp only [e1, e2, e3] at this
        exact this
      have hA : ∑ i ∈ Finset.range k, a i ^ 2 * wt i ≤ (B + 4) * δ ^ 2 := by
        have e : ∑ i ∈ Finset.range k, a i ^ 2 * wt i =
            ∑ i ∈ Finset.range k, a i ^ 2 * σ2 i + δ ^ 2 * ∑ i ∈ Finset.range k, a i ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [hwt]; ring
        have h4 : ∑ i ∈ Finset.range k, a i ^ 2 ≤ 4 :=
          (has.sum_le_tsum _ fun i _ => sq_nonneg _).trans ha4
        rw [e]
        calc ∑ i ∈ Finset.range k, a i ^ 2 * σ2 i + δ ^ 2 * ∑ i ∈ Finset.range k, a i ^ 2
            ≤ B * δ ^ 2 + δ ^ 2 * 4 :=
              add_le_add (hrieszN k) (mul_le_mul_of_nonneg_left h4 (sq_nonneg δ))
          _ = (B + 4) * δ ^ 2 := by ring
      have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hwt0 i).le
      have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hq : q ^ 2 ≤ 4 * Q := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k N) a (fun i => b i y)
        have hIa : ∑ i ∈ Finset.Ico k N, a i ^ 2 ≤ 4 :=
          (has.sum_le_tsum _ fun i _ => sq_nonneg _).trans ha4
        exact this.trans (mul_le_mul_of_nonneg_right hIa hQ0)
      have hreal : (p + q) ^ 2 ≤ C * H + 8 * Q := by
        have h1 : p ^ 2 ≤ (B + 4) * δ ^ 2 * H := hp.trans (mul_le_mul_of_nonneg_right hA hH0)
        calc (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (p - q)]
          _ ≤ 2 * ((B + 4) * δ ^ 2 * H) + 2 * (4 * Q) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left hq (by norm_num))
          _ = C * H + 8 * Q := by rw [hC]; ring
      rw [hsplit]
      calc ENNReal.ofReal ((p + q) ^ 2) ≤ ENNReal.ofReal (C * H + 8 * Q) :=
            ENNReal.ofReal_le_ofReal hreal
        _ ≤ ENNReal.ofReal (C * H) + ENNReal.ofReal (8 * Q) := ENNReal.ofReal_add_le
        _ ≤ R y := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [hH_def, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
              mul_nonneg hC0 (div_nonneg (sq_nonneg _) (hwt0 i).le)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← ENNReal.ofReal_mul (div_nonneg hC0 (hwt0 i).le)]
            congr 1
            ring
          · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hQ_def,
              ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
            refine mul_le_mul' le_rfl ?_
            rw [Finset.sum_Ico_eq_sum_range]
            simp_rw [add_comm k]
            exact ENNReal.sum_le_tsum _
    have hconv : Tendsto (fun N => ENNReal.ofReal ((∑ i ∈ Finset.range N,
        a i * empProc P (f i) y) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (empProc P (h - g) y ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((continuous_pow 2).tendsto _).comp hlim)
    have hGR := le_of_tendsto hconv ((eventually_ge_atTop k).mono hbound)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hGR
    have := pow_le_pow_left₀ hx.le hlt.le 2
    rwa [sq_abs] at this
  have hmS : Measurable fun ω (i : Fin n) => canonSample (𝒳 := 𝒳) i ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample (i : ℕ)
  have hinc : {ω : ℕ → 𝒳 | ∃ h ∈ ellipticalClass f, ∃ g ∈ ellipticalClass f,
      eLpNorm (h - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (h - g) (fun i : Fin n => canonSample i ω)|} ⊆
      (fun ω (i : Fin n) => canonSample i ω) ⁻¹' {y | ENNReal.ofReal (x ^ 2) ≤ R y} := by
    rintro ω ⟨h, hh, g, hg, hhg, hlt⟩
    exact hkey _ h hh g hg hhg hlt
  calc canonLaw P _ ≤ canonLaw P ((fun ω (i : Fin n) => canonSample i ω) ⁻¹'
        {y | ENNReal.ofReal (x ^ 2) ≤ R y}) := measure_mono hinc
    _ ≤ (canonLaw P).map (fun ω (i : Fin n) => canonSample i ω)
        {y | ENNReal.ofReal (x ^ 2) ≤ R y} := Measure.le_map_apply hmS.aemeasurable _
    _ = Pn {y | ENNReal.ofReal (x ^ 2) ≤ R y} := by
        rw [map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P)
          (map_canonSample P) n]
    _ ≤ ENNReal.ofReal r := hmarkov
    _ ≤ η := hr.le


/-- **Theorem 2.13.2** (p. 324), `L₂(P)` form: if the measurable `fᵢ` are orthogonal in
`L₂(P)` (`P fᵢ fⱼ = 0` for `i ≠ j`) with `∑ᵢ P fᵢ² < ∞`, the elliptical class satisfies
`IsDonskerL2`. The case `B = 1` of `isDonskerL2_ellipticalClass_of_riesz`. -/
theorem isDonskerL2_ellipticalClass {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P)
    (horth : ∀ i j, i ≠ j → ∫ x, f i x * f j x ∂P = 0) :
    IsDonskerL2 P (ellipticalClass f) :=
  isDonskerL2_ellipticalClass_of_riesz hm h2 hs zero_le_one fun a N => by
    rw [integral_sq_sum_of_orthogonal _ a h2 horth, one_mul]

omit [IsProbabilityMeasure P] in
/-- Members of the elliptical class of measurable functions are measurable. -/
theorem measurable_of_mem_ellipticalClass {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    {h : 𝒳 → ℝ} (hh : h ∈ ellipticalClass f) : Measurable h := by
  obtain ⟨c, -, -, hcx⟩ := hh
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum _ fun i _ => (hm i).const_mul _) (tendsto_pi_nhds.2 hcx)

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- **The envelope of an elliptical class** (Cauchy–Schwarz, p. 325): at a point `x` with
`∑ᵢ fᵢ(x)² < ∞`, every member satisfies `|h(x)| ≤ (∑ᵢ fᵢ(x)²)^{1/2}`. -/
theorem abs_le_of_mem_ellipticalClass {f : ℕ → 𝒳 → ℝ} {h : 𝒳 → ℝ}
    (hh : h ∈ ellipticalClass f) (x : 𝒳) (hx : Summable fun i => f i x ^ 2) :
    |h x| ≤ √(∑' i, f i x ^ 2) := by
  obtain ⟨c, hc, hc1, hcx⟩ := hh
  refine le_of_tendsto ((continuous_abs.tendsto _).comp (hcx x))
    (Eventually.of_forall fun N => ?_)
  refine Real.abs_le_sqrt ?_
  calc (∑ i ∈ Finset.range N, c i * f i x) ^ 2
      ≤ (∑ i ∈ Finset.range N, c i ^ 2) * ∑ i ∈ Finset.range N, f i x ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑' i, f i x ^ 2 :=
        mul_le_mul ((hc.sum_le_tsum _ fun i _ => sq_nonneg _).trans hc1)
          (hx.sum_le_tsum _ fun i _ => sq_nonneg _)
          (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one
    _ = ∑' i, f i x ^ 2 := one_mul _

omit [IsProbabilityMeasure P] in
/-- The envelope `(∑ᵢ fᵢ²)^{1/2}` is measurable and in `L₂(P)` when `∑ᵢ P fᵢ² < ∞` and the
series converges at every point. -/
theorem memLp_sqrt_tsum_sq {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P)
    (hpt : ∀ x, Summable fun i => f i x ^ 2) :
    Measurable (fun x => √(∑' i, f i x ^ 2)) ∧ MemLp (fun x => √(∑' i, f i x ^ 2)) 2 P := by
  have hSm : Measurable fun x => ∑' i, f i x ^ 2 :=
    measurable_of_tendsto_metrizable (f := fun N x => ∑ i ∈ Finset.range N, f i x ^ 2)
      (fun N => Finset.measurable_sum _ fun i _ => (hm i).pow_const 2)
      (tendsto_pi_nhds.2 fun x => (hpt x).hasSum.tendsto_sum_nat)
  have hGm : Measurable fun x => √(∑' i, f i x ^ 2) := hSm.sqrt
  refine ⟨hGm, (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2
    ⟨(hGm.pow_const 2).aestronglyMeasurable, ?_⟩⟩
  refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).2 ?_
  have hpt' : ∀ x, ENNReal.ofReal (√(∑' i, f i x ^ 2) ^ 2) =
      ∑' i, ENNReal.ofReal (f i x ^ 2) := fun x => by
    rw [Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hpt x)]
  simp_rw [hpt']
  rw [lintegral_tsum (f := fun i x => ENNReal.ofReal (f i x ^ 2)) fun i =>
    (ENNReal.measurable_ofReal.comp ((hm i).pow_const 2)).aemeasurable]
  calc ∑' i, ∫⁻ x, ENNReal.ofReal (f i x ^ 2) ∂P = ∑' i, ENNReal.ofReal (∫ x, f i x ^ 2 ∂P) := by
        congr 1; funext i
        exact (ofReal_integral_eq_lintegral_ofReal (h2 i).integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∑' i, ∫ x, f i x ^ 2 ∂P) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x => sq_nonneg _) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- `0` belongs to every elliptical class. -/
theorem zero_mem_ellipticalClass (f : ℕ → 𝒳 → ℝ) : (0 : 𝒳 → ℝ) ∈ ellipticalClass f :=
  ⟨0, by simp, by simp, fun x => by simp⟩

/-- **Theorem 2.13.2** (p. 324), the library's general form, for the book's predicate
`IsDonsker`: under the lower Riesz bound of `isDonskerL2_ellipticalClass_of_riesz` and pointwise
convergence `∑ᵢ fᵢ(x)² < ∞` at every `x`, the elliptical class is `P`-Donsker.

Deviation (an omission in the book's statement): the definition of a Donsker class (p. 130)
requires `sup_h |h(x) − Ph| < ∞` for every `x`; for the elliptical class this holds when
`∑ᵢ fᵢ(x)² < ∞` (the condition noted on p. 325), and only then (see the module docstring
for the argument; only sufficiency is formalized). It is the hypothesis `hpt`; it also
gives the `L₂(P)` envelope `(∑ᵢ fᵢ²)^{1/2}` needed by the bridge `IsDonskerL2.isDonsker`. -/
theorem isDonsker_ellipticalClass_of_riesz {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) {B : ℝ}
    (hB : 0 ≤ B)
    (hriesz : ∀ (a : ℕ → ℝ) (N : ℕ), ∑ i ∈ Finset.range N, a i ^ 2 * ∫ x, f i x ^ 2 ∂P ≤
      B * ∫ x, (∑ i ∈ Finset.range N, a i * f i x) ^ 2 ∂P)
    (hpt : ∀ x, Summable fun i => f i x ^ 2) :
    IsDonsker P (ellipticalClass f) := by
  obtain ⟨-, hG2⟩ := memLp_sqrt_tsum_sq hm h2 hs hpt
  have : Nonempty (ellipticalClass f) := ⟨⟨0, zero_mem_ellipticalClass f⟩⟩
  exact (isDonskerL2_ellipticalClass_of_riesz hm h2 hs hB hriesz).isDonsker
    (fun h hh => measurable_of_mem_ellipticalClass hm hh) (hG2.integrable one_le_two)
    (fun h hh z => abs_le_of_mem_ellipticalClass hh z (hpt z))

/-- **Theorem 2.13.2** (p. 324), for the book's predicate `IsDonsker`: orthogonal measurable
`fᵢ` with `∑ᵢ P fᵢ² < ∞` and `∑ᵢ fᵢ(x)² < ∞` at every `x` (see
`isDonsker_ellipticalClass_of_riesz` for this last hypothesis) give a `P`-Donsker elliptical
class. -/
theorem isDonsker_ellipticalClass {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P)
    (horth : ∀ i j, i ≠ j → ∫ x, f i x * f j x ∂P = 0)
    (hpt : ∀ x, Summable fun i => f i x ^ 2) :
    IsDonsker P (ellipticalClass f) :=
  isDonsker_ellipticalClass_of_riesz hm h2 hs zero_le_one
    (fun a N => by rw [integral_sq_sum_of_orthogonal _ a h2 horth, one_mul]) hpt

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem 2.13.1**: for any `g ∈ L₂(P)` measurable and `|r| < 1`, the
geometric sequence `{rⁱ g : i ∈ ℕ}` is `P`-Donsker. -/
theorem isDonsker_range_geometric {g : 𝒳 → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P)
    {r : ℝ} (hr : |r| < 1) :
    IsDonsker P (range fun i : ℕ => fun x => r ^ i * g x) := by
  set c := ∫ z, g z ∂P with hc
  have hmean : ∀ i : ℕ, ∫ z, r ^ i * g z ∂P = r ^ i * c := fun i => integral_const_mul _ _
  refine isDonsker_range_of_summable (fun i => measurable_const.mul hgm)
    (fun i => hg2.const_mul _) ?_ ?_
  · have heq : ∀ i : ℕ, ∫ x, (r ^ i * g x - ∫ z, r ^ i * g z ∂P) ^ 2 ∂P =
        (r ^ 2) ^ i * ∫ x, (g x - c) ^ 2 ∂P := by
      intro i
      rw [hmean, ← integral_const_mul ((r ^ 2) ^ i) (fun x => (g x - c) ^ 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← pow_mul, mul_comm 2 i, pow_mul]
      ring
    simp_rw [heq]
    refine (summable_geometric_of_lt_one (sq_nonneg r) ?_).mul_right _
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  · intro x
    refine ⟨|g x - c|, ?_⟩
    rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
    show |r ^ i * g x - ∫ z, r ^ i * g z ∂P| ≤ |g x - c|
    rw [hmean, ← mul_sub, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg r) hr.le)

/-- **Non-vacuity of Theorem 2.13.2**: the elliptical class of the sequence `(g, 0, 0, …)`,
i.e. `{c g : |c| ≤ 1}` up to the convergence convention, is `P`-Donsker for measurable
`g ∈ L₂(P)`. -/
theorem isDonsker_ellipticalClass_single {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg2 : MemLp g 2 P) :
    IsDonsker P (ellipticalClass fun i => if i = 0 then g else 0) := by
  set f : ℕ → 𝒳 → ℝ := fun i => if i = 0 then g else 0 with hf
  have hf0 : ∀ i, i ≠ 0 → f i = 0 := fun i hi => by simp [hf, hi]
  refine isDonsker_ellipticalClass (fun i => ?_) (fun i => ?_) ?_ ?_ ?_
  · by_cases hi : i = 0
    · simp only [hf, hi, ite_true]; exact hgm
    · rw [hf0 i hi]; exact measurable_const
  · by_cases hi : i = 0
    · simp only [hf, hi, ite_true]; exact hg2
    · rw [hf0 i hi]; exact memLp_const 0
  · refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
    rw [hf0 i (by simpa using hi)]
    simp
  · intro i j hij
    by_cases hi : i = 0
    · rw [hf0 j (fun hj => hij (hi.trans hj.symm))]; simp
    · rw [hf0 i hi]; simp
  · intro x
    refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
    rw [hf0 i (by simpa using hi)]
    simp

/-- **Non-vacuity of Theorem 2.13.2, infinite-dimensional**: for pairwise disjoint measurable
sets `Aᵢ` and coefficients with `∑ᵢ aᵢ² P(Aᵢ) < ∞`, the elliptical class of the disjoint
indicators `aᵢ 1_{Aᵢ}` is `P`-Donsker (they are orthogonal, and at each point at most one is
nonzero, so `∑ᵢ fᵢ(x)² < ∞`). -/
theorem isDonsker_ellipticalClass_disjoint {A : ℕ → Set 𝒳} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (a : ℕ → ℝ)
    (hsum : Summable fun i => a i ^ 2 * P.real (A i)) :
    IsDonsker P (ellipticalClass fun i => (A i).indicator fun _ => a i) := by
  set f : ℕ → 𝒳 → ℝ := fun i => (A i).indicator fun _ => a i with hf
  have hsq : ∀ i x, f i x ^ 2 = (A i).indicator (fun _ => a i ^ 2) x := fun i x => by
    by_cases hx : x ∈ A i <;> simp [hf, hx]
  have hzero : ∀ i j x, i ≠ j → f i x * f j x = 0 := fun i j x hij => by
    by_cases hi : x ∈ A i
    · have hj : x ∉ A j := Set.disjoint_left.1 (hdisj i j hij) hi
      simp [hf, hj]
    · simp [hf, hi]
  refine isDonsker_ellipticalClass (fun i => measurable_const.indicator (hA i))
    (fun i => memLp_indicator_const 2 (hA i).nullMeasurableSet (a i)
      (Or.inr (measure_ne_top _ _))) ?_ ?_ ?_
  · refine hsum.congr fun i => ?_
    simp_rw [hsq]
    rw [integral_indicator_const _ (hA i), smul_eq_mul, mul_comm]
  · intro i j hij
    simp_rw [hzero i j _ hij]
    simp
  · intro x
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i₀, hi₀⟩ := hx
      refine summable_of_ne_finset_zero (s := {i₀}) fun i hi => ?_
      have hne : i ≠ i₀ := by simpa using hi
      have : x ∉ A i := fun h => Set.disjoint_left.1 (hdisj i i₀ hne) h hi₀
      simp [hf, this]
    · push Not at hx
      refine summable_of_ne_finset_zero (s := ∅) fun i _ => ?_
      simp [hf, hx i]

end EmpiricalProcess

namespace EmpiricalProcess

open MeasureTheory Set

/-- Lebesgue measure restricted to `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_unitIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

attribute [local instance] isProbabilityMeasure_volume_restrict_unitIcc

/-- **Non-vacuity of Theorem 2.13.2 on `[0, 1]`**: under Lebesgue measure on `[0, 1]`, the
elliptical class of `aᵢ 1_{(2^{-i-1}, 2^{-i}]}` with `aᵢ = ((3/2)^i)^{1/2}` is Donsker. The
class is infinite-dimensional and its envelope `supᵢ |aᵢ| 1_{Aᵢ}` is unbounded. -/
theorem isDonsker_ellipticalClass_dyadic :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (ellipticalClass fun i =>
      (Ioc ((1 / 2 : ℝ) ^ (i + 1)) ((1 / 2) ^ i)).indicator fun _ => √((3 / 2 : ℝ) ^ i)) := by
  have hle : ∀ i, (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2) ^ i := fun i =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)
  refine isDonsker_ellipticalClass_disjoint (fun i => measurableSet_Ioc) ?_ _ ?_
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      linarith
    · have : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      linarith
  · have heq : ∀ i : ℕ, √((3 / 2 : ℝ) ^ i) ^ 2 *
        (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc ((1 / 2 : ℝ) ^ (i + 1)) ((1 / 2) ^ i)) =
        (1 / 2) * (3 / 4 : ℝ) ^ i := by
      intro i
      have hsub : Ioc ((1 / 2 : ℝ) ^ (i + 1)) ((1 / 2) ^ i) ⊆ Icc 0 1 := fun x hx =>
        ⟨(pow_nonneg (by norm_num) _).trans hx.1.le,
          hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
      rw [Real.sq_sqrt (pow_nonneg (by norm_num) _), measureReal_def,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 hsub, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 (hle i)), pow_succ]
      rw [show (3 / 4 : ℝ) ^ i = (3 / 2) ^ i * (1 / 2) ^ i by rw [← mul_pow]; norm_num]
      ring
    simp_rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

end EmpiricalProcess
