/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.SmoothFunctions
import EmpiricalProcess.Donsker.PartitionExamples
import EmpiricalProcess.Donsker.UniformEntropyDonsker

/-!
# Smooth functions on a partition of `ℝ^d` are Donsker (Example 2.10.28)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.5,
Example 2.10.28 (p. 293): if `ℝ^d = ⋃ⱼ 𝒳ⱼ` is a partition into uniformly bounded convex cells and
the restrictions of `𝓕` to `𝒳ⱼ` lie in `C^α(𝒳ⱼ)_{Mⱼ}`, then `𝓕` is `P`-Donsker whenever
`α > d/2` and `∑ⱼ Mⱼ P(𝒳ⱼ)^{1/2} < ∞`. The proof combines Theorem 2.10.27, the last maximal
inequality of Theorem 2.14.16 (`isDonskerL2_of_partition_uniformBracketing`) and the entropy
estimate of Theorem 2.7.1 (`EmpiricalProcess.Bracketing.SmoothFunctions`).

## Main results

* `l2BracketingIntegral_indicator_jetClass_le`: on one cell,
  `J̃_[](r, {f 1_{𝒳ⱼ}}, L₂(P)) ≤ C r` for every `r ≥ Mⱼ P(𝒳ⱼ)^{1/2}`, `C = jetEntropyConst d m α R`
  independent of the cell (needs `α > d/2`).
* `isDonskerL2_jetPartition`: Example 2.10.28 for jet classes on preconnected cells.
* `isDonskerL2_holderPartition`: Example 2.10.28 for Hölder balls on open convex neighbourhoods
  of convex cells.
* `isDonskerL2_intCell_example`: a genuine instance on `ℝ¹` with unit cells, order `α = 2` and
  an unbounded envelope under `P = ∑ₖ 2^{−k−1} δₖ`.

## Deviations from the book (the library's own)

* Smoothness is asked on open convex neighbourhoods `Uⱼ ⊇ 𝒳ⱼ` (Hölder form) or through jets on
  the cells themselves (jet form); the Hölder ball is the library's `holderBall` (sup norm,
  separate bounds, here both `Mⱼ`).
* The cells are contained in boxes `cⱼ + [−R, R]^d` of a common size (the book: uniformly
  bounded).

The book's form (restrictions continuous on the cells and Hölder on their interiors, so that the
functions may jump across cell boundaries, with no measurability assumption on the functions)
is `isDonskerL2_holderInteriorPartition` (`EmpiricalProcess.Donsker.SmoothPartitionInterior`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EmpiricalProcess

variable {d : ℕ}

/-- The constant of `l2BracketingIntegral_indicator_jetClass_le`:
`√K / (1 − γ/2)` with `γ = max(1, d/α)`, `C = 4(2 + e^d)` and
`K = 1 + 4NC + log(2⌈2^α + e^{2d}⌉ + 1)^N · (2R + 2)^d C^{d/α}`, `N = ∑_{n ≤ m} d^n`. It depends
only on `d`, `m`, `α` and `R`. -/
noncomputable def jetEntropyConst (d m : ℕ) (α R : ℝ) : ℝ :=
  √(1 + 4 * Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) * (4 * (2 + Real.exp d)) +
      Real.log (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^
        Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) : ℕ) : ℝ) *
        ((2 * R + 2) ^ d * (4 * (2 + Real.exp d)) ^ ((d : ℝ) / α))) /
    (1 - max 1 ((d : ℝ) / α) / 2)

/-- **The bracketing integral of a smooth class on one cell** (the entropy estimate behind
Example 2.10.28, p. 293). Let `A` be a measurable, preconnected subset of the box `c + [−R, R]^d`,
`m < α` with `d < 2α`, `M ≥ 0`, and `𝓖 ⊆ jetClass A m α M M` with measurable `g 1_A`. Then for
every `r > 0` with `M P(A)^{1/2} ≤ r`,
`J̃_[](r, {g 1_A : g ∈ 𝓖}, L₂(P)) ≤ C r` with `C = jetEntropyConst d m α R`, which does not
depend on `A`, `M`, `P` or `r`.

Proof: by Corollary 2.7.2 (`lpBracketingNumber_indicator_jetClass_le`) and
`log_jetBracketBound_le`, `1 + log N_[](ε) ≤ K (r/ε)^γ` for `0 < ε ≤ r`, `γ = max(1, d/α) < 2`,
and `∫₀^r (r/ε)^{γ/2} dε = r/(1 − γ/2)`. -/
theorem l2BracketingIntegral_indicator_jetClass_le (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] {A : Set (Fin d → ℝ)} (hAm : MeasurableSet A)
    (hAc : IsPreconnected A) {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, ∀ i, |x i - c i| ≤ R) {m : ℕ} {α M : ℝ} (hα : (m : ℝ) < α)
    (hdα : (d : ℝ) < 2 * α) (hM : 0 ≤ M) {𝓖 : Set ((Fin d → ℝ) → ℝ)}
    (h𝓖 : 𝓖 ⊆ jetClass A m α M M) (hmeas : ∀ g ∈ 𝓖, Measurable (A.indicator g)) {r : ℝ}
    (hr : 0 < r) (hsr : M * √(P A).toReal ≤ r) :
    l2BracketingIntegral P r ((fun g => A.indicator g) '' 𝓖) ≤
      ENNReal.ofReal (jetEntropyConst d m α R * r) := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  set γ : ℝ := max 1 ((d : ℝ) / α) with hγdef
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγ2 : γ < 2 := max_lt (by norm_num) (by rw [div_lt_iff₀ hα0]; linarith)
  set C : ℝ := 4 * (2 + Real.exp d) with hCdef
  have hC2 : 2 ≤ C := by
    have := Real.exp_pos (d : ℝ)
    rw [hCdef]; linarith
  set N := Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d)
  set B : ℝ := (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^ N : ℕ) : ℝ)
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  have hLB : 0 ≤ Real.log B := Real.log_nonneg hB
  set K : ℝ := 1 + 4 * N * C + Real.log B * ((2 * R + 2) ^ d * C ^ ((d : ℝ) / α)) with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 4 * (N : ℝ) * C := by positivity
    have : 0 ≤ Real.log B * ((2 * R + 2) ^ d * C ^ ((d : ℝ) / α)) := by positivity
    linarith
  have hq : (P A ^ (1 / (2 : ℝ≥0∞).toReal)).toReal = √(P A).toReal := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  set s := M * √(P A).toReal with hsdef
  have hbd : ∀ g ∈ 𝓖, ∀ x ∈ A, |g x| ≤ M := by
    intro g hg x hx
    obtain ⟨J, h0, hb, -⟩ := h𝓖 hg
    rw [← h0 x hx]
    exact hb 0 (Nat.zero_le _) _ x hx
  set 𝓗 := (fun g => A.indicator g) '' 𝓖
  -- the pointwise bound on the integrand
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) r,
      entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗)
        ≤ ENNReal.ofReal (√K * r ^ (γ / 2)) * ENNReal.ofReal (ε ^ (-(γ / 2))) := by
    rintro ε ⟨hε, hεr⟩
    set v := r / ε with hvdef
    have hv1 : 1 ≤ v := by rw [hvdef, le_div_iff₀ hε]; linarith
    have hvγ : 1 ≤ v ^ γ := Real.one_le_rpow hv1 (by linarith)
    obtain ⟨n, hN, hlog⟩ : ∃ n : ℕ, bracketingNumber (L2Admissible P) (l2BracketSize P)
        (ENNReal.ofReal ε) 𝓗 ≤ n ∧ 1 + Real.log n ≤ K * v ^ γ := by
      change ∃ n : ℕ, l2BracketingNumber P (ENNReal.ofReal ε) 𝓗 ≤ n ∧
        1 + Real.log n ≤ K * v ^ γ
      rw [l2BracketingNumber_eq_lpBracketingNumber]
      rcases lt_or_ge (2 * s) ε with hbig | hsmall
      · refine ⟨1, lpBracketingNumber_indicator_le_one hAm hM hbd 2 (by rw [hq]; exact hbig),
          ?_⟩
        simp only [Nat.cast_one, Real.log_one, add_zero]
        nlinarith
      obtain ⟨n, hn, hN⟩ := lpBracketingNumber_indicator_jetClass_le hAm hAc hR hA hα hM h𝓖
        hmeas (Q := P) 2 hε
      rw [hq, ← hsdef] at hn
      refine ⟨n, hN, ?_⟩
      have hs : 0 < s := by linarith
      set u := C * s / ε with hudef
      have hu1 : 1 ≤ u := by
        rw [hudef, le_div_iff₀ hε]; nlinarith
      have huv : u ≤ C * v := by
        rw [hudef, hvdef, mul_div_assoc]
        gcongr
      have hlogn : Real.log n ≤ Real.log (jetBracketBound d m α R u) := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (one_le_jetBracketBound d m α hR (by linarith))
        · exact Real.log_le_log (by exact_mod_cast hpos) hn
      have hb := log_jetBracketBound_le d m hα0 hR hu1
      have hlu : Real.log (2 * u + 2) ≤ 2 * u + 2 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hNlog : (N : ℝ) * Real.log (2 * u + 2) ≤ N * (2 * u + 2) :=
        mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg _)
      have h1 : (N : ℝ) * (2 * u + 2) ≤ 4 * N * C * v ^ γ := by
        have hvv : v ≤ v ^ γ := by
          calc v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
            _ ≤ v ^ γ := Real.rpow_le_rpow_of_exponent_le hv1 hγ1
        have : 2 * u + 2 ≤ 4 * (C * v) := by linarith
        calc (N : ℝ) * (2 * u + 2) ≤ N * (4 * (C * v)) := by gcongr
          _ = 4 * N * C * v := by ring
          _ ≤ 4 * N * C * v ^ γ := by gcongr
      have h2 : u ^ ((d : ℝ) / α) ≤ C ^ ((d : ℝ) / α) * v ^ γ := by
        calc u ^ ((d : ℝ) / α) ≤ (C * v) ^ ((d : ℝ) / α) :=
              Real.rpow_le_rpow (by linarith) huv (by positivity)
          _ = C ^ ((d : ℝ) / α) * v ^ ((d : ℝ) / α) :=
              Real.mul_rpow (by linarith) (by linarith)
          _ ≤ C ^ ((d : ℝ) / α) * v ^ γ := by
              gcongr
              exact le_max_right _ _
      have h3 : Real.log B * ((2 * R + 2) ^ d * u ^ ((d : ℝ) / α)) ≤
          Real.log B * ((2 * R + 2) ^ d * C ^ ((d : ℝ) / α)) * v ^ γ := by
        calc Real.log B * ((2 * R + 2) ^ d * u ^ ((d : ℝ) / α))
            ≤ Real.log B * ((2 * R + 2) ^ d * (C ^ ((d : ℝ) / α) * v ^ γ)) := by gcongr
          _ = Real.log B * ((2 * R + 2) ^ d * C ^ ((d : ℝ) / α)) * v ^ γ := by ring
      calc 1 + Real.log n ≤ 1 + (N * (2 * u + 2) +
            Real.log B * ((2 * R + 2) ^ d * u ^ ((d : ℝ) / α))) := by linarith
        _ ≤ v ^ γ + 4 * N * C * v ^ γ +
            Real.log B * ((2 * R + 2) ^ d * C ^ ((d : ℝ) / α)) * v ^ γ := by linarith
        _ = K * v ^ γ := by rw [hKdef]; ring
    have hne : bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) hN
    have hle : (bracketingNumber (L2Admissible P) (l2BracketSize P)
        (ENNReal.ofReal ε) 𝓗).toNat ≤ n := by
      have := ENat.toNat_le_toNat hN (ENat.natCast_ne_top n)
      simpa using this
    have hlog' : Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
        (ENNReal.ofReal ε) 𝓗).toNat : ℝ) ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos (bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal ε) 𝓗).toNat with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    simp only [entropyIntegrand, hne, ite_false]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvsq : √(v ^ γ) = r ^ (γ / 2) * ε ^ (-(γ / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), hvdef,
        Real.div_rpow hr.le hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
      ring_nf
    calc √(1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal ε) 𝓗).toNat : ℝ))
        ≤ √(K * v ^ γ) := Real.sqrt_le_sqrt (by linarith)
      _ = √K * (r ^ (γ / 2) * ε ^ (-(γ / 2))) := by
          rw [Real.sqrt_mul (by linarith), hvsq]
      _ = √K * r ^ (γ / 2) * ε ^ (-(γ / 2)) := by ring
  have hmeasε : Measurable fun ε : ℝ => ENNReal.ofReal (ε ^ (-(γ / 2))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 r, entropyIntegrand
        (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗)
      ≤ ∫⁻ ε in Ioc 0 r, ENNReal.ofReal (√K * r ^ (γ / 2)) *
          ENNReal.ofReal (ε ^ (-(γ / 2))) := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (√K * r ^ (γ / 2)) * ENNReal.ofReal (r ^ (1 - γ / 2) / (1 - γ / 2)) := by
        rw [lintegral_const_mul _ hmeasε, lintegral_Ioc_rpow_neg (by linarith) hr.le]
    _ = ENNReal.ofReal (jetEntropyConst d m α R * r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpos : 0 < 1 - γ / 2 := by linarith
        simp only [jetEntropyConst]
        rw [← hγdef, ← hCdef, ← hKdef]
        field_simp
        rw [← Real.rpow_add hr, show γ / 2 + (2 - γ) / 2 = 1 by ring, Real.rpow_one]

/-! ### Example 2.10.28 -/

/-- The cell of a partition containing `x` (the least index). -/
noncomputable def partitionIndex {X : ℕ → Set (Fin d → ℝ)} (hcov : ⋃ j, X j = univ)
    (x : Fin d → ℝ) : ℕ := by
  classical
  exact Nat.find (mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ j, X j))

theorem mem_partitionIndex {X : ℕ → Set (Fin d → ℝ)} (hcov : ⋃ j, X j = univ)
    (x : Fin d → ℝ) : x ∈ X (partitionIndex hcov x) := by
  classical
  unfold partitionIndex
  convert Nat.find_spec (mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ j, X j))

theorem partitionIndex_eq {X : ℕ → Set (Fin d → ℝ)} (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) {j : ℕ} {x : Fin d → ℝ} (hx : x ∈ X j) :
    partitionIndex hcov x = j := by
  by_contra h
  exact (hdisj h).le_bot ⟨mem_partitionIndex hcov x, hx⟩

theorem measurable_partitionIndex {X : ℕ → Set (Fin d → ℝ)} (hXm : ∀ j, MeasurableSet (X j))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ j, X j = univ) :
    Measurable (partitionIndex hcov) := by
  refine measurable_to_countable' fun j => ?_
  have : partitionIndex hcov ⁻¹' {j} = X j := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => h ▸ mem_partitionIndex hcov x, partitionIndex_eq hdisj hcov⟩
  rw [this]; exact hXm j

/-- **Example 2.10.28** (smooth functions, p. 293), for jet classes. Let `ℝ^d = ⋃ⱼ 𝒳ⱼ` be a
measurable partition into preconnected cells contained in boxes `cⱼ + [−R, R]^d` of a common size,
`m < α` with `α > d/2`, and `Mⱼ ≥ 0` with `∑ⱼ Mⱼ P(𝒳ⱼ)^{1/2} < ∞`. Then every class `𝓕` of
measurable functions whose members lie in `jetClass 𝒳ⱼ m α Mⱼ Mⱼ` for every `j` satisfies
`IsDonskerL2 P 𝓕`.

Proof (the book's): the envelope `F = ∑ⱼ Mⱼ 1_{𝒳ⱼ}` has `‖F 1_{𝒳ⱼ}‖_{P,2} = Mⱼ P(𝒳ⱼ)^{1/2}`; with
`rⱼ = Mⱼ P(𝒳ⱼ)^{1/2} + 2^{−j}` the bracketing integrals satisfy `J̃_[](rⱼ, 𝓕ⱼ, L₂(P)) ≤ C rⱼ`
with `C` independent of `j` (`l2BracketingIntegral_indicator_jetClass_le`, the entropy estimate
of Theorem 2.7.1), and `∑ⱼ rⱼ < ∞`; Theorem 2.10.27 with the maximal inequality of
Theorem 2.14.16 (`isDonskerL2_of_partition_uniformBracketing`) concludes.

Deviations: the cells need only be preconnected (the book: convex with nonempty interior), but
they and the members of `𝓕` are assumed measurable (a convex set need not be Borel, and the
book does not state measurability), and the class is described by jets (see
`isDonskerL2_holderPartition` for Hölder balls). The book's hypothesis
`f|𝒳ⱼ ∈ C^α(𝒳ⱼ)_{Mⱼ}` implies the jet hypothesis with constant `(d + 1)^m Mⱼ` by Taylor's
theorem; on open convex sets this is `holderBall_subset_jetClass`, and for convex cells with
nonempty interior (such as half-open cubes) and functions continuous on the cell it is
`jetClass_of_continuousOn_of_holderBall_interior`
(`EmpiricalProcess.Donsker.SmoothPartitionInterior`). -/
theorem isDonskerL2_jetPartition (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    {X : ℕ → Set (Fin d → ℝ)} (hXm : ∀ j, MeasurableSet (X j))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ j, X j = univ)
    (hXc : ∀ j, IsPreconnected (X j)) {c : ℕ → Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hXR : ∀ j, ∀ x ∈ X j, ∀ i, |x i - c j i| ≤ R) {m : ℕ} {α : ℝ} (hα : (m : ℝ) < α)
    (hdα : (d : ℝ) < 2 * α) {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j)
    (hsum : Summable fun j => M j * √(P (X j)).toReal) {𝓕 : Set ((Fin d → ℝ) → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f) (h𝓕 : ∀ f ∈ 𝓕, ∀ j, f ∈ jetClass (X j) m α (M j) (M j)) :
    IsDonskerL2 P 𝓕 := by
  set F : (Fin d → ℝ) → ℝ := fun x => M (partitionIndex hcov x) with hFdef
  have hFm : Measurable F := measurable_from_nat.comp (measurable_partitionIndex hXm hdisj hcov)
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x := by
    intro f hf x
    obtain ⟨J, h0, hb, -⟩ := h𝓕 f hf (partitionIndex hcov x)
    rw [← h0 x (mem_partitionIndex hcov x)]
    exact hb 0 (Nat.zero_le _) _ x (mem_partitionIndex hcov x)
  have hFX : ∀ j, (X j).indicator F = (X j).indicator fun _ => M j := by
    intro j
    funext x
    by_cases hx : x ∈ X j
    · simp only [indicator_of_mem hx, hFdef, partitionIndex_eq hdisj hcov hx]
    · simp only [indicator_of_notMem hx]
  set r : ℕ → ℝ := fun j => M j * √(P (X j)).toReal + (1 / 2 : ℝ) ^ j with hrdef
  have hr : ∀ j, 0 < r j := fun j => by
    have := hM j
    positivity
  have hsr : ∀ j, M j * √(P (X j)).toReal ≤ r j := fun j => by
    simp only [hrdef]
    have : (0 : ℝ) < (1 / 2) ^ j := by positivity
    linarith
  refine isDonskerL2_of_partition_uniformBracketing hXm hdisj hcov hm hFm hF hr (fun j => ?_)
    (C := jetEntropyConst d m α R) (fun j => ?_) (hsum.add summable_geometric_two)
  · rw [hFX j]
    refine (eLpNorm_indicator_const_le (M j) 2 (hXm j).nullMeasurableSet).trans ?_
    rw [rpow_measure_eq_ofReal_toReal, Real.eNorm_eq_ofReal (hM j),
      ← ENNReal.ofReal_mul (hM j)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hsr j))
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  · exact l2BracketingIntegral_indicator_jetClass_le P (hXm j) (hXc j) hR (hXR j) hα hdα (hM j)
      (fun f hf => h𝓕 f hf j) (fun f hf => (hm f hf).indicator (hXm j)) (hr j) (hsr j)

/-- **Example 2.10.28** (smooth functions, p. 293), for Hölder balls. Let `ℝ^d = ⋃ⱼ 𝒳ⱼ` be a
measurable partition into convex cells contained in boxes `cⱼ + [−R, R]^d`, let `Uⱼ ⊇ 𝒳ⱼ` be open
convex sets, `m < α` any natural number with `α > d/2` (`m = α̲` is the book's case), and
`Mⱼ ≥ 0` with `∑ⱼ Mⱼ P(𝒳ⱼ)^{1/2} < ∞`. Then every class `𝓕` of measurable functions whose
members lie in the Hölder ball `holderBall Uⱼ m α Mⱼ Mⱼ` for every `j` satisfies
`IsDonskerL2 P 𝓕`.

Deviations: the book asks `f|𝒳ⱼ ∈ C^α(𝒳ⱼ)_{Mⱼ}` (derivatives on the interior of `𝒳ⱼ`); here the
Hölder bounds are asked on open convex neighbourhoods `Uⱼ ⊇ 𝒳ⱼ` (which may overlap), since the
Taylor expansions are used at all points of the cells; the Hölder ball is the library's
(`holderBall`: sup norm, separate bounds `M`, `L`, here both `Mⱼ`). Through
`holderBall_subset_jetClass` this is `isDonskerL2_jetPartition` with `(d + 1)^m Mⱼ`.

Since every point of `ℝ^d` lies in some open `Uⱼ`, the hypothesis forces every `f ∈ 𝓕` to be
`C^m` on all of `ℝ^d`; this form therefore excludes functions that are discontinuous across cell
boundaries, which `isDonskerL2_jetPartition` and the book's form
`isDonskerL2_holderInteriorPartition` allow. -/
theorem isDonskerL2_holderPartition (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    {X U : ℕ → Set (Fin d → ℝ)} (hXm : ∀ j, MeasurableSet (X j))
    (hdisj : Pairwise (Function.onFun Disjoint X)) (hcov : ⋃ j, X j = univ)
    (hXc : ∀ j, Convex ℝ (X j)) (hXU : ∀ j, X j ⊆ U j) (hU : ∀ j, IsOpen (U j))
    (hUc : ∀ j, Convex ℝ (U j)) {c : ℕ → Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hXR : ∀ j, ∀ x ∈ X j, ∀ i, |x i - c j i| ≤ R) {m : ℕ} {α : ℝ} (hα : (m : ℝ) < α)
    (hdα : (d : ℝ) < 2 * α) {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j)
    (hsum : Summable fun j => M j * √(P (X j)).toReal) {𝓕 : Set ((Fin d → ℝ) → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f) (h𝓕 : ∀ f ∈ 𝓕, ∀ j, f ∈ holderBall (U j) m α (M j) (M j)) :
    IsDonskerL2 P 𝓕 := by
  have hd1 : (1 : ℝ) ≤ (d + 1) ^ m := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  refine isDonskerL2_jetPartition P hXm hdisj hcov (fun j => (hXc j).isPreconnected) hR hXR
    hα hdα (M := fun j => (d + 1) ^ m * M j) (fun j => by have := hM j; positivity) ?_ hm
    (fun f hf j => ?_)
  · simpa only [mul_assoc] using hsum.mul_left (((d : ℝ) + 1) ^ m)
  · refine jetClass_mono (hXU j) ?_ le_rfl
      (holderBall_subset_jetClass (hU j) (hUc j) hα (hM j) (h𝓕 f hf j))
    nlinarith [hM j]

/-! ### A genuine instance of Example 2.10.28 -/

/-- The unit cells `{x ∈ ℝ¹ : zⱼ ≤ x₀ < zⱼ + 1}`, `zⱼ` an enumeration of `ℤ`. -/
def intCell (j : ℕ) : Set (Fin 1 → ℝ) :=
  (fun x => x 0) ⁻¹' Ico ((Equiv.intEquivNat.symm j : ℤ) : ℝ) ((Equiv.intEquivNat.symm j : ℤ) + 1)

theorem mem_intCell_iff {j : ℕ} {x : Fin 1 → ℝ} :
    x ∈ intCell j ↔ ⌊x 0⌋ = Equiv.intEquivNat.symm j := by
  rw [Int.floor_eq_iff]
  rfl

/-- The law `∑ₖ 2^{−k−1} δₖ` on `ℝ¹`. -/
noncomputable def geometricPointMassesLine : Measure (Fin 1 → ℝ) :=
  geometricPointMasses.map fun t _ => t

theorem measurable_const_fun_fin_one : Measurable fun t : ℝ => fun _ : Fin 1 => t :=
  Measurable.of_eval fun _ => measurable_id

instance : IsProbabilityMeasure geometricPointMassesLine :=
  (Measure.isProbabilityMeasure_map_iff measurable_const_fun_fin_one.aemeasurable).2
    inferInstance

/-- The cell `[z, z + 1)` carries the atom `z` only when `z ≥ 0`. -/
theorem geometricPointMasses_Ico_le (z : ℤ) :
    geometricPointMasses (Ico (z : ℝ) (z + 1)) ≤
      if 0 ≤ z then (2⁻¹ : ℝ≥0∞) ^ (z.toNat + 1) else 0 := by
  have hmem : ∀ k : ℕ, ((k : ℝ) ∈ Ico (z : ℝ) (z + 1)) → (k : ℤ) = z := by
    intro k hk
    have h1 : (z : ℝ) ≤ ((k : ℤ) : ℝ) := by simpa using hk.1
    have h2 : ((k : ℤ) : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; simpa using hk.2
    have h1' : z ≤ (k : ℤ) := by exact_mod_cast h1
    have h2' : (k : ℤ) < z + 1 := by exact_mod_cast h2
    omega
  rw [geometricPointMasses, Measure.sum_apply _ measurableSet_Ico]
  split_ifs with hz
  · rw [tsum_eq_single z.toNat]
    · rw [Measure.smul_apply, smul_eq_mul]
      calc (2⁻¹ : ℝ≥0∞) ^ (z.toNat + 1) * Measure.dirac ((z.toNat : ℕ) : ℝ) _
          ≤ (2⁻¹ : ℝ≥0∞) ^ (z.toNat + 1) * 1 := by gcongr; exact prob_le_one
        _ = _ := mul_one _
    · intro k hk
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico,
        indicator_of_notMem, mul_zero]
      intro h
      exact hk (by have := hmem k h; omega)
  · refine le_of_eq (ENNReal.tsum_eq_zero.2 fun k => ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico,
      indicator_of_notMem, mul_zero]
    intro h
    have := hmem k h
    omega

theorem geometricPointMassesLine_intCell (j : ℕ) :
    geometricPointMassesLine (intCell j) =
      geometricPointMasses (Ico ((Equiv.intEquivNat.symm j : ℤ) : ℝ)
        ((Equiv.intEquivNat.symm j : ℤ) + 1)) := by
  rw [geometricPointMassesLine, intCell, Measure.map_apply measurable_const_fun_fin_one
    (measurableSet_Ico.preimage (measurable_pi_apply 0))]
  rfl

/-- The weights `|zⱼ| + 2` of the instance. -/
noncomputable def intCellWeight (j : ℕ) : ℝ := |((Equiv.intEquivNat.symm j : ℤ) : ℝ)| + 2

theorem summable_intCellWeight :
    Summable fun j => intCellWeight j * √(geometricPointMassesLine (intCell j)).toReal := by
  set g : ℤ → ℝ := fun z => (|(z : ℝ)| + 2) *
    √(geometricPointMasses (Ico (z : ℝ) (z + 1))).toReal with hgdef
  have hfun : (fun j => intCellWeight j * √(geometricPointMassesLine (intCell j)).toReal) =
      g ∘ Equiv.intEquivNat.symm := by
    funext j
    simp only [Function.comp_apply, hgdef, intCellWeight, geometricPointMassesLine_intCell]
  rw [hfun, Equiv.summable_iff]
  have hnn : ∀ z, 0 ≤ g z := fun z => by positivity
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have hs : Summable fun n : ℕ => (n : ℝ) ^ 1 * (3 / 4 : ℝ) ^ n + 2 * (3 / 4 : ℝ) ^ n :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)).add
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun n => hnn n) (fun n => ?_) hs
    have hle := geometricPointMasses_Ico_le (n : ℤ)
    simp only [Nat.cast_nonneg, ite_true, Int.toNat_natCast] at hle
    have htr : (geometricPointMasses (Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1))).toReal ≤
        (1 / 2 : ℝ) ^ (n + 1) := by
      refine (ENNReal.toReal_mono (by simp) hle).trans (le_of_eq ?_)
      rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have hsq : √(geometricPointMasses (Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1))).toReal ≤
        (3 / 4 : ℝ) ^ n := by
      calc √(geometricPointMasses (Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1))).toReal
          ≤ √((1 / 2 : ℝ) ^ (n + 1)) := Real.sqrt_le_sqrt htr
        _ ≤ √(((3 / 4 : ℝ) ^ n) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            rw [← pow_mul, pow_succ]
            calc (1 / 2 : ℝ) ^ n * (1 / 2) ≤ (1 / 2 : ℝ) ^ n := by
                  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
                  nlinarith
              _ ≤ ((3 / 4 : ℝ) ^ 2) ^ n := by gcongr; norm_num
              _ = (3 / 4 : ℝ) ^ (n * 2) := by rw [← pow_mul, mul_comm]
        _ = (3 / 4 : ℝ) ^ n := Real.sqrt_sq (by positivity)
    simp only [hgdef, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), pow_one]
    calc ((n : ℝ) + 2) * √(geometricPointMasses (Ico ((n : ℤ) : ℝ) ((n : ℤ) + 1))).toReal
        ≤ ((n : ℝ) + 2) * (3 / 4 : ℝ) ^ n := by
          gcongr
      _ = (n : ℝ) * (3 / 4 : ℝ) ^ n + 2 * (3 / 4 : ℝ) ^ n := by ring
  · have h0 : ∀ n : ℕ, g (-(n + 1 : ℤ)) = 0 := by
      intro n
      have hle := geometricPointMasses_Ico_le (-(n + 1 : ℤ))
      simp only [show ¬ ((0 : ℤ) ≤ -(n + 1 : ℤ)) by omega, ite_false, nonpos_iff_eq_zero] at hle
      simp only [hgdef]
      rw [show ((-(n + 1 : ℤ) : ℤ) : ℝ) = -((n : ℝ) + 1) by push_cast; ring] at hle ⊢
      rw [hle]
      simp
    simp only [h0]
    exact summable_zero

/-- The members of the instance: `x ↦ t x₀`, `|t| ≤ 1`, with the jet `(t x₀, t)` (`m = 1`,
`α = 2`). -/
theorem smul_coord_mem_jetClass_intCell {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) :
    (fun x : Fin 1 → ℝ => t * x 0) ∈
      jetClass (intCell j) 1 2 (intCellWeight j) (intCellWeight j) := by
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ)
  have hM1 : 1 ≤ intCellWeight j := by
    have := abs_nonneg z
    simp only [intCellWeight]; linarith
  refine ⟨fun n _ x => if n = 0 then t * x 0 else t, fun x _ => rfl, ?_, ?_⟩
  · intro n hn c x hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    · simp only [ite_true]
      have hx' : z ≤ x 0 ∧ x 0 < z + 1 := hx
      have : |x 0| ≤ |z| + 1 := by
        rw [abs_le]; constructor <;> cases abs_cases z <;> linarith
      rw [abs_mul]
      calc |t| * |x 0| ≤ 1 * (|z| + 1) := by gcongr
        _ ≤ intCellWeight j := by simp only [intCellWeight]; linarith
    · simp only [one_ne_zero, ite_false]
      linarith
  · intro k hk a x _ y _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simp [jetTaylor, Finset.sum_range_succ]
      rw [show t * y 0 - (t * x 0 + (y 0 - x 0) * t) = 0 by ring, abs_zero]
      positivity
    · simp [jetTaylor]
      positivity

/-- **Example 2.10.28, a genuine instance.** On `ℝ¹` with the unit cells `[zⱼ, zⱼ + 1)` and the law
`P = ∑ₖ 2^{−k−1} δₖ`, the class of measurable `f` whose restriction to every cell is in the jet
class of order `α = 2` (`m = 1`) with bounds `Mⱼ = |zⱼ| + 2` is `P`-Donsker; it contains the
functions `x ↦ t x₀`, `|t| ≤ 1` (`smul_coord_mem_jetClass_intCell`), and its envelope is
unbounded. -/
theorem isDonskerL2_intCell_example :
    IsDonskerL2 geometricPointMassesLine
      {f | Measurable f ∧ ∀ j, f ∈ jetClass (intCell j) 1 2 (intCellWeight j)
        (intCellWeight j)} := by
  refine isDonskerL2_jetPartition geometricPointMassesLine (X := intCell)
    (fun j => measurableSet_Ico.preimage (measurable_pi_apply 0)) ?_ ?_ ?_
    (c := fun j _ => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) zero_le_one ?_
    (by norm_num) (by norm_num) (fun j => by simp only [intCellWeight]; positivity)
    summable_intCellWeight (fun f hf => hf.1) (fun f hf => hf.2)
  · intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    rw [mem_intCell_iff] at hi hj
    exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨Equiv.intEquivNat ⌊x 0⌋, ?_⟩
    rw [mem_intCell_iff, Equiv.symm_apply_apply]
  · intro j
    refine (Convex.isPreconnected ?_)
    exact (convex_Ico _ _).is_linear_preimage (f := fun x : Fin 1 → ℝ => x 0)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear
  · intro j x hx i
    rw [Fin.fin_one_eq_zero i]
    have hx' := hx
    simp only [intCell, mem_preimage, mem_Ico] at hx'
    rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]

end EmpiricalProcess
