/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialConverse
import EmpiricalProcess.Donsker.CharacterizationMeanPointwise
import EmpiricalProcess.Maximal.OuterOttaviani
import EmpiricalProcess.Probability.ConverseCLT
import EmpiricalProcess.Symmetrization.MomentConvergence
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Theorem 2.12.1 for arbitrary Donsker classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1
"Sequential Empirical Process" (pp. 316–318). For i.i.d. `X₀, X₁, …` with law `P` (the
coordinates of `(𝒳^∞, P^∞)`) the sequential empirical process is
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)`, `(s, f) ∈ [0, 1] × 𝓕`. A class is
functionally Donsker if `ℤₙ` converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight limit (p. 317).
Theorem 2.12.1 (p. 317): a class of measurable functions is functionally Donsker if and only if
it is Donsker.

This file proves the theorem in the book's generality: `𝓕` is an arbitrary `P`-Donsker class
(`IsDonsker`, p. 130) of measurable functions, with no pointwise separability, envelope or moment
hypothesis. Nonmeasurable suprema are handled, as in the book, by Ottaviani's inequality for
outer probabilities (Proposition A.1.1, p. 595, `measure_lt_sup_le_two_mul_outer`).

## Main results

* `IsFunctionalDonsker`: the book's definition (p. 317), with the paths bounded through the
  standing assumption `sup_f |f(x) − Pf| < ∞` (p. 130), and `seqEmpProcLInfOf`, the process in
  `ℓ^∞([0, 1] × 𝓕)` under that assumption alone.
* `isFunctionalDonsker_iff_isDonsker`: **Theorem 2.12.1**, both directions, for every class of
  measurable functions. `IsFunctionalDonsker.isDonsker` ("functionally Donsker ⇒ Donsker") needs
  no measurability.
* `IsDonsker.exists_weakConv_seqEmpProcLInfOf`: "Donsker ⇒ functionally Donsker" with the limit
  identified: tight, with the Kiefer–Müller marginals (covariance `(s ∧ t)(Pfg − PfPg)`).
* `IsDonskerL2.exists_weakConv_seqEmpProcLInf_of_integrable`: the library's `IsDonskerL2` form
  with an integrable envelope, without the pointwise separability hypothesis of
  `IsDonskerL2.exists_weakConv_seqEmpProcLInf`.
* Non-vacuity: `exists_weakConv_seqEmpProcLInfOf_halfStepClass`. The half-value steps
  `x ↦ (1 + sign(x − μ))/2` form a Donsker class that is not pointwise separable for any
  atomless law (`not_isPointwiseSeparable_halfStepClass`); the limit is not degenerate
  (`kieferMullerCov_halfStep_pos`). Also `isFunctionalDonsker_of_l2BracketingIntegral`.

Ingredients, each of independent use:
* `canonLaw_preimage_seqShift_le`: `P*(θ_k⁻¹ A) ≤ P*(A)` for the shift `θ_k` of `𝒳^∞` and an
  arbitrary set `A` (stationarity of outer probabilities, in the direction needed).
* `eventually_canonLaw_exists_supNorm_sum_le`: Ottaviani's inequality for normalized partial sums
  `∑_{i<k} φ(Xᵢ)` of an arbitrary map `φ : 𝒳 → (D → ℝ)`, with the denominator controlled by the
  long and the short tails.
* `IsDonsker.tendsto_canonLaw_lt_centeredSup`: `P*(‖f − Pf‖_𝓕(X₀) > t) → 0` for a Donsker class.
* `IsDonsker.eventually_canonLaw_centeredPartialSum_le`: the partial-sum modulus (the second term
  of (2.12.2)) in outer probability.
* `partitionCondition_seqEmpProcLInfOf`: the finite-approximation condition (1.5.5) of
  Theorem 1.5.6.

## Deviations from the book

* **Semimetric.** The book's semimetric on `𝓕` is `ρ_P` (p. 317); here it enters through its
  square `Var_P(f − g)` (`IsDonsker.variance_net_and_equicontinuous`, Theorem 1.5.7). Since
  `ℤₙ(s, f)` depends on `f` only through `f − Pf`, no bound on the means is needed (the library's
  `IsDonskerL2` uses the `L₂(P)` semimetric and needs one, see `IsDonsker.isDonskerL2`).
* **Denominators.** The book bounds the terms of Ottaviani's denominator for `k ≤ n₀` "with the
  help of an envelope function `F`" and `2n₀PF`, which presupposes `PF < ∞` for a measurable
  envelope. A Donsker class need not have one: the constants `{c : c ∈ ℝ}` form a Donsker
  class (`𝔾ₙ ≡ 0`) with no finite envelope; for the differences in `𝓕_δ` the relevant envelope
  is `2‖f − Pf‖_𝓕`. Here the short tails are bounded through `P*(‖f − Pf‖_𝓕(X₀) > t) → 0`, which
  holds for every Donsker class (`IsDonsker.tendsto_canonLaw_lt_centeredSup`, a weak form of
  Lemma 2.3.9, p. 177); pointwise finiteness alone would not suffice for outer probabilities.
* **Stationarity.** Tails `∑_{k ≤ i < n}` are compared with initial segments through
  `P*(θ_k⁻¹ A) ≤ P*(A)`; the book uses stationarity implicitly.
* **Time increments and tightness** are as in `EmpiricalProcess.Donsker.Sequential`: truncation
  and Hoeffding's inequality on blocks instead of the moments of the Brownian bridge
  (Proposition A.2.3), and Theorem 1.5.6 with a finite cover of `[0, 1] × 𝓕` instead of the
  addendum of Theorem 1.5.7.
* **Underlying space.** The statements are on the canonical space `(𝒳^∞, P^∞)`, the book's
  setting (p. 131). The form on an arbitrary probability space with i.i.d. `Xᵢ`, for every
  nonempty Donsker class of measurable functions, is
  `IsDonsker.exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep` in
  `EmpiricalProcess.Statistics.SequentialGeneralSpace`; the transfer uses only
  `μ*(T⁻¹ A) ≤ P^∞*(A)` for `T(ω) = (Xᵢ(ω))ᵢ` and needs no perfectness of `T`.
* **Measurability.** "Donsker ⇒ functionally Donsker" uses measurability of the members (for the
  marginals and for `𝓕 ⊆ L₂(P)`), as in the book's statement.
  `IsDonsker.exists_weakConv_seqEmpProcLInfOf` assumes `𝓕` nonempty; the empty class is handled
  separately (`isFunctionalDonsker_of_isEmpty`).

## Related

* The description of the limit as a version with uniformly continuous paths (p. 317), for the
  intrinsic and the natural semimetric, is in
  `EmpiricalProcess.Donsker.SequentialContinuousVersion`
  (`IsDonsker.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Stationarity for outer probabilities -/

section Shift

/-- The shift `ω ↦ (ω_k, ω_{k+1}, …)` of a sequence. -/
def seqShift (k : ℕ) (ω : ℕ → 𝒳) : ℕ → 𝒳 := fun i => ω (k + i)

theorem measurable_seqShift (k : ℕ) : Measurable (seqShift (𝒳 := 𝒳) k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (k + i)

/-- The shift preserves `P^∞`. -/
theorem map_seqShift_canonLaw (k : ℕ) : (canonLaw P).map (seqShift k) = canonLaw P :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) (f := fun i => k + i)
    fun i j h => by simpa using h

/-- **Stationarity of outer probabilities, one inequality**: for an arbitrary (not necessarily
measurable) set `A ⊆ 𝒳^∞`, `P*(θ_k⁻¹ A) ≤ P*(A)` for the shift `θ_k`. -/
theorem canonLaw_preimage_seqShift_le (k : ℕ) (A : Set (ℕ → 𝒳)) :
    canonLaw P (seqShift k ⁻¹' A) ≤ canonLaw P A :=
  (Measure.le_map_apply (measurable_seqShift k).aemeasurable A).trans_eq
    (by rw [map_seqShift_canonLaw])

end Shift

/-! ### Ottaviani's inequality for normalized partial sums of nonmeasurable processes -/

section Maximal

omit [MeasurableSpace 𝒳] in
theorem supNorm_sum_le {D : Type*} (φ : ℕ → D → ℝ) (s : Finset ℕ) :
    supNorm (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, supNorm (φ i) :=
  Finset.le_sum_of_subadditive supNorm isNormLike_supNorm.map_zero.le isNormLike_supNorm.add_le _ _

/-- **A maximal inequality for normalized partial sums of possibly nonmeasurable i.i.d.
processes** (the second term of (2.12.2) in the proof of Theorem 2.12.1, p. 318, through
Ottaviani's inequality, Proposition A.1.1, p. 595, for outer probabilities). Let `φ : 𝒳 → (D → ℝ)`
be arbitrary (no measurability) and `Sₖ(ω) = ∑_{i<k} φ(ωᵢ)` on `(𝒳^∞, P^∞)`. Suppose that
`P*(‖Sₙ‖ > ε√n/2) ≤ η` eventually, `P*(‖S_m‖ > ε√m/2) ≤ 1/2` eventually, and
`P*(‖φ(ω₀)‖ > t) → 0` as `t → ∞`. Then `P*(max_{k ≤ n} ‖Sₖ‖ > ε√n) ≤ 2η` eventually. -/
theorem eventually_canonLaw_exists_supNorm_sum_le {D : Type*} (φ : 𝒳 → D → ℝ) {ε : ℝ}
    (hε : 0 < ε) {η : ℝ≥0∞}
    (hnum : ∀ᶠ n : ℕ in atTop, canonLaw P {ω | ENNReal.ofReal (ε / 2 * √(n : ℝ)) <
      supNorm (∑ i ∈ range n, φ (ω i))} ≤ η)
    (hden : ∀ᶠ m : ℕ in atTop, canonLaw P {ω | ENNReal.ofReal (ε / 2 * √(m : ℝ)) <
      supNorm (∑ i ∈ range m, φ (ω i))} ≤ 2⁻¹)
    (htail : Tendsto (fun t : ℝ => canonLaw P {ω | ENNReal.ofReal t < supNorm (φ (ω 0))})
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, canonLaw P {ω | ∃ k ≤ n, ENNReal.ofReal (ε * √(n : ℝ)) <
      supNorm (∑ i ∈ range k, φ (ω i))} ≤ 2 * η := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hden
  set B : ℝ → Set (ℕ → 𝒳) := fun t => {ω | ENNReal.ofReal t < supNorm (φ (ω 0))} with hBdef
  -- the short tails
  have hshort : ∀ᶠ n : ℕ in atTop,
      (n0 : ℝ≥0∞) * canonLaw P (B (ε * √(n : ℝ) / (2 * (n0 + 1)))) ≤ 2⁻¹ := by
    have hlim : Tendsto (fun n : ℕ => ε * √(n : ℝ) / (2 * (n0 + 1))) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hε).atTop_div_const (by positivity)
    have h0 : Tendsto (fun n : ℕ => (n0 : ℝ≥0∞) *
        canonLaw P (B (ε * √(n : ℝ) / (2 * (n0 + 1))))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (htail.comp hlim) (Or.inr (ENNReal.natCast_ne_top n0))
      simpa using this
    exact (h0.eventually (eventually_le_nhds (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)))
  filter_upwards [hnum, hshort, eventually_ge_atTop 1] with n hnum hshort hn1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  set c : ℝ := ε * √(n : ℝ) with hcdef
  have hc : 0 < c := mul_pos hε hsn
  have hc2 : 0 < c / 2 := half_pos hc
  set Y : ℕ → (ℕ → 𝒳) → (D → ℝ) := fun i ω => φ (ω i) with hYdef
  have hY : ∀ i, DependsOn (Y i) {c : ℕ | id c = i} := fun i x y h => by
    show φ (x i) = φ (y i)
    rw [h i rfl]
  have hsum : ∀ (a b : ℕ) (ω : ℕ → 𝒳), ∑ i ∈ Ico a b, Y i ω =
      ∑ i ∈ range (b - a), φ (seqShift a ω i) := fun a b ω => by
    rw [Finset.sum_Ico_eq_sum_range]
    rfl
  -- the denominator
  have hden' : ∀ k ∈ Icc 1 n, Measure.infinitePi (fun _ : ℕ => P)
      {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + k) (0 + n), Y i ω)} ≤ 2⁻¹ := by
    intro k _
    set m := n - k with hmdef
    have hset : {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + k) (0 + n), Y i ω)} =
        seqShift k ⁻¹' {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ range m, φ (ω i))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, zero_add, hsum]
      exact Iff.rfl
    refine (canonLaw_preimage_seqShift_le (P := P) k _).trans_eq' (by rw [hset]) |>.trans ?_
    by_cases hm0 : n0 ≤ m
    · refine le_trans (measure_mono ?_) (hn0 m hm0)
      intro ω hω
      change ENNReal.ofReal (c / 2) < _ at hω
      show ENNReal.ofReal (ε / 2 * √(m : ℝ)) < _
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hω
      have hmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k)
      rw [hcdef]
      nlinarith
    · push Not at hm0
      set t : ℝ := c / (2 * (n0 + 1)) with htdef
      have ht0 : 0 ≤ t := by positivity
      have hincl : {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ range m, φ (ω i))} ⊆
          ⋃ i ∈ range m, seqShift i ⁻¹' B t := by
        intro ω hω
        by_contra hcon
        simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hcon
        have hle : ∀ i ∈ range m, supNorm (φ (ω i)) ≤ ENNReal.ofReal t := fun i hi => by
          have := hcon i hi
          simp only [hBdef, Set.mem_ofPred_eq, not_lt, seqShift, add_zero] at this
          exact this
        have h1 : supNorm (∑ i ∈ range m, φ (ω i)) ≤ ENNReal.ofReal (m * t) := by
          refine (supNorm_sum_le (fun i => φ (ω i)) _).trans ?_
          refine (Finset.sum_le_sum hle).trans_eq ?_
          rw [Finset.sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        have h2 : (m : ℝ) * t ≤ c / 2 := by
          rw [htdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (m : ℝ) ≤ n0 + 1 := by exact_mod_cast (hm0.le.trans (Nat.le_succ n0))
          nlinarith
        exact absurd hω (not_lt.2 (h1.trans (ENNReal.ofReal_le_ofReal h2)))
      calc canonLaw P {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ range m, φ (ω i))}
          ≤ ∑ i ∈ range m, canonLaw P (seqShift i ⁻¹' B t) :=
            (measure_mono hincl).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _i ∈ range m, canonLaw P (B t) :=
            Finset.sum_le_sum fun i _ => canonLaw_preimage_seqShift_le i _
        _ = m * canonLaw P (B t) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ n0 * canonLaw P (B t) := by gcongr
        _ ≤ 2⁻¹ := hshort
  have hott := measure_lt_sup_le_two_mul_outer (P := fun _ : ℕ => P) isNormLike_supNorm hY 0 n
    (ENNReal.ofReal (c / 2)) (ENNReal.ofReal (c / 2)) hden'
  refine (measure_mono ?_).trans (hott.trans ?_)
  · rintro ω ⟨k, hkn, hk⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk
        simp [isNormLike_supNorm.map_zero] at hk
      · exact h
    simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_add hc2.le hc2.le, add_halves]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun k => supNorm (∑ i ∈ Ico 0 (0 + k), Y i ω))
      (mem_Icc.2 ⟨hk1, hkn⟩))
    rw [zero_add, ← Finset.range_eq_Ico]
    exact hk
  · gcongr
    refine (measure_mono fun ω hω => ?_).trans hnum
    show ENNReal.ofReal (ε / 2 * √(n : ℝ)) < _
    have hω' : ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + 0) (0 + n), Y i ω) := hω
    rw [zero_add, zero_add, ← Finset.range_eq_Ico] at hω'
    convert hω' using 2
    rw [hcdef]; ring

end Maximal

/-! ### The centered supremum of a Donsker class at one observation -/

section Tail

/-- **The envelope of a Donsker class is stochastically bounded at one observation**, in outer
probability: for a `P`-Donsker class `𝓕` (`IsDonsker`, p. 130, with no measurability),
`P*(‖f − Pf‖_𝓕(X₀) > t) → 0` as `t → ∞` on `(𝒳^∞, P^∞)`. This is the weak form of
Lemma 2.3.9 (p. 177) used in the denominator of Ottaviani's inequality in the proof of
Theorem 2.12.1 (p. 318). Pointwise finiteness alone does not give it (the outer measures of the
decreasing nonmeasurable sets `{‖f − Pf‖_𝓕 > t}` need not tend to zero); the proof uses
`f(X₀) − Pf = √n 𝔾ₙf − √(n−1) 𝔾'_{n−1}f`, where `𝔾'` is the empirical process of
`X₁, X₂, …`, the asymptotic tightness of `‖𝔾ₙ‖_𝓕`, and stationarity of outer probabilities
(`canonLaw_preimage_seqShift_le`). -/
theorem IsDonsker.tendsto_canonLaw_lt_centeredSup {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕) :
    Tendsto (fun t : ℝ => canonLaw P {ω | ENNReal.ofReal t < centeredSup P 𝓕 (ω 0)}) atTop
      (𝓝 0) := by
  obtain ⟨hB, ν, hν, -, hw⟩ := hD
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hw.exists_eventually_measure_lt_enorm_le (ENNReal.half_pos hε.ne')
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  filter_upwards [eventually_ge_atTop (2 * (M : ℝ) * √((N + 1 : ℕ) : ℝ))] with t ht
  have hincl : {ω | ENNReal.ofReal t < centeredSup P 𝓕 (ω 0)} ⊆
      {ω | (M : ℝ≥0∞) < ‖empProcLInfOf P hB (fun i : Fin (N + 1) => canonSample i ω)‖ₑ} ∪
      seqShift 1 ⁻¹'
        {ω | (M : ℝ≥0∞) < ‖empProcLInfOf P hB (fun i : Fin N => canonSample i ω)‖ₑ} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_lt] at hcon
    have hz1 : ‖empProcLInfOf P hB (fun i : Fin (N + 1) => canonSample i ω)‖ ≤ M := by
      have := eNorm_le_coe.1 hcon.1
      exact_mod_cast this
    have hz2 : ‖empProcLInfOf P hB (fun i : Fin N => canonSample i (seqShift 1 ω))‖ ≤ M := by
      have := eNorm_le_coe.1 hcon.2
      exact_mod_cast this
    have hf : ∀ f ∈ 𝓕, ‖f (ω 0) - ∫ y, f y ∂P‖ₑ ≤ ENNReal.ofReal t := by
      intro f hf
      have h1 := (abs_apply_le_norm _ ⟨f, hf⟩).trans hz1
      have h2 := (abs_apply_le_norm _ ⟨f, hf⟩).trans hz2
      rw [empProcLInfOf_apply] at h1 h2
      have e1 := empProc_eq_centeredPartialSum P f ω (N + 1)
      have e2 := empProc_eq_centeredPartialSum P f (seqShift 1 ω) N
      have hdec : centeredPartialSum P f ω (N + 1) =
          centeredPartialSum P f (seqShift 1 ω) N + (f (ω 0) - ∫ y, f y ∂P) := by
        simp only [centeredPartialSum, Finset.sum_range_succ', seqShift, add_comm 1]
      have hs1 : 0 < √((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hs2 : √(N : ℝ) ≤ √((N + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hc1 : |centeredPartialSum P f ω (N + 1)| ≤ M * √((N + 1 : ℕ) : ℝ) := by
        have : |empProc P f (fun i : Fin (N + 1) => ω i)| ≤ M := h1
        rw [e1, abs_mul, abs_inv, abs_of_pos hs1, inv_mul_le_iff₀ hs1] at this
        linarith
      have hc2 : |centeredPartialSum P f (seqShift 1 ω) N| ≤ M * √((N + 1 : ℕ) : ℝ) := by
        have : |empProc P f (fun i : Fin N => seqShift 1 ω i)| ≤ M := h2
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · subst h0
          simp [centeredPartialSum]
        have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
        rw [e2, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs] at this
        have := mul_le_mul_of_nonneg_left hs2 (NNReal.coe_nonneg M)
        linarith
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have : f (ω 0) - ∫ y, f y ∂P = centeredPartialSum P f ω (N + 1) -
          centeredPartialSum P f (seqShift 1 ω) N := by rw [hdec]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      linarith
    exact absurd hω (not_lt.2 (iSup₂_le hf))
  calc canonLaw P {ω | ENNReal.ofReal t < centeredSup P 𝓕 (ω 0)}
      ≤ ε / 2 + ε / 2 := by
        refine (measure_mono hincl).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
        · exact hN (N + 1) (Nat.le_succ N)
        · exact (canonLaw_preimage_seqShift_le 1 _).trans (hN N le_rfl)
    _ = ε := ENNReal.add_halves ε

end Tail

/-! ### The function direction for an arbitrary Donsker class -/

section FunctionDirection

/-- **The partial-sum modulus of a Donsker class** (the second term of (2.12.2) in the proof of
Theorem 2.12.1, p. 318), for an arbitrary `P`-Donsker class of measurable functions, with no
separability or measurability of the class: for every `ε, η > 0` there is `δ > 0` with, for all
large `n`,
`P*(max_{k ≤ n} sup_{f, g ∈ 𝓕, Var_P(f − g) < δ} |∑_{i<k} ((f − g)(Xᵢ) − P(f − g))| > ε√n) ≤ η`
on `(𝒳^∞, P^∞)`. The semimetric `ρ_P` enters through its square `Var_P(f − g)`.

As in the book, Ottaviani's inequality for outer probabilities (Proposition A.1.1, p. 595,
`eventually_canonLaw_exists_supNorm_sum_le`) reduces the maximum to `𝔾ₙ`; the numerator and the
long tails of the denominator are controlled by asymptotic `ρ_P`-equicontinuity
(`IsDonsker.variance_net_and_equicontinuous`, Theorem 1.5.7), and the short tails by the
envelope `‖f − Pf‖_𝓕` (`IsDonsker.tendsto_canonLaw_lt_centeredSup`). -/
theorem IsDonsker.eventually_canonLaw_centeredPartialSum_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, canonLaw P {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
      Var[f - g; P] < δ ∧ ε * √(n : ℝ) < |centeredPartialSum P (f - g) ω k|} ≤
      ENNReal.ofReal η := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  obtain ⟨-, haec⟩ := hD.variance_net_and_equicontinuous hFm hf2
  obtain ⟨δ1, hδ1, hev1⟩ := haec (ε / 2) (half_pos hε) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨δ2, hδ2, hev2⟩ := haec (ε / 2) (half_pos hε) 2⁻¹
    (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
  set δ := min δ1 δ2 with hδdef
  refine ⟨δ, lt_min hδ1 hδ2, ?_⟩
  set 𝓗 : Set (𝒳 → ℝ) := {h | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧ f - g = h} with h𝓗def
  set φ : 𝒳 → 𝓗 → ℝ := fun x h => (h : 𝒳 → ℝ) x - ∫ z, (h : 𝒳 → ℝ) z ∂P with hφdef
  have hsumφ : ∀ (ω : ℕ → 𝒳) (k : ℕ) (h : 𝓗),
      ∑ i ∈ range k, φ (ω i) h = centeredPartialSum P h ω k := fun _ _ _ => rfl
  -- the events of `𝔾ₙ` over `𝓗`
  have hG : ∀ {δ' : ℝ}, δ ≤ δ' → ∀ m : ℕ, {ω : ℕ → 𝒳 | ENNReal.ofReal (ε / 2 * √(m : ℝ)) <
      supNorm (∑ i ∈ range m, φ (ω i))} ⊆ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ' ∧
        ε / 2 < |empProc P (f - g) (fun i : Fin m => canonSample i ω)|} := by
    intro δ' hδ' m ω hω
    obtain ⟨h, hh⟩ := (ofReal_lt_supNorm_sum_iff (fun i => φ (ω i)) _
      (by positivity : 0 ≤ ε / 2 * √(m : ℝ))).1 hω
    obtain ⟨f, hf, g, hg, hv, hfg⟩ := h.2
    rw [hsumφ, ← hfg] at hh
    refine ⟨f, hf, g, hg, hv.trans_le hδ', ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [centeredPartialSum] at hh
    have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
    have := empProc_eq_centeredPartialSum P (f - g) ω m
    show ε / 2 < |empProc P (f - g) (fun i : Fin m => ω i)|
    rw [this, abs_mul, abs_inv, abs_of_pos hsm, inv_mul_eq_div, lt_div_iff₀ hsm]
    exact hh
  have hnum : ∀ᶠ n : ℕ in atTop, canonLaw P {ω | ENNReal.ofReal (ε / 2 * √(n : ℝ)) <
      supNorm (∑ i ∈ range n, φ (ω i))} ≤ ENNReal.ofReal (η / 2) :=
    hev1.mono fun n hn => (measure_mono (hG (min_le_left _ _) n)).trans hn
  have hden : ∀ᶠ m : ℕ in atTop, canonLaw P {ω | ENNReal.ofReal (ε / 2 * √(m : ℝ)) <
      supNorm (∑ i ∈ range m, φ (ω i))} ≤ 2⁻¹ :=
    hev2.mono fun n hn => (measure_mono (hG (min_le_right _ _) n)).trans hn
  -- the envelope
  have hφle : ∀ x, supNorm (φ x) ≤ 2 * centeredSup P 𝓕 x := by
    intro x
    refine iSup_le fun h => ?_
    obtain ⟨f, hf, g, hg, -, hfg⟩ := h.2
    have he : φ x h = (f x - ∫ z, f z ∂P) - (g x - ∫ z, g z ∂P) := by
      simp only [hφdef, ← hfg, Pi.sub_apply, integral_sub (hint f hf) (hint g hg)]
      ring
    rw [he, two_mul]
    exact (eNorm_sub_le).trans (add_le_add (enorm_sub_integral_le_centeredSup hf x)
      (enorm_sub_integral_le_centeredSup hg x))
  have htail : Tendsto (fun t : ℝ => canonLaw P {ω | ENNReal.ofReal t < supNorm (φ (ω 0))})
      atTop (𝓝 0) := by
    have h := hD.tendsto_canonLaw_lt_centeredSup.comp (tendsto_id.atTop_div_const two_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine measure_mono ?_
    intro ω hω
    change ENNReal.ofReal t < supNorm (φ (ω 0)) at hω
    show ENNReal.ofReal (t / 2) < centeredSup P 𝓕 (ω 0)
    by_contra hle
    rw [not_lt] at hle
    have h2 : 2 * ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    have : supNorm (φ (ω 0)) ≤ ENNReal.ofReal t :=
      (hφle (ω 0)).trans ((mul_le_mul_right hle 2).trans_eq h2)
    exact absurd hω (not_lt.2 this)
  have hmax := eventually_canonLaw_exists_supNorm_sum_le φ hε hnum hden htail
  filter_upwards [hmax] with n hn
  refine (measure_mono ?_).trans (hn.trans_eq ?_)
  · rintro ω ⟨k, hkn, f, hf, g, hg, hv, hgt⟩
    refine ⟨k, hkn, (ofReal_lt_supNorm_sum_iff (fun i => φ (ω i)) _
      (by positivity : 0 ≤ ε * √(n : ℝ))).2 ⟨⟨f - g, f, hf, g, hg, hv, rfl⟩, ?_⟩⟩
    rw [hsumφ]
    exact hgt
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf

end FunctionDirection

/-! ### The sequential empirical process of a class with pointwise finite centered supremum -/

section Process

omit [IsProbabilityMeasure P] in
theorem abs_seqEmpProc_le {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕) (n : ℕ)
    (x : ℕ → 𝒳) {s : ℝ} (hs : s ≤ 1) (f : 𝓕) :
    |seqEmpProc P n x s f| ≤ (√(n : ℝ))⁻¹ * ∑ i ∈ range n, max (hB (x i)).choose 0 := by
  rw [seqEmpProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  calc |centeredPartialSum P f x ⌊(n : ℝ) * s⌋₊|
      ≤ ∑ i ∈ range ⌊(n : ℝ) * s⌋₊, |(f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range ⌊(n : ℝ) * s⌋₊, max (hB (x i)).choose 0 :=
        Finset.sum_le_sum fun i _ =>
          ((hB (x i)).choose_spec (Set.mem_range_self f)).trans (le_max_left _ _)
    _ ≤ ∑ i ∈ range n, max (hB (x i)).choose 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (natFloor_mul_le hs))
          fun i _ _ => le_max_right _ _

/-- **The sequential empirical process as an element of `ℓ^∞([0, 1] × 𝓕)`** (van der Vaart and
Wellner (2023), §2.12.1, p. 316), for any class with `sup_f |f(x) − Pf| < ∞` for every `x`
(`IsPointwiseCenteredBounded`, the standing assumption of p. 130, part of the definition of a
Donsker class): `ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(xᵢ) − Pf)`. No envelope is needed, unlike
`seqEmpProcLInf`. -/
noncomputable def seqEmpProcLInfOf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (n : ℕ) (x : ℕ → 𝒳) :
    LInf (Set.Icc (0 : ℝ) 1 × 𝓕) :=
  ⟨fun p => seqEmpProc P n x p.1 p.2, memℓp_infty_iff.2
    ⟨(√(n : ℝ))⁻¹ * ∑ i ∈ range n, max (hB (x i)).choose 0, by
      rintro _ ⟨p, rfl⟩
      exact abs_seqEmpProc_le hB n x p.1.2.2 p.2⟩⟩

omit [IsProbabilityMeasure P] in
@[simp]
theorem seqEmpProcLInfOf_apply {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕)
    (n : ℕ) (x : ℕ → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    seqEmpProcLInfOf P hB n x p = seqEmpProc P n x p.1 p.2 := rfl

omit [IsProbabilityMeasure P] in
/-- With an integrable envelope, `seqEmpProcLInfOf` is the library's `seqEmpProcLInf`. -/
theorem seqEmpProcLInfOf_eq_seqEmpProcLInf {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (x : ℕ → 𝒳) :
    seqEmpProcLInfOf P hB n x = seqEmpProcLInf P hGi hG n x := by
  ext p
  rfl

omit [IsProbabilityMeasure P] in
/-- `ℤₙ(1, ·) = 𝔾ₙ` as elements of `ℓ^∞(𝓕)` (p. 316). -/
theorem restrictOneLInf_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (n : ℕ) (x : ℕ → 𝒳) :
    restrictOneLInf (seqEmpProcLInfOf P hB n x) = empProcLInfOf P hB (fun i : Fin n => x i) := by
  ext f
  rw [restrictOneLInf_apply, seqEmpProcLInfOf_apply, empProcLInfOf_apply]
  exact seqEmpProc_one P n x f

/-- **Functionally Donsker class** (van der Vaart and Wellner (2023), p. 317): `sup_f |f(x) − Pf|`
is finite for every `x` (the standing assumption of p. 130, needed for the paths to be bounded),
and the sequential empirical process `ℤₙ` on `(𝒳^∞, P^∞)` converges weakly in
`ℓ^∞([0, 1] × 𝓕)` (Definition 1.3.3, outer expectations) to a tight Borel probability
measure. -/
def IsFunctionalDonsker (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)),
    IsProbabilityMeasure ν ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) ∧
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop ν

/-- **Theorem 2.12.1, "functionally Donsker ⇒ Donsker"** (van der Vaart and Wellner (2023),
p. 317, first paragraph of the proof), in the book's generality: no measurability, moment or
envelope condition. `𝔾ₙ = ℤₙ(1, ·)` (`restrictOneLInf_seqEmpProcLInfOf`) and the restriction
`z ↦ z(1, ·)` is continuous, so the continuous mapping theorem applies; the limit is the image
of the functional limit and is tight. -/
theorem IsFunctionalDonsker.isDonsker {𝓕 : Set (𝒳 → ℝ)} (h : IsFunctionalDonsker P 𝓕) :
    IsDonsker P 𝓕 := by
  obtain ⟨hB, ν, hν, hνt, hw⟩ := h
  refine ⟨hB, ν.map restrictOneLInf,
    (Measure.isProbabilityMeasure_map_iff continuous_restrictOneLInf.aemeasurable).2 hν,
    tight_map_of_continuous hνt continuous_restrictOneLInf, ?_⟩
  have h := hw.map continuous_restrictOneLInf
  simp_rw [restrictOneLInf_seqEmpProcLInfOf] at h
  exact h

end Process

/-! ### Marginals and tightness -/

section Assembly

/-- **Marginal convergence of `ℤₙ`** (p. 317) for a class of measurable square-integrable
functions with pointwise finite centered supremum: the marginals converge to the centered Gaussian
laws with the Kiefer–Müller covariance `(s ∧ t)(Pfg − PfPg)`. -/
theorem weakConv_coordVec_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (k : ℕ) (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) :
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => coordVec c (seqEmpProcLInfOf P hB n (fun i => canonSample i ω))) atTop
      (multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  set g : Fin k → 𝒳 → ℝ := fun j x => ((c j).2 : 𝒳 → ℝ) x - ∫ z, ((c j).2 : 𝒳 → ℝ) z ∂P
    with hgdef
  have hgm : ∀ j, Measurable (g j) := fun j => (hFm _ (c j).2.2).sub_const _
  have hg2 : ∀ j, MemLp (g j) 2 P := fun j => (hf2 _ (c j).2.2).sub (memLp_const _)
  have hg0 : ∀ j, ∫ x, g j x ∂P = 0 := fun j => by
    simp only [hgdef]
    rw [integral_sub ((hf2 _ (c j).2.2).integrable one_le_two) (integrable_const _),
      integral_const]
    simp
  have hp := weakConv_pi_partialSumVec (P := P) (fun j => ((c j).1 : ℝ)) (fun j => (c j).1.2.1)
    (fun j => (c j).1.2.2) g hgm hg2 hg0
  have hF : ∀ n : ℕ, Measurable fun (y : Fin n → 𝒳) => (WithLp.toLp 2 fun j =>
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * ((c j).1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        g j (y i) : EuclideanSpace ℝ (Fin k)) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (Finset.measurable_sum _ fun i _ => ((hgm j).comp (measurable_pi_apply i)).const_mul _
        ).const_mul _)
  have ht := weakConv_sample_of_weakConv_pi measurable_canonSample (iIndepFun_canonSample P)
    (map_canonSample P) hF hp
  have heq : (fun (n : ℕ) (ω : ℕ → 𝒳) =>
      coordVec c (seqEmpProcLInfOf P hB n (fun i => canonSample i ω))) =
      fun (n : ℕ) (ω : ℕ → 𝒳) => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (if (i : ℕ) < ⌊(n : ℝ) * ((c j).1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          g j (canonSample i ω) : EuclideanSpace ℝ (Fin k)) := by
    funext n ω
    simp only [coordVec, seqEmpProcLInfOf_apply, seqEmpProc]
    congr 1
    funext j
    rw [sum_fin_indicator_mul (fun i => g j (canonSample i ω)) (natFloor_mul_le (c j).1.2.2)]
    rfl
  rw [heq]
  exact ht

/-- **The finite-approximation condition (1.5.5) for `ℤₙ`** (the proof of Theorem 2.12.1,
pp. 317–318), for a class of measurable square-integrable functions, given finite `ρ_P`-nets and
the partial-sum modulus in outer probability (both in the variance form): the cells
`{s : min(⌊Ks⌋, K − 1) = j} × {f : Var_P(f − g_l) < δ}` cover `[0, 1] × 𝓕`, and on each the
oscillation of `ℤₙ` is at most twice the partial-sum modulus plus the time increments of
`ℤₙ(·, g_l)` within a block, as in (2.12.2). -/
theorem partitionCondition_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      canonLaw P {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        ε * √(n : ℝ) < |centeredPartialSum P (f - g) ω k|} ≤ ENNReal.ofReal η) :
    PartitionCondition (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, hevA⟩ := hmod (ε / 3) (η / 4) (by positivity) (by positivity)
  obtain ⟨S, hS𝓕, hSnet⟩ := hnet δ hδ
  set η' : ℝ := η / (4 * (S.card + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hblk : ∀ g ∈ S, ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → canonLaw P {ω | ∃ j < K,
      ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
        ε / 3 * √(n : ℝ) < |centeredPartialSum P g (fun i => canonSample i ω) p -
          centeredPartialSum P g (fun i => canonSample i ω) q|} ≤ ENNReal.ofReal η' :=
    fun g hg => exists_blocks_centeredPartialSum measurable_canonSample (iIndepFun_canonSample P)
      (map_canonSample P) (hFm g (hS𝓕 hg)) (hf2 g (hS𝓕 hg)) (by positivity) hη'
  choose! K₀ hK₀ using hblk
  set K : ℕ := S.sup K₀ + 1 with hKdef
  have hK : 0 < K := Nat.succ_pos _
  have hKg : ∀ g ∈ S, K₀ g ≤ K := fun g hg => (Finset.le_sup hg).trans (Nat.le_succ _)
  set e := S.equivFin
  let cell : Fin K × Fin S.card → Set (Set.Icc (0 : ℝ) 1 × 𝓕) := fun r =>
    {t | min ⌊(K : ℝ) * (t.1 : ℝ)⌋₊ (K - 1) = (r.1 : ℕ) ∧
      Var[(t.2 : 𝒳 → ℝ) - ((e.symm r.2 : S) : 𝒳 → ℝ); P] < δ}
  refine ⟨K * S.card, fun r => cell (finProdFinEquiv.symm r), fun t => ?_, ?_⟩
  · obtain ⟨g, hgS, hg⟩ := hSnet t.2 t.2.2
    have hjK : min ⌊(K : ℝ) * (t.1 : ℝ)⌋₊ (K - 1) < K := (min_le_right _ _).trans_lt (by omega)
    refine ⟨finProdFinEquiv (⟨_, hjK⟩, e ⟨g, hgS⟩), ?_⟩
    show t ∈ cell (finProdFinEquiv.symm (finProdFinEquiv (⟨_, hjK⟩, e ⟨g, hgS⟩)))
    rw [Equiv.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    simpa using hg
  · have hbound : ∀ᶠ n in atTop, canonLaw P {ω | OscEvent (fun r => cell (finProdFinEquiv.symm r))
        ε (seqEmpProcLInfOf P hB n (fun i => canonSample i ω))} ≤ ENNReal.ofReal (η / 2) := by
      filter_upwards [hevA, eventually_ge_atTop K] with n hnA hnK
      have hnr : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hK hnK
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
      have hincl : {ω | OscEvent (fun r => cell (finProdFinEquiv.symm r)) ε
          (seqEmpProcLInfOf P hB n (fun i => canonSample i ω))} ⊆
          {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
            ε / 3 * √(n : ℝ) < |centeredPartialSum P (f - g) ω k|} ∪
          ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
            ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
              ε / 3 * √(n : ℝ) < |centeredPartialSum P g (fun i => canonSample i ω) p -
                centeredPartialSum P g (fun i => canonSample i ω) q|} := by
        rintro ω ⟨r, t1, ht1, t2, ht2, hgt⟩
        set x : ℕ → 𝒳 := fun i => canonSample i ω with hxdef
        set g : 𝒳 → ℝ := ((e.symm (finProdFinEquiv.symm r).2 : S) : 𝒳 → ℝ) with hgdef
        have hgS : g ∈ S := (e.symm (finProdFinEquiv.symm r).2).2
        have hg𝓕 : g ∈ 𝓕 := hS𝓕 hgS
        set j : ℕ := ((finProdFinEquiv.symm r).1 : ℕ) with hjdef
        have hjK : j < K := (finProdFinEquiv.symm r).1.2
        obtain ⟨hj1, hd1⟩ := ht1
        obtain ⟨hj2, hd2⟩ := ht2
        have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
        set p := ⌊(n : ℝ) * (t1.1 : ℝ)⌋₊ with hpdef
        set q := ⌊(n : ℝ) * (t2.1 : ℝ)⌋₊ with hqdef
        have hpn : p ≤ n := natFloor_mul_le t1.1.2.2
        have hqn : q ≤ n := natFloor_mul_le t2.1.2.2
        have hdec : seqEmpProcLInfOf P hB n x t1 - seqEmpProcLInfOf P hB n x t2 =
            (√(n : ℝ))⁻¹ * centeredPartialSum P ((t1.2 : 𝒳 → ℝ) - g) x p +
            (√(n : ℝ))⁻¹ * (centeredPartialSum P g x p - centeredPartialSum P g x q) +
            -((√(n : ℝ))⁻¹ * centeredPartialSum P ((t2.2 : 𝒳 → ℝ) - g) x q) := by
          simp only [seqEmpProcLInfOf_apply, seqEmpProc]
          rw [centeredPartialSum_sub (hint _ t1.2.2) (hint g hg𝓕),
            centeredPartialSum_sub (hint _ t2.2.2) (hint g hg𝓕)]
          ring
        change ε < |seqEmpProcLInfOf P hB n x t1 - seqEmpProcLInfOf P hB n x t2| at hgt
        rw [hdec] at hgt
        have habs : ∀ a : ℝ, |(√(n : ℝ))⁻¹ * a| = |a| / √(n : ℝ) := fun a => by
          rw [abs_mul, abs_inv, abs_of_pos hsn, inv_mul_eq_div]
        rcases lt_abs_add_add hgt with h | h | h
        · rw [habs, lt_div_iff₀ hsn] at h
          exact Or.inl ⟨p, hpn, _, t1.2.2, g, hg𝓕, hd1, h⟩
        · rw [habs, lt_div_iff₀ hsn] at h
          refine Or.inr (Set.mem_iUnion₂.2 ⟨g, hgS, j, hjK, p, ?_, q, ?_, h⟩)
          · exact natFloor_mem_block hK t1.1.2.1 t1.1.2.2 hj1
          · exact natFloor_mem_block hK t2.1.2.1 t2.1.2.2 hj2
        · rw [abs_neg, habs, lt_div_iff₀ hsn] at h
          exact Or.inl ⟨q, hqn, _, t2.2.2, g, hg𝓕, hd2, h⟩
      calc canonLaw P _ ≤ canonLaw P ({ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
            ε / 3 * √(n : ℝ) < |centeredPartialSum P (f - g) ω k|} ∪
          ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
            ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
              ε / 3 * √(n : ℝ) < |centeredPartialSum P g (fun i => canonSample i ω) p -
                centeredPartialSum P g (fun i => canonSample i ω) q|}) := measure_mono hincl
        _ ≤ ENNReal.ofReal (η / 4) + ∑ _g ∈ S, ENNReal.ofReal η' := by
            refine (measure_union_le _ _).trans (add_le_add hnA ?_)
            refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
            exact ((hK₀ g hg) K (hKg g hg)).2 n hnK
        _ = ENNReal.ofReal (η / 4) + ENNReal.ofReal (S.card * η') := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
            gcongr
            rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ = ENNReal.ofReal (η / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    exact lt_of_le_of_lt (limsup_le_of_le (h := hbound))
      ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))

end Assembly

/-! ### Theorem 2.12.1 -/

section Main

/-- **Theorem 2.12.1, "Donsker ⇒ functionally Donsker"** (van der Vaart and Wellner (2023),
pp. 317–318), for an arbitrary `P`-Donsker class `𝓕` of measurable functions (`IsDonsker`, the
book's definition, p. 130), on the canonical space `(𝒳^∞, P^∞)`. The sequential empirical
process `ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` converges weakly in
`ℓ^∞([0, 1] × 𝓕)` to a tight Borel probability measure, the law of the Kiefer–Müller process:
its marginals are centered Gaussian with covariance `(s ∧ t)(Pfg − PfPg)` (`kieferMullerCov`).

No pointwise separability, envelope, bound on the means or square integrability is assumed:
`𝓕 ⊆ L₂(P)` follows from the Donsker property (`IsDonsker.memLp_two`), and pointwise
finiteness `sup_f |f(x) − Pf| < ∞` (part of `IsDonsker`) bounds the paths
(`seqEmpProcLInfOf`). The proof is the book's: (2.12.2) with the `ρ_P`-semimetric
(`IsDonsker.variance_net_and_equicontinuous`, Theorem 1.5.7), Ottaviani's inequality for outer
probabilities for the `𝓕`-modulus (`IsDonsker.eventually_canonLaw_centeredPartialSum_le`), and the
time increments of finitely many real partial-sum processes (`exists_blocks_centeredPartialSum`,
which replaces the book's appeal to the moments of the Brownian bridge), assembled through
Theorem 1.5.6 and Theorem 1.5.4 instead of the addendum of Theorem 1.5.7. As in the book's
statement the members are measurable (used for the marginals and for `𝓕 ⊆ L₂(P)`). The class
is assumed nonempty (Theorem 1.5.4 in the library needs a nonempty index set); the empty class
is `isFunctionalDonsker_of_isEmpty`. -/
theorem IsDonsker.exists_weakConv_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hmarg := weakConv_coordVec_seqEmpProcLInfOf hB hFm hf2
  have hcoord : ∀ t, AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω) t) atTop := fun t =>
    asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])
  have hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      canonLaw P {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        ε * √(n : ℝ) < |centeredPartialSum P (f - g) ω k|} ≤ ENNReal.ofReal η :=
    fun ε η hε hη => hD.eventually_canonLaw_centeredPartialSum_le hFm hε hη
  have htight := asymptoticallyTight_of_partition hcoord
    (partitionCondition_seqEmpProcLInfOf hB hFm hf2
      (hD.variance_net_and_equicontinuous hFm hf2).1 hmod)
  exact exists_weakConv_of_asymptoticallyTight (T := Set.Icc (0 : ℝ) 1 × 𝓕)
    (X := fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω))
    (fun k c => multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) htight hmarg

/-- The empty class is functionally Donsker: `ℓ^∞([0, 1] × ∅) = {0}`. -/
theorem isFunctionalDonsker_of_isEmpty {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsEmpty 𝓕) :
    IsFunctionalDonsker P 𝓕 := by
  have hB : IsPointwiseCenteredBounded P 𝓕 := fun x => ⟨0, by
    rintro _ ⟨f, rfl⟩
    exact h𝓕.elim f⟩
  have hsub : Subsingleton (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)) := ⟨fun z w => by
    ext p
    exact h𝓕.elim p.2⟩
  refine ⟨hB, Measure.dirac 0, inferInstance, fun ε _ => ⟨{0}, isCompact_singleton, ?_⟩, ?_⟩
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact ENNReal.ofReal_le_of_le_toReal (by simp; linarith)
  · have : (fun n (ω : ℕ → 𝒳) => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) =
        fun _ _ => 0 := funext fun _ => funext fun _ => Subsingleton.elim _ _
    rw [this]
    exact weakConv_const_dirac 0

/-- **Theorem 2.12.1, "Donsker ⇒ functionally Donsker"** for the predicate
`IsFunctionalDonsker`, for every `P`-Donsker class of measurable functions (the empty class
included). -/
theorem IsDonsker.isFunctionalDonsker {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) : IsFunctionalDonsker P 𝓕 := by
  rcases isEmpty_or_nonempty 𝓕 with h | h
  · exact isFunctionalDonsker_of_isEmpty h
  obtain ⟨ν, hν, hνt, hw, -⟩ := hD.exists_weakConv_seqEmpProcLInfOf hFm hD.1
  exact ⟨hD.1, ν, hν, hνt, hw⟩

/-- **Theorem 2.12.1** (van der Vaart and Wellner (2023), p. 317): a class of measurable functions
is functionally Donsker if and only if it is Donsker, for the book's definitions (`IsDonsker`,
p. 130; `IsFunctionalDonsker`, p. 317) and with no further hypothesis. Measurability is used
only in "Donsker ⇒ functionally Donsker" (`IsDonsker.isFunctionalDonsker`); the converse
(`IsFunctionalDonsker.isDonsker`) holds for every class. -/
theorem isFunctionalDonsker_iff_isDonsker {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) :
    IsFunctionalDonsker P 𝓕 ↔ IsDonsker P 𝓕 :=
  ⟨IsFunctionalDonsker.isDonsker, fun hD => hD.isFunctionalDonsker hFm⟩

/-- **Theorem 2.12.1 for `IsDonskerL2` classes without pointwise separability**: a nonempty
`IsDonskerL2` class of measurable functions with an integrable envelope `G` is functionally
Donsker on `(𝒳^∞, P^∞)`, with the Kiefer–Müller process as limit, for the library's
`seqEmpProcLInf`. This removes the pointwise separability hypothesis of
`IsDonskerL2.exists_weakConv_seqEmpProcLInf`: the class is `P`-Donsker
(`IsDonskerL2.isDonsker`) and `IsDonsker.exists_weakConv_seqEmpProcLInfOf` applies.
Non-vacuity: nonempty finite classes of measurable square-integrable functions
(`isDonskerL2_of_finite`); for a class that is not pointwise separable see
`exists_weakConv_seqEmpProcLInfOf_halfStepClass`; that class has the envelope `1` and is
`IsDonskerL2` (`isDonskerL2_halfStepClass`), so this theorem applies to it. -/
theorem IsDonskerL2.exists_weakConv_seqEmpProcLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  have hB := isPointwiseCenteredBounded_of_envelope hGi hG
  obtain ⟨ν, hν, hνt, hw, hm⟩ :=
    (hD.isDonsker hFm hGi hG).exists_weakConv_seqEmpProcLInfOf hFm hB
  refine ⟨ν, hν, hνt, ?_, hm⟩
  simp_rw [← seqEmpProcLInfOf_eq_seqEmpProcLInf hB hGi hG]
  exact hw

end Main

/-! ### Non-vacuity: a Donsker class that is not pointwise separable -/

section Examples

/-- The half-value step at `μ`: `0` on `(−∞, μ)`, `1/2` at `μ`, `1` on `(μ, ∞)`, that is
`(1 + sign(x − μ))/2`. -/
noncomputable def halfStep (μ : ℝ) (x : ℝ) : ℝ :=
  ((Set.Ioi μ).indicator (fun _ => (1 : ℝ)) x + (Set.Ici μ).indicator (fun _ => (1 : ℝ)) x) / 2

/-- The class of half-value steps `{halfStep μ : μ ∈ ℝ}`. -/
noncomputable def halfStepClass : Set (ℝ → ℝ) := Set.range halfStep

theorem measurable_halfStep (μ : ℝ) : Measurable (halfStep μ) :=
  ((measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator measurableSet_Ici)).div_const _

theorem halfStep_self (μ : ℝ) : halfStep μ μ = 1 / 2 := by
  simp [halfStep]

theorem halfStep_of_ne {μ x : ℝ} (h : x ≠ μ) : halfStep μ x = 0 ∨ halfStep μ x = 1 := by
  rcases h.lt_or_gt with h | h
  · left
    simp [halfStep, Set.indicator_of_notMem (show x ∉ Set.Ioi μ from not_lt.2 h.le),
      Set.indicator_of_notMem (show x ∉ Set.Ici μ from not_le.2 h)]
  · right
    simp [halfStep, Set.indicator_of_mem (show x ∈ Set.Ioi μ from h),
      Set.indicator_of_mem (show x ∈ Set.Ici μ from h.le)]

theorem halfStepClass_subset_monotoneUnitClass : halfStepClass ⊆ monotoneUnitClass := by
  rintro _ ⟨μ, rfl⟩
  refine ⟨Or.inl fun x y hxy => ?_, fun x => ?_⟩
  · have h1 : (Set.Ioi μ).indicator (fun _ => (1 : ℝ)) x ≤
        (Set.Ioi μ).indicator (fun _ => (1 : ℝ)) y := by
      by_cases hx : x ∈ Set.Ioi μ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show y ∈ Set.Ioi μ from
          lt_of_lt_of_le hx hxy)]
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : (Set.Ici μ).indicator (fun _ => (1 : ℝ)) x ≤
        (Set.Ici μ).indicator (fun _ => (1 : ℝ)) y := by
      by_cases hx : x ∈ Set.Ici μ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show y ∈ Set.Ici μ from
          le_trans hx hxy)]
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simp only [halfStep]
    linarith
  · have h1 := Set.indicator_le_self' (s := Set.Ioi μ) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) x
    have h2 := Set.indicator_le_self' (s := Set.Ici μ) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) x
    have h3 := Set.indicator_nonneg (s := Set.Ioi μ) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) x
    have h4 := Set.indicator_nonneg (s := Set.Ici μ) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) x
    simp only [halfStep]
    constructor <;> linarith

/-- The half-value steps form a `P`-Donsker class for every law `P` on `ℝ` (Theorem 2.5.6,
p. 194): the class lies in the monotone functions with values in `[0, 1]`, whose `L₂`
bracketing integral is finite (`l2BracketingIntegral_monotoneUnitClass_ne_top`, toward
Theorem 2.7.9, p. 239). -/
theorem isDonsker_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P halfStepClass :=
  isDonsker_of_l2BracketingIntegral (by rintro _ ⟨μ, rfl⟩; exact measurable_halfStep μ)
    (ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set halfStepClass_subset_monotoneUnitClass))

/-- The half-value steps also satisfy the library's `L₂` form `IsDonskerL2`, for every law `P`
on `ℝ` (`isDonskerL2_of_l2Bracketing`). -/
theorem isDonskerL2_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P halfStepClass :=
  isDonskerL2_of_l2Bracketing (by rintro _ ⟨μ, rfl⟩; exact measurable_halfStep μ)
    (ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set halfStepClass_subset_monotoneUnitClass))

/-- **The half-value steps are not pointwise separable** (`IsPointwiseSeparable`, p. 180) for a
law `P` without atoms: a countable subclass has countably many jump points, and at a sample
point `y` outside them the value `1/2` of the step at `y` cannot be approximated by the values
`0, 1` of the members of the subclass. So the pointwise separable form of Theorem 2.12.1
(`IsDonskerL2.exists_weakConv_seqEmpProcLInf`) does not apply to this class. -/
theorem not_isPointwiseSeparable_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ x, P {x} = 0) (𝓖 : Set (ℝ → ℝ)) : ¬ IsPointwiseSeparable P halfStepClass 𝓖 := by
  rintro ⟨h𝓖, h𝓖c, hsep⟩
  obtain ⟨N, hN0, hN⟩ := hsep 1
  choose μg hμg using fun g : 𝓖 => h𝓖 g.2
  have : Countable 𝓖 := h𝓖c.to_subtype
  set Q : Set ℝ := Set.range μg with hQdef
  have hQc : Q.Countable := Set.countable_range _
  have : NullSingletonClass P := ⟨hP⟩
  have hQ0 : P Q = 0 := hQc.measure_zero P
  have hB : Measure.pi (fun _ : Fin 1 => P) (N ∪ Function.eval 0 ⁻¹' Q) = 0 :=
    measure_union_null hN0 (Measure.pi_eval_preimage_null _ hQ0)
  obtain ⟨y, hy⟩ : (N ∪ Function.eval 0 ⁻¹' Q)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    rw [h, measure_univ] at hB
    exact one_ne_zero hB
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_preimage, Function.eval] at hy
  obtain ⟨hyN, hyQ⟩ := hy
  obtain ⟨g, hg, -, hlim⟩ := hN y hyN (halfStep (y 0)) ⟨y 0, rfl⟩
  have hlim0 := hlim 0
  rw [halfStep_self] at hlim0
  have hval : ∀ m, g m (y 0) = 0 ∨ g m (y 0) = 1 := by
    intro m
    have hgm : halfStep (μg ⟨g m, hg m⟩) = g m := hμg ⟨g m, hg m⟩
    have hne : y 0 ≠ μg ⟨g m, hg m⟩ := fun h => hyQ ⟨_, h.symm⟩
    rw [← hgm]
    exact halfStep_of_ne hne
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.1 hlim0) (1 / 4) (by norm_num)).exists
  rw [Real.dist_eq] at hm
  rcases hval m with h | h <;> rw [h] at hm <;> norm_num [abs_of_pos, abs_of_neg] at hm

/-- **Non-vacuity of `IsDonsker.exists_weakConv_seqEmpProcLInfOf`** for a class to which the
pointwise separable form does not apply: for every atomless law `P` on `ℝ`, the sequential
empirical process of the half-value steps converges weakly in `ℓ^∞([0, 1] × halfStepClass)` to
the tight Kiefer–Müller limit, although the class is not pointwise separable
(`not_isPointwiseSeparable_halfStepClass`). The limit is not degenerate: the marginal at
`(s, halfStep μ)`, `s > 0`, has positive variance whenever `P` charges both sides of `μ`
(`kieferMullerCov_halfStep_pos`). -/
theorem exists_weakConv_seqEmpProcLInfOf_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ x, P {x} = 0) :
    (∀ 𝓖 : Set (ℝ → ℝ), ¬ IsPointwiseSeparable P halfStepClass 𝓖) ∧
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P (isDonsker_halfStepClass P).1 n
          (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × halfStepClass) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  have : Nonempty halfStepClass := ⟨⟨halfStep 0, 0, rfl⟩⟩
  exact ⟨not_isPointwiseSeparable_halfStepClass P hP,
    (isDonsker_halfStepClass P).exists_weakConv_seqEmpProcLInfOf
      (by rintro _ ⟨μ, rfl⟩; exact measurable_halfStep μ) _⟩

/-- The hypotheses of `exists_weakConv_seqEmpProcLInfOf_halfStepClass` hold for the standard
normal law. -/
example : ∀ 𝓖 : Set (ℝ → ℝ), ¬ IsPointwiseSeparable (gaussianReal 0 1) halfStepClass 𝓖 :=
  (exists_weakConv_seqEmpProcLInfOf_halfStepClass (gaussianReal 0 1) fun x =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := x))).1

/-- **Non-vacuity of `isFunctionalDonsker_iff_isDonsker`**: every class of measurable functions
with a finite `L₂(P)` bracketing integral (Theorem 2.5.6, p. 194) is functionally Donsker. -/
theorem isFunctionalDonsker_of_l2BracketingIntegral {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) :
    IsFunctionalDonsker P 𝓕 :=
  (isDonsker_of_l2BracketingIntegral hFm hJ).isFunctionalDonsker hFm

end Examples

section ExamplesNondegenerate

/-- **The Kiefer–Müller limit of the half-value steps is not degenerate**: if `P` charges both
`(−∞, μ)` and `(μ, ∞)`, the marginal at `(s, halfStep μ)`, `s > 0`, has positive variance
`kieferMullerCov P s s (halfStep μ) (halfStep μ) = s Var_P(halfStep μ) > 0`. -/
theorem kieferMullerCov_halfStep_pos (P : Measure ℝ) [IsProbabilityMeasure P] {μ s : ℝ}
    (hs : 0 < s) (h1 : P (Set.Iio μ) ≠ 0) (h2 : P (Set.Ioi μ) ≠ 0) :
    0 < kieferMullerCov P s s (halfStep μ) (halfStep μ) := by
  rw [kieferMullerCov, min_self]
  refine mul_pos hs ?_
  set c := ∫ z, halfStep μ z ∂P with hcdef
  have hb : ∀ x, 0 ≤ halfStep μ x ∧ halfStep μ x ≤ 1 := fun x =>
    (halfStepClass_subset_monotoneUnitClass ⟨μ, rfl⟩).2 x
  have hm : Measurable fun x => (halfStep μ x - c) * (halfStep μ x - c) :=
    ((measurable_halfStep μ).sub_const c).mul ((measurable_halfStep μ).sub_const c)
  have hint : Integrable (fun x => (halfStep μ x - c) * (halfStep μ x - c)) P := by
    refine (integrable_const ((1 + |c|) * (1 + |c|))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have : |halfStep μ x - c| ≤ 1 + |c| := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hb x).1]; linarith [(hb x).2])
    exact mul_le_mul this this (abs_nonneg _) (by positivity)
  have hlow : ∀ x, c ^ 2 * (Set.Iio μ).indicator 1 x + (1 - c) ^ 2 * (Set.Ioi μ).indicator 1 x ≤
      (halfStep μ x - c) * (halfStep μ x - c) := by
    intro x
    rcases lt_trichotomy x μ with h | h | h
    · have hf : halfStep μ x = 0 := by
        simp [halfStep, Set.indicator_of_notMem (show x ∉ Set.Ioi μ from not_lt.2 h.le),
          Set.indicator_of_notMem (show x ∉ Set.Ici μ from not_le.2 h)]
      rw [Set.indicator_of_mem (show x ∈ Set.Iio μ from h),
        Set.indicator_of_notMem (show x ∉ Set.Ioi μ from not_lt.2 h.le), hf]
      simp
      nlinarith
    · subst h
      rw [Set.indicator_of_notMem (show x ∉ Set.Iio x from lt_irrefl x),
        Set.indicator_of_notMem (show x ∉ Set.Ioi x from lt_irrefl x)]
      simp
      nlinarith
    · have hf : halfStep μ x = 1 := by
        simp [halfStep, Set.indicator_of_mem (show x ∈ Set.Ioi μ from h),
          Set.indicator_of_mem (show x ∈ Set.Ici μ from h.le)]
      rw [Set.indicator_of_notMem (show x ∉ Set.Iio μ from not_lt.2 h.le),
        Set.indicator_of_mem (show x ∈ Set.Ioi μ from h), hf]
      simp
      nlinarith
  have hi1 : Integrable ((Set.Iio μ).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hi2 : Integrable ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hge := integral_mono ((hi1.const_mul _).add (hi2.const_mul _)) hint hlow
  simp only [Pi.add_apply] at hge
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi] at hge
  have ha : 0 < P.real (Set.Iio μ) := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hb' : 0 < P.real (Set.Ioi μ) := ENNReal.toReal_pos h2 (measure_ne_top _ _)
  refine lt_of_lt_of_le ?_ hge
  rcases le_or_gt c (1 / 2) with hc | hc
  · have : 0 < (1 - c) ^ 2 := by nlinarith
    nlinarith [sq_nonneg c, mul_pos this hb']
  · have : 0 < c ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - c), mul_pos this ha]

/-- For the standard normal law the marginal of the Kiefer–Müller limit at `(1, halfStep 0)` has
positive variance. -/
example : 0 < kieferMullerCov (gaussianReal 0 1) 1 1 (halfStep 0) (halfStep 0) :=
  kieferMullerCov_halfStep_pos _ one_pos
    (fun h => by simpa [Real.volume_Iio] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    (fun h => by simpa [Real.volume_Ioi] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h)

end ExamplesNondegenerate

end EmpiricalProcess
