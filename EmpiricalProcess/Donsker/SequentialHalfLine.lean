/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialProblemsMore
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Weak.LocallyBounded
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Donsker.LipschitzHypotheses

/-!
# The sequential empirical process on the half-line: Problems 2.12.5 and 2.12.6

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problems and Complements 2.12.5 and 2.12.6 (p. 322). For i.i.d. `X₀, X₁, …` with law `P` the
sequential empirical process is `ℤₙ(t, f) = n^{-1/2} ∑_{i < ⌊nt⌋} (f(Xᵢ) − Pf)` (`seqEmpProc`).

* **Problem 2.12.5** states that `(t, f) ↦ ℤₙ(t, f)/(t ∨ 1)` converges weakly in
  `ℓ^∞(ℝ⁺ × 𝓕)`.
* **Problem 2.12.6** states that `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly, with limit
  `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` for a Kiefer–Müller process `ℤ`.

## Main results

* `seqEmpProcDiv`, `seqEmpProcDivLInf`: the process `ℤₙ(t, f)/(t ∨ 1)` on `[0, ∞) × 𝓕`, and its
  version in `ℓ^∞([0, ∞) × 𝓕)` (the path when it is bounded, `0` otherwise; the path is bounded
  almost surely, `measure_not_memℓp_seqEmpProcDiv`).
* `exists_weakConv_seqEmpProcDivLInf`: **Problem 2.12.5**. For a nonempty pointwise measurable,
  pointwise separable `IsDonskerL2` class with an integrable envelope, `ℤₙ/(t ∨ 1)` converges
  weakly in `ℓ^∞([0, ∞) × 𝓕)` to a tight Borel law whose marginals are centred Gaussian with
  covariance `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`.
* `weakConv_iSup_sqrt_mul_canonEmpiricalSup`: **Problem 2.12.6, convergence part**: convergence of
  `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕`, to the law of `sup_{t ≥ 1} ‖z(t, ·)‖_𝓕` under the limit law of
  Problem 2.12.5. The identification of this law with that of `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕`
  is `weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller`
  (`EmpiricalProcess.Donsker.SequentialHalfLineLimit`).
* Non-vacuity: `exists_weakConv_seqEmpProcDivLInf_of_finite`,
  `weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_finite` (finite classes of square-integrable
  measurable functions).

Ingredients:
* `rescaleDivLInf`, `rescaleDivLInf_seqEmpProcLInf_apply`: the process truncated at time `M`
  (natural) is a continuous image of `ℤ_{Mn}` on `[0, 1] × 𝓕`, by rescaling time.
* `setOf_lt_dist_rescaleDivLInf_subset`, `measure_tail_seqEmpProc_le`: the distance between the
  process and its truncation at time `M` exceeds `δ` only if
  `sup_{t ≥ M} ‖ℤₙ(t, ·)‖_𝓕/t ≥ δ`, which has probability at most `C/(√M δ)` uniformly in `n`,
  with `C = sup_k E‖𝔾_k‖_𝓕` (Lemma 2.3.11, `IsDonskerL2.exists_lintegral_empProcSup_le`).

## Proof and deviations from the book

The book's hint: the process equals `√n (⌊nt⌋/n/(t ∨ 1)) (ℙ_{⌊nt⌋} − P)`, and Lemma 2.4.6 (the
reverse martingale property of `‖ℙₙ − P‖*_𝓕`) controls its supremum over large `t`. Here the
tail is controlled exactly so: Doob's inequality for the reverse submartingale
(`mul_measure_exists_seqEmpProc_div_le`) and `sup_k E‖𝔾_k‖_𝓕 < ∞` give
`P(sup_{t ≥ M} ‖ℤₙ(t, ·)‖_𝓕/t ≥ δ) ≤ C/(√M δ)` for all `n ≥ 1`. On `[0, M] × 𝓕` the process is
a continuous image of `ℤ_{Mn}` on `[0, 1] × 𝓕` (Theorem 2.12.1,
`IsDonskerL2.exists_weakConv_seqEmpProcLInf`), hence asymptotically tight; the two are glued by
`asymptoticallyTight_of_forall_isCompact` (compacts depending on the enlargement, in the
complete space `ℓ^∞`). The marginals come from the Lindeberg–Feller theorem
(`weakConv_pi_partialSumVec`) at the sample size `Mn`, and Theorem 1.5.4
(`exists_weakConv_of_asymptoticallyTight`) gives the weak convergence.

Deviations:
* The class satisfies the library's hypotheses of Theorem 2.12.1 (`IsDonskerL2`, pointwise
  separability, an integrable envelope) and is pointwise measurable (`IsPointwiseMeasurable`,
  used for Lemma 2.4.6 and Lemma 2.3.11). The book only assumes `𝓕` Donsker.
* The paths of `ℤₙ/(t ∨ 1)` are bounded only almost surely (for every sample the path is bounded
  on `[0, M]`; on `[M, ∞)` boundedness follows from the tail bound). The book takes this for
  granted. The library's process is the path where it is bounded and `0` elsewhere, a null set.
* The time index is `[0, ∞)`, the book's `ℝ⁺`.
* In Problem 2.12.6 the limit is the law of `sup_{t ≥ 1} ‖z(t, ·)‖_𝓕` under the limit `z` of
  Problem 2.12.5; at `t ≥ 1` the limit is `ℤ(t, ·)/t` for a Kiefer–Müller process `ℤ` on
  `[1, ∞) × 𝓕` (its finite-dimensional laws are those of this process). The book identifies the
  law with that of `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕`; this is done in
  `EmpiricalProcess.Donsker.SequentialHalfLineLimit`.

## Not formalized

* The book's generality: Donsker classes that are not pointwise measurable. Pointwise
  separability is dropped in `EmpiricalProcess.Donsker.SequentialHalfLineDonsker`
  (`exists_weakConv_seqEmpProcDivLInf_of_integrable`); the `L₂` form and the envelope are
  dropped in `EmpiricalProcess.Donsker.SequentialHalfLinePointwise`
  (`IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The process and its truncations -/

section Process

/-- The sequential empirical process divided by `t ∨ 1` (Problem 2.12.5, p. 322):
`ℤₙ(t, f)/(t ∨ 1)`. -/
noncomputable def seqEmpProcDiv (P : Measure 𝒳) (n : ℕ) (x : ℕ → 𝒳) (t : ℝ) (f : 𝒳 → ℝ) : ℝ :=
  seqEmpProc P n x t f / max t 1

open Classical in
/-- **The process of Problem 2.12.5 in `ℓ^∞([0, ∞) × 𝓕)`**: the path
`(t, f) ↦ ℤₙ(t, f)/(t ∨ 1)` when it is bounded, and `0` otherwise. The path is bounded almost
surely (`measure_not_memℓp_seqEmpProcDiv`); the fallback is the library's device for a map
defined on every sample. -/
noncomputable def seqEmpProcDivLInf (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (x : ℕ → 𝒳) :
    LInf (Set.Ici (0 : ℝ) × 𝓕) :=
  if h : Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞ then ⟨_, h⟩
  else 0

theorem seqEmpProcDivLInf_apply_of_memℓp (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (n : ℕ)
    (x : ℕ → 𝒳)
    (h : Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞)
    (p : Set.Ici (0 : ℝ) × 𝓕) :
    seqEmpProcDivLInf P 𝓕 n x p = seqEmpProcDiv P n x p.1 p.2 := by
  classical
  unfold seqEmpProcDivLInf
  split_ifs
  rfl

/-- On `[0, M]` the sequential empirical process is bounded by
`n^{-1/2} ∑_{i < Mn} (G(xᵢ) + PG)` for an integrable envelope `G`. -/
theorem abs_seqEmpProc_le_of_le_natCast {P : Measure 𝒳} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    {f : 𝒳 → ℝ} (hf : ∀ z, |f z| ≤ G z) (n M : ℕ) (x : ℕ → 𝒳) {t : ℝ} (ht : t ≤ M) :
    |seqEmpProc P n x t f| ≤
      (√(n : ℝ))⁻¹ * ∑ i ∈ range (M * n), (G (x i) + ∫ z, G z ∂P) := by
  have hfl : ⌊(n : ℝ) * t⌋₊ ≤ M * n := by
    refine Nat.floor_le_of_le ?_
    push_cast
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  rw [seqEmpProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_centredPartialSum_le hGi hf x hfl)
    (inv_nonneg.2 (Real.sqrt_nonneg _))

theorem abs_seqEmpProcDiv_le_abs {P : Measure 𝒳} (n : ℕ) (x : ℕ → 𝒳) (t : ℝ)
    (f : 𝒳 → ℝ) : |seqEmpProcDiv P n x t f| ≤ |seqEmpProc P n x t f| := by
  have h1 : (1 : ℝ) ≤ max t 1 := le_max_right t 1
  rw [seqEmpProcDiv, abs_div, abs_of_pos (lt_of_lt_of_le one_pos h1 : (0 : ℝ) < max t 1)]
  exact div_le_self (abs_nonneg _) h1

/-- If `|ℤₙ(t, f)|/t < δ` for all `t ≥ M` (`M ≥ 1`) and `f ∈ 𝓕`, the path of `ℤₙ/(t ∨ 1)` is
bounded. -/
theorem memℓp_seqEmpProcDiv {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    (x : ℕ → 𝒳) {δ : ℝ}
    (h : ∀ f ∈ 𝓕, ∀ t : ℝ, (M : ℝ) ≤ t → |seqEmpProc P n x t f| / t < δ) :
    Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞ := by
  refine memℓp_infty_iff.2 ⟨max ((√(n : ℝ))⁻¹ * ∑ i ∈ range (M * n),
    (G (x i) + ∫ z, G z ∂P)) δ, ?_⟩
  rintro _ ⟨p, rfl⟩
  show ‖seqEmpProcDiv P n x p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs]
  by_cases ht : (p.1 : ℝ) ≤ M
  · exact ((abs_seqEmpProcDiv_le_abs n x _ _).trans
      (abs_seqEmpProc_le_of_le_natCast hGi (hG p.2 p.2.2) n M x ht)).trans (le_max_left _ _)
  · push Not at ht
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hmax : max (p.1 : ℝ) 1 = p.1 := max_eq_left (by linarith)
    rw [seqEmpProcDiv, hmax, abs_div, abs_of_pos (by linarith : (0 : ℝ) < p.1)]
    exact (h p.2 p.2.2 p.1 ht.le).le.trans (le_max_right _ _)

/-- **Time rescaling with truncation**: for `z ∈ ℓ^∞([0, 1] × 𝓕)`,
`(R_M z)(t, f) = √M z(t/M, f)/(t ∨ 1)` for `t ≤ M` and `0` for `t > M`. It maps `ℤ_{Mn}` on
`[0, 1] × 𝓕` to `ℤₙ/(t ∨ 1)` truncated at time `M`
(`rescaleDivLInf_seqEmpProcLInf_apply`). -/
noncomputable def rescaleDivLInf (𝓕 : Set (𝒳 → ℝ)) (M : ℕ)
    (z : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)) : LInf (Set.Ici (0 : ℝ) × 𝓕) :=
  ⟨fun p => if h : (p.1 : ℝ) ≤ M then
      √(M : ℝ) * z (⟨(p.1 : ℝ) / M, div_nonneg p.1.2 (Nat.cast_nonneg M),
        div_le_one_of_le₀ h (Nat.cast_nonneg M)⟩, p.2) / max (p.1 : ℝ) 1 else 0,
    memℓp_infty_iff.2 ⟨√(M : ℝ) * ‖z‖, by
      rintro _ ⟨p, rfl⟩
      dsimp only
      split_ifs with h
      · have h1 : (1 : ℝ) ≤ max (p.1 : ℝ) 1 := le_max_right _ 1
        rw [Real.norm_eq_abs, abs_div,
          abs_of_pos (lt_of_lt_of_le one_pos h1 : (0 : ℝ) < max (p.1 : ℝ) 1), abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (div_le_self (by positivity) h1).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm.le.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero z _))
          (Real.sqrt_nonneg _)
      · simp only [norm_zero]
        positivity⟩⟩

omit [MeasurableSpace 𝒳] in
theorem continuous_rescaleDivLInf (𝓕 : Set (𝒳 → ℝ)) (M : ℕ) :
    Continuous (rescaleDivLInf 𝓕 M) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(M : ℝ)) fun z w => ?_).continuous
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  rw [FunLike.coe_sub, Pi.sub_apply]
  show ‖(if h : (p.1 : ℝ) ≤ M then _ else 0) - (if h : (p.1 : ℝ) ≤ M then _ else 0)‖ ≤ _
  split_ifs with h
  · set q : Set.Icc (0 : ℝ) 1 × 𝓕 := (⟨(p.1 : ℝ) / M, div_nonneg p.1.2 (Nat.cast_nonneg M),
        div_le_one_of_le₀ h (Nat.cast_nonneg M)⟩, p.2)
    have h1 : (1 : ℝ) ≤ max (p.1 : ℝ) 1 := le_max_right _ 1
    have e : √(M : ℝ) * z q / max (p.1 : ℝ) 1 - √(M : ℝ) * w q / max (p.1 : ℝ) 1 =
        √(M : ℝ) * (z - w) q / max (p.1 : ℝ) 1 := by
      rw [FunLike.coe_sub, Pi.sub_apply]
      ring
    rw [e, Real.norm_eq_abs, abs_div,
      abs_of_pos (lt_of_lt_of_le one_pos h1 : (0 : ℝ) < max (p.1 : ℝ) 1), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_self (by positivity) h1).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm.le.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _))
      (Real.sqrt_nonneg _)
  · simp only [sub_zero, norm_zero]
    positivity

/-- The rescaled `ℤ_{Mn}` is `ℤₙ/(t ∨ 1)` truncated at time `M`. -/
theorem rescaleDivLInf_seqEmpProcLInf_apply (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {M : ℕ} (hM : 0 < M) (n : ℕ)
    (x : ℕ → 𝒳) (p : Set.Ici (0 : ℝ) × 𝓕) :
    rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x) p =
      if (p.1 : ℝ) ≤ M then seqEmpProcDiv P n x p.1 p.2 else 0 := by
  show (if h : (p.1 : ℝ) ≤ M then √(M : ℝ) * seqEmpProc P (M * n) x ((p.1 : ℝ) / M) p.2 /
    max (p.1 : ℝ) 1 else 0) = _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  split_ifs with h
  · have h1 : ((M * n : ℕ) : ℝ) * ((p.1 : ℝ) / M) = n * p.1 := by
      push_cast
      field_simp
    have h2 : √(M : ℝ) * (√((M * n : ℕ) : ℝ))⁻¹ = (√(n : ℝ))⁻¹ := by
      push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hM').ne', one_mul]
    simp only [seqEmpProcDiv, seqEmpProc]
    rw [h1, ← mul_assoc, h2]
  · rfl

/-- **The distance to the truncation**: for `M ≥ 1`, if the process and its truncation at time
`M` are more than `δ` apart, then `|ℤₙ(t, f)|/t ≥ δ` for some `t ≥ M` and `f ∈ 𝓕`. -/
theorem setOf_lt_dist_rescaleDivLInf_subset (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    {x : ℕ → 𝒳 | δ < dist (seqEmpProcDivLInf P 𝓕 n x)
        (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x))} ⊆
      {x | ∃ f ∈ 𝓕, ∃ t : ℝ, (M : ℝ) ≤ t ∧ δ ≤ |seqEmpProc P n x t f| / t} := by
  intro x hx
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hc
  have hmem := memℓp_seqEmpProcDiv hGi hG hM n x hc
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx' : δ < dist (seqEmpProcDivLInf P 𝓕 n x)
      (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) := hx
  refine (not_lt.2 ?_) hx'
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hδ.le fun p => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, seqEmpProcDivLInf_apply_of_memℓp P 𝓕 n x hmem,
    rescaleDivLInf_seqEmpProcLInf_apply P hGi hG (by omega) n x]
  split_ifs with ht
  · simp only [sub_self, norm_zero]
    exact hδ.le
  · push Not at ht
    have hmax : max (p.1 : ℝ) 1 = p.1 := max_eq_left (by linarith)
    rw [sub_zero, Real.norm_eq_abs, seqEmpProcDiv, hmax, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < p.1)]
    exact (hc p.2 p.2.2 p.1 ht.le).le

end Process

/-! ### The tail bound -/

section Tail

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `‖ℙ_k − P‖_𝓕 = k^{-1/2} ‖𝔾_k‖_𝓕` on the canonical space. -/
theorem canonEmpiricalSup_eq_mul_empProcSup (𝓕 : Set (𝒳 → ℝ)) {k : ℕ} (hk : 0 < k)
    (ω : ℕ → 𝒳) :
    canonEmpiricalSup P 𝓕 k ω = ENNReal.ofReal (√(k : ℝ))⁻¹ *
      empProcSup P 𝓕 (fun i : Fin k => canonSample i ω) := by
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [canonEmpiricalSup, empProcSup, ENNReal.mul_iSup]
  refine iSup_congr fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsq.le), empProc_eq_sqrt_mul, abs_mul,
    abs_of_nonneg hsq.le, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  congr 2
  unfold empDev
  rw [Fin.sum_univ_eq_sum_range (fun i => f (canonSample i ω)) k]

/-- **The tail bound toward Problem 2.12.5** (p. 322): if `𝓕` is pointwise measurable with an
integrable envelope and `E‖𝔾_k‖_𝓕 ≤ C` for all `k`, then for natural `M ≥ 1`, `n ≥ 1` and
`δ > 0`, `P^∞(∃ f ∈ 𝓕, ∃ t ≥ M : |ℤₙ(t, f)|/t ≥ δ) ≤ C/(√M δ)`. Proof: Doob's inequality for
the reverse submartingale `‖ℙ_m − P‖_𝓕` (Lemma 2.4.6, `mul_measure_exists_seqEmpProc_div_le`)
and `E‖ℙ_{Mn} − P‖_𝓕 = (Mn)^{-1/2} E‖𝔾_{Mn}‖_𝓕`. -/
theorem measure_tail_seqEmpProc_le {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {C : ℝ}
    (hC : ∀ k : ℕ, ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin k => canonSample i ω) ∂canonLaw P ≤
      ENNReal.ofReal C) {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    canonLaw P {x | ∃ f ∈ 𝓕, ∃ t : ℝ, (M : ℝ) ≤ t ∧ δ ≤ |seqEmpProc P n x t f| / t} ≤
      ENNReal.ofReal (C / (√(M : ℝ) * δ)) := by
  obtain ⟨hFm, 𝓖, h𝓖, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖 hg)
  have hT : (0 : ℝ) < M := by exact_mod_cast hM
  have hkey := mul_measure_exists_seqEmpProc_div_le P h𝓖 h𝓖c h𝓖m happrox hGi hG
    (by omega : 0 < n) hT hδ
  have hk : max 1 ⌊(n : ℝ) * (M : ℝ)⌋₊ = n * M := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
    exact max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  rw [hk] at hkey
  have hnM : 0 < n * M := Nat.mul_pos (by omega) (by omega)
  have hsqk : 0 < √((n * M : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hnM)
  have hint : ∫⁻ ω, canonEmpiricalSup P 𝓕 (n * M) ω ∂canonLaw P ≤
      ENNReal.ofReal (√((n * M : ℕ) : ℝ))⁻¹ * ENNReal.ofReal C := by
    simp_rw [canonEmpiricalSup_eq_mul_empProcSup 𝓕 hnM]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hC _
  have hrw : √(n : ℝ) * ((√((n * M : ℕ) : ℝ))⁻¹ * C) = C / √(M : ℝ) := by
    have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hM' : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 hT
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hmain : ENNReal.ofReal δ * canonLaw P
      {x | ∃ f ∈ 𝓕, ∃ t : ℝ, (M : ℝ) ≤ t ∧ δ ≤ |seqEmpProc P n x t f| / t} ≤
      ENNReal.ofReal (C / √(M : ℝ)) := by
    refine hkey.trans ?_
    calc ENNReal.ofReal √(n : ℝ) * ∫⁻ ω, canonEmpiricalSup P 𝓕 (n * M) ω ∂canonLaw P
        ≤ ENNReal.ofReal √(n : ℝ) *
          (ENNReal.ofReal (√((n * M : ℕ) : ℝ))⁻¹ * ENNReal.ofReal C) := by gcongr
      _ = ENNReal.ofReal (C / √(M : ℝ)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsqk.le), ← ENNReal.ofReal_mul
            (Real.sqrt_nonneg _), hrw]
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  set A := {x : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ t : ℝ, (M : ℝ) ≤ t ∧ δ ≤ |seqEmpProc P n x t f| / t}
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hT
  calc canonLaw P A = (ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal δ * canonLaw P A) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hδ' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal (C / √(M : ℝ)) := by gcongr
    _ = ENNReal.ofReal (C / (√(M : ℝ) * δ)) := by
        rw [← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
        congr 1
        field_simp

end Tail

/-! ### Problem 2.12.5 -/

section Main

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [MeasurableSpace 𝒳] in
theorem exists_nat_div_sqrt_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ C / √(M : ℝ) ≤ ε := by
  refine ⟨⌈(C / ε) ^ 2⌉₊ + 1, by omega, ?_⟩
  have hM : (0 : ℝ) < ((⌈(C / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by positivity
  have hs : 0 < √(((⌈(C / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 hM
  have h1 : C / ε ≤ √(((⌈(C / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    push_cast
    linarith [Nat.le_ceil ((C / ε) ^ 2)]
  rw [div_le_iff₀ hε] at h1
  rw [div_le_iff₀ hs]
  linarith

/-- **The paths of `ℤₙ/(t ∨ 1)` are bounded almost surely** (`n ≥ 1`), under the hypotheses of
`measure_tail_seqEmpProc_le`: unbounded paths have `sup_{t ≥ M} ‖ℤₙ(t, ·)‖_𝓕/t ≥ 1` for every
`M`, an event of probability at most `C/√M`. -/
theorem measure_not_memℓp_seqEmpProcDiv {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {C : ℝ}
    (hC : ∀ k : ℕ, ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin k => canonSample i ω) ∂canonLaw P ≤
      ENNReal.ofReal C) {n : ℕ} (hn : 1 ≤ n) :
    canonLaw P {x | ¬ Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞} =
      0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨M, hM, hCM⟩ := exists_nat_div_sqrt_le C (ε := (ε : ℝ)) (by exact_mod_cast hε)
  have hsub : {x | ¬ Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞} ⊆
      {x | ∃ f ∈ 𝓕, ∃ t : ℝ, (M : ℝ) ≤ t ∧ 1 ≤ |seqEmpProc P n x t f| / t} := by
    intro x hx
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hc
    exact hx (memℓp_seqEmpProcDiv hGi hG hM n x hc)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (C / (√(M : ℝ) * 1)) :=
        measure_tail_seqEmpProc_le hpm hGi hG hC hM hn one_pos
    _ ≤ 0 + (ε : ℝ≥0∞) := by
        rw [mul_one, zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hCM

/-- The truncations at time `M` are asymptotically tight: they are continuous images
(`rescaleDivLInf`) of `ℤ_{Mn}` on `[0, 1] × 𝓕`, which converges weakly to a tight limit by
Theorem 2.12.1 (`IsDonskerL2.exists_weakConv_seqEmpProcLInf`). -/
theorem asymptoticallyTight_rescaleDivLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    {M : ℕ} (hM : 1 ≤ M) :
    AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n x => rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) atTop := by
  obtain ⟨ν, hν, htν, hconv, -⟩ := hD.exists_weakConv_seqEmpProcLInf hFm hGi hG hsep
  have ht := AsymptoticallyTight.comp_tendsto (hconv.asymptoticallyTight_of_isTight htν)
    (ψ := fun n => M * n)
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id)
  exact ht.comp_continuous (continuous_rescaleDivLInf 𝓕 M)

/-- **Asymptotic tightness of `ℤₙ/(t ∨ 1)` in `ℓ^∞([0, ∞) × 𝓕)`** (toward Problem 2.12.5):
the truncations at time `M` are asymptotically tight and approximate the process within `δ`
outside an event of probability at most `C/(√M δ)`, uniformly in `n`
(`asymptoticallyTight_of_forall_isCompact`). -/
theorem asymptoticallyTight_seqEmpProcDivLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    AsymptoticallyTight (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x)
      atTop := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  refine asymptoticallyTight_of_forall_isCompact fun ε δ hε hδ => ?_
  obtain ⟨M, hM, hCM⟩ := exists_nat_div_sqrt_le C (ε := ε / 2 * (δ / 2)) (by positivity)
  obtain ⟨K, hK, hKl⟩ :=
    asymptoticallyTight_rescaleDivLInf hD hpm.1 hGi hG hsep hM (ε / 2) (half_pos hε)
  refine ⟨K, hK, ?_⟩
  have hsub : ∀ n : ℕ, 1 ≤ n →
      canonLaw P {x | seqEmpProcDivLInf P 𝓕 n x ∉ thickening δ K} ≤
        canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x) ∉
          thickening (δ / 2) K} + ENNReal.ofReal (ε / 2) := by
    intro n hn
    refine (measure_mono (t := {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x) ∉
        thickening (δ / 2) K} ∪ {x | δ / 2 < dist (seqEmpProcDivLInf P 𝓕 n x)
          (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x))}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    · intro x hx
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hc
      obtain ⟨a, ha, hda⟩ := mem_thickening_iff.1 hc.1
      refine hx (mem_thickening_iff.2 ⟨a, ha, ?_⟩)
      calc dist (seqEmpProcDivLInf P 𝓕 n x) a
          ≤ dist (seqEmpProcDivLInf P 𝓕 n x)
              (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) +
            dist (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) a :=
          dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hc.2 hda
        _ = δ := add_halves δ
    · refine (measure_mono (setOf_lt_dist_rescaleDivLInf_subset P hGi hG hM n
        (half_pos hδ))).trans ((measure_tail_seqEmpProc_le hpm hGi hG hC hM hn
          (half_pos hδ)).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [← div_div, div_le_iff₀ (half_pos hδ)]
      exact hCM
  calc limsup (fun n => canonLaw P {x | seqEmpProcDivLInf P 𝓕 n x ∉ thickening δ K}) atTop
      ≤ limsup (fun n => canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)
          ∉ thickening (δ / 2) K} + ENNReal.ofReal (ε / 2)) atTop :=
        limsup_le_limsup (Eventually.mono (eventually_ge_atTop 1) hsub)
    _ ≤ limsup (fun n => canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)
          ∉ thickening (δ / 2) K}) atTop + limsup (fun _ : ℕ => ENNReal.ofReal (ε / 2)) atTop :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [limsup_const]
        exact add_le_add (hKl _ (half_pos hδ)) le_rfl
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Marginal convergence of `ℤₙ/(t ∨ 1)`** (toward Problem 2.12.5): at finitely many points
`(tⱼ, fⱼ)` of `[0, ∞) × 𝓕` the marginals converge to the centred Gaussian law with covariance
`(tⱼ ∧ tₗ)(Pfⱼfₗ − PfⱼPfₗ)/((tⱼ ∨ 1)(tₗ ∨ 1))`. Proof: with a natural `M ≥ max tⱼ`, the vector
is `(Mn)^{-1/2} ∑_{i < ⌊Mn tⱼ/M⌋} gⱼ(Xᵢ)` for `gⱼ = (√M/(tⱼ ∨ 1))(fⱼ − Pfⱼ)` (on the event of
bounded paths), and the Lindeberg–Feller theorem applies at the sample size `Mn`
(`weakConv_pi_partialSumVec`). -/
theorem weakConv_coordVec_seqEmpProcDivLInf {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {C : ℝ}
    (hC : ∀ k : ℕ, ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin k => canonSample i ω) ∂canonLaw P ≤
      ENNReal.ofReal C) (k : ℕ) (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n x => coordVec c (seqEmpProcDivLInf P 𝓕 n x)) atTop
      (multivariateGaussian 0 (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2
        (c l).2 / (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := by
  obtain ⟨M, hM, hcM⟩ : ∃ M : ℕ, 1 ≤ M ∧ ∀ j, ((c j).1 : ℝ) ≤ M := by
    refine ⟨⌈∑ j, ((c j).1 : ℝ)⌉₊ + 1, by omega, fun j => ?_⟩
    have h1 : ((c j).1 : ℝ) ≤ ∑ j, ((c j).1 : ℝ) :=
      Finset.single_le_sum (f := fun j => ((c j).1 : ℝ)) (fun j _ => (c j).1.2)
        (Finset.mem_univ j)
    have h2 := Nat.le_ceil (∑ j, ((c j).1 : ℝ))
    push_cast
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set a : Fin k → ℝ := fun j => √(M : ℝ) / max ((c j).1 : ℝ) 1 with hadef
  set s : Fin k → ℝ := fun j => ((c j).1 : ℝ) / M with hsdef
  set g : Fin k → 𝒳 → ℝ := fun j y =>
    a j * (((c j).2 : 𝒳 → ℝ) y - ∫ z, ((c j).2 : 𝒳 → ℝ) z ∂P) with hgdef
  have hs0 : ∀ j, 0 ≤ s j := fun j => div_nonneg (c j).1.2 hM'.le
  have hs1 : ∀ j, s j ≤ 1 := fun j => div_le_one_of_le₀ (hcM j) hM'.le
  have hgm : ∀ j, Measurable (g j) := fun j => ((hpm.1 _ (c j).2.2).sub_const _).const_mul _
  have hg2 : ∀ j, MemLp (g j) 2 P := fun j =>
    ((hf2 _ (c j).2.2).sub (memLp_const _)).const_mul _
  have hg0 : ∀ j, ∫ x, g j x ∂P = 0 := fun j => by
    simp only [hgdef]
    rw [integral_const_mul, integral_sub ((hf2 _ (c j).2.2).integrable one_le_two)
      (integrable_const _), integral_const]
    simp
  have hp := weakConv_pi_partialSumVec (P := P) s hs0 hs1 g hgm hg2 hg0
  have hF : ∀ n : ℕ, Measurable fun (y : Fin n → 𝒳) => (WithLp.toLp 2 fun j =>
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s j⌋₊ then (1 : ℝ) else 0) *
        g j (y i) : EuclideanSpace ℝ (Fin k)) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (Finset.measurable_sum _ fun i _ => ((hgm j).comp (measurable_pi_apply i)).const_mul _
        ).const_mul _)
  have ht := weakConv_sample_of_weakConv_pi measurable_canonSample (iIndepFun_canonSample P)
    (map_canonSample P) hF hp
  have hmat : (Matrix.of fun j l => min (s j) (s l) * ∫ x, g j x * g l x ∂P) =
      Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
        (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1) := by
    ext j l
    simp only [Matrix.of_apply, hsdef, hgdef, hadef, kieferMullerCov]
    have hj : (0 : ℝ) < max ((c j).1 : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hl : (0 : ℝ) < max ((c l).1 : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have e : ∀ y, √(M : ℝ) / max ((c j).1 : ℝ) 1 *
        (((c j).2 : 𝒳 → ℝ) y - ∫ z, ((c j).2 : 𝒳 → ℝ) z ∂P) *
        (√(M : ℝ) / max ((c l).1 : ℝ) 1 *
          (((c l).2 : 𝒳 → ℝ) y - ∫ z, ((c l).2 : 𝒳 → ℝ) z ∂P)) =
        (M / (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1)) *
          ((((c j).2 : 𝒳 → ℝ) y - ∫ z, ((c j).2 : 𝒳 → ℝ) z ∂P) *
            (((c l).2 : 𝒳 → ℝ) y - ∫ z, ((c l).2 : 𝒳 → ℝ) z ∂P)) := fun y => by
      have hsq : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt hM'.le
      rw [show (M : ℝ) / (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1) =
        √(M : ℝ) * √(M : ℝ) / (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1) by rw [hsq]]
      ring
    simp_rw [e]
    rw [integral_const_mul, min_div_div_right hM'.le]
    field_simp
  rw [hmat] at ht
  have htM : WeakConv (fun _ : ℕ => canonLaw P) (fun n (ω : ℕ → 𝒳) =>
      (WithLp.toLp 2 fun j => (√((M * n : ℕ) : ℝ))⁻¹ * ∑ i : Fin (M * n),
        (if (i : ℕ) < ⌊((M * n : ℕ) : ℝ) * s j⌋₊ then (1 : ℝ) else 0) *
          g j (canonSample i ω) : EuclideanSpace ℝ (Fin k))) atTop _ := fun b =>
    (ht b).comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id)
  refine htM.of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono_null ?_ (measure_not_memℓp_seqEmpProcDiv hpm hGi hG hC hn)).symm
  intro x hx hmem
  simp only [Set.mem_ofPred_eq] at hx
  refine absurd hx (not_lt.2 (le_of_eq_of_le ?_ hε.le))
  rw [dist_eq_zero]
  simp only [coordVec]
  congr 1
  funext j
  rw [seqEmpProcDivLInf_apply_of_memℓp P 𝓕 n x hmem]
  have hfl : ⌊((M * n : ℕ) : ℝ) * s j⌋₊ = ⌊(n : ℝ) * (c j).1⌋₊ := by
    congr 1
    simp only [hsdef]
    push_cast
    field_simp
  have hle : ⌊(n : ℝ) * (c j).1⌋₊ ≤ M * n := by
    refine Nat.floor_le_of_le ?_
    push_cast
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left (hcM j) (Nat.cast_nonneg n)
  rw [hfl, sum_fin_indicator_mul (fun i => g j (canonSample i x)) hle]
  simp only [hgdef, hadef, seqEmpProcDiv, seqEmpProc, centredPartialSum, canonSample]
  rw [← Finset.mul_sum]
  have hj : (0 : ℝ) < max ((c j).1 : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM'
  have key : ∀ S : ℝ, (√((M * n : ℕ) : ℝ))⁻¹ * (√(M : ℝ) / max ((c j).1 : ℝ) 1 * S) =
      (√(n : ℝ))⁻¹ * S / max ((c j).1 : ℝ) 1 := by
    intro S
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
    field_simp
  exact key _

/-- **Problem 2.12.5** (van der Vaart and Wellner (2023), p. 322): the sequential empirical
process divided by `t ∨ 1`, `(t, f) ↦ ℤₙ(t, f)/(t ∨ 1)`, converges weakly in
`ℓ^∞([0, ∞) × 𝓕)`. Precisely: let `𝓕` be a nonempty pointwise measurable class
(`IsPointwiseMeasurable`) that is Donsker in the library's `L₂` form (`IsDonskerL2`), pointwise
separable (`IsPointwiseSeparable`), with an integrable envelope `G`. Then on the canonical
product space `(𝒳^∞, P^∞)`, `ℤₙ/(t ∨ 1)` (`seqEmpProcDivLInf`) converges weakly to a tight Borel
probability measure on `ℓ^∞([0, ∞) × 𝓕)` with centred Gaussian marginals of covariance
`(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`, the law of `ℤ(t, f)/(t ∨ 1)` for a Kiefer–Müller
process `ℤ` on `[0, ∞) × 𝓕`.

Hypotheses relative to the book: the book assumes only that `𝓕` is Donsker. The library's
Theorem 2.12.1 (`IsDonskerL2.exists_weakConv_seqEmpProcLInf`) needs pointwise separability and
an integrable envelope; pointwise measurability gives the reverse submartingale of Lemma 2.4.6
and `sup_k E‖𝔾_k‖_𝓕 < ∞` (Lemma 2.3.11). The process is defined as `0` on the null set of
unbounded paths (`measure_not_memℓp_seqEmpProcDiv`). -/
theorem exists_weakConv_seqEmpProcDivLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  have ht := asymptoticallyTight_seqEmpProcDivLInf hD hpm hGi hG hsep
  have hm := fun k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) =>
    weakConv_coordVec_seqEmpProcDivLInf hpm hD.1 hGi hG hC k c
  exact exists_weakConv_of_asymptoticallyTight _ ht hm

end Main

/-! ### Problem 2.12.6 -/

section Supremum

/-- The restriction of `z ∈ ℓ^∞([0, ∞) × 𝓕)` to `[1, ∞) × 𝓕`. -/
noncomputable def restrictFromOneLInf (𝓕 : Set (𝒳 → ℝ)) (z : LInf (Set.Ici (0 : ℝ) × 𝓕)) :
    LInf {p : Set.Ici (0 : ℝ) × 𝓕 // 1 ≤ (p.1 : ℝ)} :=
  ⟨fun p => z p.1, memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨p, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

/-- The functional `z ↦ sup_{t ≥ 1, f ∈ 𝓕} |z(t, f)|` on `ℓ^∞([0, ∞) × 𝓕)`, the norm of the
restriction of `z` to `[1, ∞) × 𝓕`. -/
noncomputable def supFromOneLInf (𝓕 : Set (𝒳 → ℝ)) (z : LInf (Set.Ici (0 : ℝ) × 𝓕)) : ℝ :=
  ‖restrictFromOneLInf 𝓕 z‖

omit [MeasurableSpace 𝒳] in
theorem abs_apply_le_supFromOneLInf (𝓕 : Set (𝒳 → ℝ)) (z : LInf (Set.Ici (0 : ℝ) × 𝓕))
    (p : Set.Ici (0 : ℝ) × 𝓕) (hp : 1 ≤ (p.1 : ℝ)) : |z p| ≤ supFromOneLInf 𝓕 z := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (restrictFromOneLInf 𝓕 z) ⟨p, hp⟩

omit [MeasurableSpace 𝒳] in
theorem supFromOneLInf_le {𝓕 : Set (𝒳 → ℝ)} (z : LInf (Set.Ici (0 : ℝ) × 𝓕)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ p : Set.Ici (0 : ℝ) × 𝓕, 1 ≤ (p.1 : ℝ) → |z p| ≤ B) :
    supFromOneLInf 𝓕 z ≤ B :=
  lp.norm_le_of_forall_le hB fun p => by
    rw [Real.norm_eq_abs]
    exact h p.1 p.2

omit [MeasurableSpace 𝒳] in
theorem continuous_supFromOneLInf (𝓕 : Set (𝒳 → ℝ)) : Continuous (supFromOneLInf 𝓕) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : ∀ z w : LInf (Set.Ici (0 : ℝ) × 𝓕),
      supFromOneLInf 𝓕 z ≤ supFromOneLInf 𝓕 w + ‖z - w‖ := fun z w =>
    supFromOneLInf_le z (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun p hp => by
      have e : z p = w p + (z - w) p := by rw [FunLike.coe_sub, Pi.sub_apply]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (abs_apply_le_supFromOneLInf 𝓕 w p hp) ?_)
      rw [← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
  have h2 := h1 z w
  have h3 := h1 w z
  rw [← norm_neg (w - z), neg_sub] at h3
  constructor <;> linarith

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- On a sample with bounded path, `sup_{t ≥ 1} ‖ℤₙ(t, ·)/(t ∨ 1)‖_𝓕` is
`sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` (`iSup_abs_seqEmpProc_div_eq`), `n ≥ 1`. -/
theorem supFromOneLInf_seqEmpProcDivLInf (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 0 < n)
    (x : ℕ → 𝒳)
    (hmem : Memℓp (fun p : Set.Ici (0 : ℝ) × 𝓕 => seqEmpProcDiv P n x p.1 p.2) ∞) :
    supFromOneLInf 𝓕 (seqEmpProcDivLInf P 𝓕 n x) =
      (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal := by
  rw [← iSup_abs_seqEmpProc_div_eq P 𝓕 hn x]
  set S := supFromOneLInf 𝓕 (seqEmpProcDivLInf P 𝓕 n x)
  have hS0 : 0 ≤ S := norm_nonneg _
  have hval : ∀ (f : 𝒳 → ℝ) (hf : f ∈ 𝓕) (t : ℝ) (ht : 1 ≤ t),
      |seqEmpProc P n x t f| / t = |seqEmpProcDivLInf P 𝓕 n x (⟨t, by
        show (0 : ℝ) ≤ t; linarith⟩, ⟨f, hf⟩)| := by
    intro f hf t ht
    rw [seqEmpProcDivLInf_apply_of_memℓp P 𝓕 n x hmem]
    show _ = |seqEmpProc P n x t f / max t 1|
    rw [max_eq_left ht, abs_div, abs_of_pos (by linarith : (0 : ℝ) < t)]
  have hle : ⨆ (f ∈ 𝓕) (t : ℝ) (_ : 1 ≤ t), ENNReal.ofReal (|seqEmpProc P n x t f| / t) ≤
      ENNReal.ofReal S := by
    refine iSup₂_le fun f hf => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
    rw [hval f hf t ht]
    exact abs_apply_le_supFromOneLInf 𝓕 _ _ ht
  have hne : ⨆ (f ∈ 𝓕) (t : ℝ) (_ : 1 ≤ t), ENNReal.ofReal (|seqEmpProc P n x t f| / t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm ?_ ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 hle |>.trans
    (by rw [ENNReal.toReal_ofReal hS0]))
  refine supFromOneLInf_le _ ENNReal.toReal_nonneg fun p hp => ?_
  have h := hval p.2 p.2.2 p.1 hp
  have hp' : (⟨(⟨(p.1 : ℝ), _⟩ : Set.Ici (0 : ℝ)), (⟨(p.2 : 𝒳 → ℝ), p.2.2⟩ : 𝓕)⟩ :
      Set.Ici (0 : ℝ) × 𝓕) = p := rfl
  rw [hp'] at h
  rw [← h, ← ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _)
    (by linarith : (0 : ℝ) ≤ p.1))]
  refine (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).2 ?_
  exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => ⨆ (t : ℝ) (_ : 1 ≤ t),
    ENNReal.ofReal (|seqEmpProc P n x t g| / t)) (p.2 : 𝒳 → ℝ) p.2.2
    (le_iSup₂_of_le (f := fun (t : ℝ) (_ : 1 ≤ t) =>
      ENNReal.ofReal (|seqEmpProc P n x t (p.2 : 𝒳 → ℝ)| / t)) (p.1 : ℝ) hp le_rfl)

/-- **Problem 2.12.6, convergence part** (van der Vaart and Wellner (2023), p. 322):
convergence of `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕`, with the limit in the form of Problem 2.12.5.
Under the hypotheses of
`exists_weakConv_seqEmpProcDivLInf`, `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly, to the
law of `sup_{t ≥ 1} sup_{f ∈ 𝓕} |z(t, f)|` under the limit law `ν` of Problem 2.12.5 (tight, with
centred Gaussian marginals of covariance `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`; for `s, t ≥ 1`
these are the laws of `ℤ(t, f)/t` for a Kiefer–Müller process `ℤ`). The supremum is taken in
`[0, ∞]` and converted to a real number (it is finite almost surely). Proof: the continuous
mapping theorem for `z ↦ sup_{t ≥ 1} ‖z(t, ·)‖_𝓕` (`supFromOneLInf`) and the identity
`sup_{t ≥ 1} ‖ℤₙ(t, ·)‖_𝓕/t = sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` (`iSup_abs_seqEmpProc_div_eq`).

Compared with the book: the book identifies the limit as the law of
`sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕`, through time reversal (Problem 2.12.4); this identification is
`weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller`
(`EmpiricalProcess.Donsker.SequentialHalfLineLimit`). The hypotheses are those of Problem 2.12.5. -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1)))) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (ν.map (supFromOneLInf 𝓕)) := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  obtain ⟨ν, hν, htν, hconv, hmarg⟩ := exists_weakConv_seqEmpProcDivLInf hD hpm hGi hG hsep
  refine ⟨ν, hν, htν, hmarg, ?_⟩
  have hc := continuous_supFromOneLInf 𝓕
  have : IsProbabilityMeasure (ν.map (supFromOneLInf 𝓕)) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 hν
  refine (hconv.map hc).of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono_null ?_ (measure_not_memℓp_seqEmpProcDiv hpm hGi hG hC hn)).symm
  intro x hx hmem
  simp only [Set.mem_ofPred_eq] at hx
  refine absurd hx (not_lt.2 (le_of_eq_of_le ?_ hε.le))
  rw [dist_eq_zero]
  exact supFromOneLInf_seqEmpProcDivLInf 𝓕 (by omega) x hmem

end Supremum

/-! ### Non-vacuity -/

section Examples

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Non-vacuity of Problem 2.12.5**: a nonempty finite class of measurable square-integrable
functions with an integrable envelope satisfies every hypothesis of
`exists_weakConv_seqEmpProcDivLInf`. For `𝓕 = {id}` on `ℝ` and a law with finite variance this
is the weak convergence of the partial-sum process `n^{-1/2} ∑_{i < ⌊nt⌋} (Xᵢ − EX)/(t ∨ 1)` on
`[0, ∞)`. -/
theorem exists_weakConv_seqEmpProcDivLInf_of_finite {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hfin : 𝓕.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) :=
  exists_weakConv_seqEmpProcDivLInf (isDonskerL2_of_finite hfin h2)
    (isPointwiseMeasurable_of_countable hfin.countable hFm) hGi hG
    (isPointwiseSeparable_of_forall subset_rfl hfin.countable fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

/-- **Non-vacuity of Problem 2.12.6**: for a nonempty finite class of measurable
square-integrable functions with an integrable envelope, `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges
weakly (`weakConv_iSup_sqrt_mul_canonEmpiricalSup`). For `𝓕 = {id}` on `ℝ` this is
`sup_{m ≥ n} √n |X̄_m − EX|`, the statistic of Müller (1968). -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_finite {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hfin : 𝓕.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1)))) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (ν.map (supFromOneLInf 𝓕)) :=
  weakConv_iSup_sqrt_mul_canonEmpiricalSup (isDonskerL2_of_finite hfin h2)
    (isPointwiseMeasurable_of_countable hfin.countable hFm) hGi hG
    (isPointwiseSeparable_of_forall subset_rfl hfin.countable fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

end Examples

end EmpiricalProcess
