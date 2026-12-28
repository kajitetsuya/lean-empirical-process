/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizeDonsker
import EmpiricalProcess.Donsker.SequentialContinuousVersion

/-!
# Theorem 3.6.2 on `[0, M] × 𝓕` for real `M` and arbitrary Donsker classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1,
Theorem 3.6.2 (mixing Donsker theorem, p. 488). Let `𝓕` be a `P`-Donsker class in the book's
sense (`IsDonsker`, p. 130) with measurable members, and let
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` be the sequential empirical process on
`[0, M] × 𝓕`. The book's theorem asserts, for `νₙ → ν` in probability, that
`(ℤₙ, νₙ) ⇝ (ℤ, ν)` in `ℓ^∞([0, M] × 𝓕) × 𝔻` with `ℤ` a Kiefer–Müller process independent of
`ν`. Here `M` is any real number.

**Reading issue in the statement (p. 488).** Theorem 3.6.2 writes `ℓ^∞([0, M] × 𝓕)` without
quantifying `M`; the only `M` in the vicinity is the "for some number `M`" of the proof of
Theorem 3.6.1 (the bound `N_n/n ≤ M`). The statement is read here as holding for every `M > 0`
(indeed for every real `M`), which is what is formalized.

The observations are the coordinates of the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)` for an
arbitrary probability space `(𝒵, Q)`, as in `EmpiricalProcess.Statistics.RandomSampleSizeDonsker`;
`ν` and `νₙ` may depend on the data and on the extra factor.

## Main results

* `seqEmpProcLInfRealOf`: `ℤₙ` on `[0, M] × 𝓕` for real `M`, for any class with
  `sup_f |f(x) − Pf| < ∞` for every `x` (no envelope).
* `IsDonsker.exists_isKieferMullerLaw`: a Kiefer–Müller law (`IsKieferMullerLaw`) on
  `ℓ^∞([0, M] × 𝓕)` exists for every real `M`.
* `IsDonsker.stableConv_seqEmpProcLInfRealOf`: `ℤₙ` converges stably and mixing to `K ⊗ P` for
  the Kiefer–Müller law `K` on `[0, M] × 𝓕` (Theorem 3.6.2 and the remark after it, p. 489).
* `IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk`: **Theorem 3.6.2** for real `M`:
  `(ℤₙ, νₙ) ⇝ K ⊗ (P ∘ ν⁻¹)`.
* Non-vacuity: `exists_isKieferMullerLaw_weakConv_seqEmpProcLInfRealOf_halfStepClass` for the
  half-value steps (not pointwise separable when `P` has no atoms) with the non-integer horizon
  `M = 3/2`, and `kieferMullerLaw_halfStepClass_nondegenerate`: the limit is not degenerate.

## Deviations from the book

* `M` is any real number (the book leaves `M` unquantified, see above; read as every
  `M > 0`); for `M < 0` the index set is empty.
* `E` (the book's Polish `𝔻`) is a separable pseudometric space, not necessarily complete; the
  `νₙ` need not be measurable; convergence is in outer probability.
* The members of `𝓕` are measurable and `𝓕` is nonempty, as in
  `EmpiricalProcess.Statistics.RandomSampleSizeDonsker`.
* Proof: the natural horizon `N = max ⌈M⌉ 1`, where the result is known, followed by the
  continuous restriction to `[0, M] × 𝓕` and uniqueness of the Kiefer–Müller law (Lemma 1.5.3).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **The sequential empirical process on `[0, M] × 𝓕` for real `M`** (p. 488), for any class
with `sup_f |f(x) − Pf| < ∞` for every `x` (p. 130): `ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋}
(f(xᵢ) − Pf)` for `0 ≤ s ≤ M` (`seqEmpProcLInfRealOf_apply`), the restriction of the process on
`[0, N] × 𝓕`, `N = max ⌈M⌉ 1`. -/
noncomputable def seqEmpProcLInfRealOf (P : Measure 𝒳) (hB : IsPointwiseCenteredBounded P 𝓕)
    (M : ℝ) (n : ℕ) (x : ℕ → 𝒳) : LInf (Set.Icc (0 : ℝ) M × 𝓕) :=
  restrictTimeLInf (le_timeCeil M) (seqEmpProcLInfMOf P hB (timeCeil M) n x)

@[simp]
theorem seqEmpProcLInfRealOf_apply (hB : IsPointwiseCenteredBounded P 𝓕) (M : ℝ) (n : ℕ)
    (x : ℕ → 𝒳) (p : Set.Icc (0 : ℝ) M × 𝓕) :
    seqEmpProcLInfRealOf P hB M n x p = seqEmpProc P n x p.1 p.2 := rfl

variable [IsProbabilityMeasure P]

/-- The limit of `ℤₙ` on `[0, 1] × 𝓕` for a Donsker class is a Kiefer–Müller law, and its image
under rescaling to `[0, N] × 𝓕` and restriction to `[0, M] × 𝓕` is the Kiefer–Müller law there. -/
theorem IsDonsker.isKieferMullerLaw_map_restrict [Nonempty 𝓕] (hDon : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L) (M : ℝ) :
    IsKieferMullerLaw P 1 L ∧
      IsKieferMullerLaw P M ((L.map (rescaleTimeLInf (timeCeil M))).map
        (restrictTimeLInf (le_timeCeil M))) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  obtain ⟨L', hLp, hLt, hL', hmarg⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  have hLeq : L' = L := hL'.unique hL
  subst hLeq
  have hKM : IsKieferMullerLaw P 1 L' := isKieferMullerLaw_of_integral_eq hLp hLt hmarg
  exact ⟨hKM, (hKM.map_rescaleTimeLInf hf2 (timeCeil_pos M)).map_restrictTimeLInf _⟩

/-- **Existence of the Kiefer–Müller law on `[0, M] × 𝓕`** (p. 488) for every real `M`, for a
nonempty `P`-Donsker class of measurable functions (`IsDonsker`, p. 130). -/
theorem IsDonsker.exists_isKieferMullerLaw [Nonempty 𝓕] (hDon : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (M : ℝ) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕)), IsKieferMullerLaw P M K := by
  obtain ⟨L, hLp, -, hL, -⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  exact ⟨_, (hDon.isKieferMullerLaw_map_restrict hFm hL M).2⟩

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **Theorem 3.6.2, stable form, for real `M` and an arbitrary Donsker class** (p. 488 and the
remark on p. 489). Let `𝓕` be a nonempty `P`-Donsker class of measurable functions and let the
observations be the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`. For every real `M` and the
Kiefer–Müller law `K` on `[0, M] × 𝓕`, the sequential empirical process `ℤₙ` on `[0, M] × 𝓕`
converges stably and mixing to `K ⊗ (P^∞ ⊗ Q)`: `E* f(ℤₙ) Z → ∫ f dK · E Z` for every
`f ∈ C_b` and every bounded measurable `Z` (`StableConv`, §1.15, p. 114). -/
theorem IsDonsker.stableConv_seqEmpProcLInfRealOf [Nonempty 𝓕] (hDon : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵) [IsProbabilityMeasure Q] (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K) :
    StableConv ((canonLaw P).prod Q) Prod.instMeasurableSpace
      (fun n p => seqEmpProcLInfRealOf P hDon.1 M n (fun i => p.1 i)) atTop
      (K.prod ((canonLaw P).prod Q)) := by
  obtain ⟨L, hLp, -, hL, -⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  obtain ⟨-, hKM⟩ := hDon.isKieferMullerLaw_map_restrict hFm hL M
  have hS := hDon.stableConv_seqEmpProcLInfMOf hFm Q hL (timeCeil M)
  have : IsProbabilityMeasure (L.map (rescaleTimeLInf (𝓕 := 𝓕) (timeCeil M))) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_rescaleTimeLInf _).aemeasurable).2
      inferInstance
  rw [hK.unique hKM]
  exact hS.comp_continuous_prod (continuous_restrictTimeLInf (le_timeCeil M))

/-- **Theorem 3.6.2** (mixing Donsker theorem, p. 488) **for real `M` and an arbitrary Donsker
class**: let `𝓕` be a nonempty `P`-Donsker class of measurable functions (`IsDonsker`, p. 130)
and let the observations be the first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`. Let `M` be real and `K`
the Kiefer–Müller law on `[0, M] × 𝓕` (`IsKieferMullerLaw`: tight, centered Gaussian marginals
with covariance `(s ∧ t)(Pfg − PfPg)`; it exists by `IsDonsker.exists_isKieferMullerLaw`). If
`νₙ → ν` in outer probability for a measurable `ν` with values in a separable pseudometric space
`E`, then `(ℤₙ, νₙ) ⇝ K ⊗ (P ∘ ν⁻¹)` in `ℓ^∞([0, M] × 𝓕) × E`: the limits `ℤ` and `ν` are
independent.

Relative to the book: `M` is any real number; `E` need not be complete; the `νₙ` need not be
measurable; convergence is in outer probability. No `L₂` form, envelope or pointwise
separability is assumed (unlike `weakConv_seqEmpProcLInfReal_prodMk`). -/
theorem IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk [Nonempty 𝓕] (hDon : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵) [IsProbabilityMeasure Q] (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : (ℕ → 𝒳) × 𝒵 → E} (hν : Measurable ν)
    {νn : ℕ → (ℕ → 𝒳) × 𝒵 → E} (hνn : TendstoOuterProb ((canonLaw P).prod Q) νn atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => (seqEmpProcLInfRealOf P hDon.1 M n (fun i => p.1 i), νn n p)) atTop
      (K.prod (((canonLaw P).prod Q).map ν)) := by
  have := hK.1
  refine StableConv.weakConv_prodMk_of_mixing le_rfl ?_ hν hνn
  rw [trim_eq_self]
  exact hDon.stableConv_seqEmpProcLInfRealOf hFm Q M hK

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem 3.6.2 for a non-integer horizon beyond pointwise separability**:
the half-value steps `x ↦ (1 + sign(x − μ))/2` (`halfStepClass`, a Donsker class under every law
`P` on `ℝ`, not pointwise separable when `P` has no atoms), the horizon `M = 3/2`, the extra
factor `(ℝ, N(0, 1))` and `νₙ = ν = Z` its coordinate: `(ℤₙ, Z) ⇝ K ⊗ N(0, 1)` with `K` the
Kiefer–Müller law on `[0, 3/2] × halfStepClass`. -/
theorem exists_isKieferMullerLaw_weakConv_seqEmpProcLInfRealOf_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × halfStepClass)),
      IsKieferMullerLaw P (3 / 2) K ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
        (fun n p => (seqEmpProcLInfRealOf P (isDonsker_halfStepClass P).1 (3 / 2) n
          (fun i => p.1 i), p.2)) atTop (K.prod (gaussianReal 0 1)) := by
  obtain ⟨K, hK⟩ := (isDonsker_halfStepClass P).exists_isKieferMullerLaw
    measurable_halfStepClass (3 / 2)
  refine ⟨K, hK, ?_⟩
  have h := (isDonsker_halfStepClass P).weakConv_seqEmpProcLInfRealOf_prodMk
    measurable_halfStepClass (gaussianReal 0 1) (3 / 2) hK measurable_snd
    (νn := fun _ p => p.2) (fun ε hε => by simp [not_lt.2 hε.le])
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at h

/-- The Kiefer–Müller law of the non-vacuity example is not degenerate: under `P = N(0, 1)` the
coordinate `ℤ(3/2, halfStep 0)` has the positive variance `(3/2) Var(halfStep 0)`. -/
theorem kieferMullerLaw_halfStepClass_nondegenerate
    {K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × halfStepClass))}
    (hK : IsKieferMullerLaw (gaussianReal 0 1) (3 / 2) K) :
    0 < kieferMullerCov (gaussianReal 0 1) (3 / 2) (3 / 2) (halfStep 0) (halfStep 0) ∧
      K.map (coordVec (fun _ : Fin 1 =>
        ((⟨3 / 2, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) (3 / 2)),
          (⟨halfStep 0, 0, rfl⟩ : halfStepClass)))) =
        multivariateGaussian 0 (Matrix.of fun _ _ =>
          kieferMullerCov (gaussianReal 0 1) (3 / 2) (3 / 2) (halfStep 0) (halfStep 0)) := by
  refine ⟨?_, hK.2.2 1 _⟩
  rw [kieferMullerCov_eq_mul_covariance, min_self,
    covariance_self (measurable_halfStep 0).aemeasurable]
  exact mul_pos (by norm_num) variance_halfStep_gaussianReal_pos

end EmpiricalProcess
