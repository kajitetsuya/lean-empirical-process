/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BrownianBridgeExists

/-!
# Kiefer–Müller processes and Brownian sheets: Problems 2.12.4, 2.12.7 and 2.12.8

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12
(pp. 316–322): the Kiefer–Müller process (p. 317) and Problems and Complements 2.12.4, 2.12.7
and 2.12.8 (p. 322).

A Kiefer–Müller process indexed by `S × 𝓕` (`S ⊆ ℝ` a set of times) is a mean-zero Gaussian
process with covariance `cov(Z(s, f), Z(t, g)) = (s ∧ t) K(f, g)`; the book's `K` is
`K(f, g) = Pfg − PfPg` (p. 317). A standard Brownian sheet on `S × U` is a mean-zero Gaussian
process with `cov(S(s, u), S(t, v)) = (s ∧ t)(u ∧ v)` (Problem 2.12.7).

## Main definitions

* `IsKieferMullerProcess S Z μ K`, `IsBrownianSheet S U W μ`, both through the library's
  `IsCenteredGaussianProcess X C μ` (Gaussian finite-dimensional laws, mean zero, covariance
  `C`).

## Main results

* `IsCenteredGaussianProcess.linComb`: finite linear combinations `∑ᵢ cᵢ(s) X(τᵢ(s))` of a centered
  Gaussian process are centered Gaussian, with the bilinear covariance.
* `IsKieferMullerProcess.timeReversal`: **Problem 2.12.4** (time reversal): if `Z` is a
  Kiefer–Müller process on `[1, ∞) × 𝓕`, then `(t, f) ↦ t Z(1/t, f)` is a Kiefer–Müller
  process on `(0, 1] × 𝓕` with the same `K`.
* `IsBrownianSheet.isKieferMullerProcess_sub`: **Problem 2.12.7**: for a standard Brownian sheet
  `S` on `[0, ∞) × [0, 1]`, `S(s, u) − u S(s, 1)` is a Kiefer–Müller process on
  `[0, ∞) × [0, 1]` with `K(u, v) = u ∧ v − uv`, which is `Pfg − PfPg` for the uniform law on
  `[0, 1]` and `f = 1_{[0, u]}`, `g = 1_{[0, v]}` (`integral_indicator_Icc_mul_sub_uniform`).
  Continuity of the paths transfers from `S` (`continuous_brownianSheet_sub`).
* **Problem 2.12.8**: for a standard Brownian sheet `S` on `[0, 1]²`,
  `IsBrownianSheet.ae_eq_zero_sheetPinnedCorner_iff`: `S(s, u) − su S(1, 1) = 0` almost surely if
  and only if `s = 0`, `u = 0` or `s = u = 1`, so this process vanishes on the two sides
  `{s = 0}` and `{u = 0}` (and at the corner `(1, 1)`), and nowhere else;
  `IsBrownianSheet.ae_eq_zero_sheetPinned_iff`: `S(s, u) − u S(s, 1) − s S(1, u) + us S(1, 1) = 0`
  almost surely if and only if `(s, u)` is on one of the four sides of the unit square. Both
  through the variances `su(1 − su)` and `s(1 − s) u(1 − u)`, and
  `IsBrownianSheet.isCenteredGaussianProcess_sheetPinned` gives the covariance
  `(s ∧ t − st)(u ∧ v − uv)` of the second process.

## Non-vacuity

The existence of a standard Brownian sheet is not formalized in the library, so the
hypotheses of the Brownian-sheet results are not shown to be satisfiable here. The processes
they produce do exist: `exists_completelyTuckedBrownianSheet` (in
`EmpiricalProcess.Probability.BrownianBridgeExists`) constructs a centered Gaussian process with
the covariance `(s ∧ t − st)(u ∧ v − uv)` of the second process of Problem 2.12.8, vanishing on
the four sides (`exists_isCenteredGaussianProcess_sheetPinned_kernel` restates it in the form
used here), and `exists_standardTiedDownBrownianSheet` one with the covariance of the first.
The Kiefer–Müller covariance of the sequential empirical process is `kieferMullerCov`
(`EmpiricalProcess.Donsker.Sequential`), whose weak limits are tight Kiefer–Müller laws
(Theorem 2.12.1); Problem 2.12.4 is not instantiated.

## Book error

Problem 2.12.8 prints the second process as `S(s, u) − uS(s, 1) − vS(1, u) + usS(1, 1)`. The
letter `v` is not defined there; the intended coefficient is `s`. With `s` the process is the
"tied-down" sheet with covariance `(s ∧ t − st)(u ∧ v − uv)`, which is the one connected with
tests of independence (Chapter 3.9). It is formalized with `s` (`sheetPinned`).

## Deviations from the book

* The predicates only fix the finite-dimensional laws (Gaussian, mean zero, the covariance).
  The book's Brownian sheet also has continuous sample paths; path properties are not part of
  `IsBrownianSheet`, and the problems' claims concern the finite-dimensional laws. "Zero almost
  surely" is pointwise in `(s, u)`; with continuous paths it holds simultaneously along each
  side, by continuity at a countable dense set of points (not formalized).
* Problem 2.12.4 is stated for an abstract covariance kernel `K` on the index set of the
  functions; the book's `K(f, g) = Pfg − PfPg` is a special case.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Centred Gaussian processes with a given covariance -/

section Definitions

/-- A **Kiefer–Müller process** on `S × ι` (p. 317): a centered Gaussian process `Z(s, f)`,
`s ∈ S`, with covariance `(s ∧ t) K(f, g)`. For the book, `K(f, g) = Pfg − PfPg`. -/
def IsKieferMullerProcess {ι : Type*} (S : Set ℝ) (Z : ℝ → ι → Ω → ℝ) (μ : Measure Ω)
    (K : ι → ι → ℝ) : Prop :=
  IsCenteredGaussianProcess (fun p : S × ι => Z p.1 p.2)
    (fun p q => min (p.1 : ℝ) q.1 * K p.2 q.2) μ

/-- A **standard Brownian sheet** on `S × U` (Problem 2.12.7, p. 322): a centered Gaussian process
`W(s, u)` with covariance `(s ∧ t)(u ∧ v)`. Continuity of the paths is not part of the
predicate. -/
def IsBrownianSheet (S U : Set ℝ) (W : ℝ → ℝ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  IsCenteredGaussianProcess (fun p : S × U => W p.1 p.2)
    (fun p q => min (p.1 : ℝ) q.1 * min (p.2 : ℝ) q.2) μ

end Definitions

/-! ### Linear combinations -/

section LinComb

variable [IsProbabilityMeasure μ] {T : Type*} {X : T → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Finite linear combinations of a Gaussian process are a Gaussian process. -/
theorem isGaussianProcess_linComb (hX : IsGaussianProcess X μ) {S : Type*} {k : ℕ}
    (c : S → Fin k → ℝ) (τ : S → Fin k → T) :
    IsGaussianProcess (fun s ω => ∑ i, c s i * X (τ s i) ω) μ := by
  classical
  refine hX.of_isGaussianProcess fun s => ⟨Finset.univ.image (τ s),
    { toFun := fun x => ∑ i, c s i * x ⟨τ s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }, fun ω => ?_⟩
  simp [Finset.restrict]

/-- The covariance of two finite linear combinations of square-integrable variables. -/
theorem covariance_linComb (hX : ∀ t, MemLp (X t) 2 μ) {k l : ℕ} (a : Fin k → ℝ)
    (τ : Fin k → T) (b : Fin l → ℝ) (σ : Fin l → T) :
    cov[fun ω => ∑ i, a i * X (τ i) ω, fun ω => ∑ j, b j * X (σ j) ω; μ] =
      ∑ i, ∑ j, a i * b j * cov[X (τ i), X (σ j); μ] := by
  rw [covariance_fun_sum_fun_sum (X := fun i ω => a i * X (τ i) ω)
    (Y := fun j ω => b j * X (σ j) ω) (fun i => (hX _).const_mul _)
    (fun j => (hX _).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

omit [IsProbabilityMeasure μ] in
theorem IsCenteredGaussianProcess.memLp_two {C : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X C μ)
    (t : T) : MemLp (X t) 2 μ :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- **Linear combinations of a centered Gaussian process.** If `X` is centered Gaussian with
covariance `C`, then `Y(s) = ∑ᵢ cᵢ(s) X(τᵢ(s))` is centered Gaussian with covariance
`∑ᵢ ∑ⱼ cᵢ(s) cⱼ(t) C(τᵢ(s), τⱼ(t))`, here any `C'` equal to it. -/
theorem IsCenteredGaussianProcess.linComb {C : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X C μ)
    {S : Type*} {k : ℕ} (c : S → Fin k → ℝ) (τ : S → Fin k → T) {C' : S → S → ℝ}
    (hC' : ∀ s t, ∑ i, ∑ j, c s i * c t j * C (τ s i) (τ t j) = C' s t) :
    IsCenteredGaussianProcess (fun s ω => ∑ i, c s i * X (τ s i) ω) C' μ := by
  refine ⟨isGaussianProcess_linComb hX.isGaussianProcess c τ, fun s => ?_, fun s t => ?_⟩
  · rw [integral_finsetSum _ fun i _ => ((hX.memLp_two _).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hX.integral_eq_zero, mul_zero]
  · rw [covariance_linComb hX.memLp_two, ← hC' s t]
    simp only [hX.covariance_eq]

/-- For a centered variable in `L₂`, `X = 0` almost surely if and only if `Var X = 0`. -/
theorem ae_eq_zero_iff_variance_eq_zero {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (h0 : ∫ ω, Y ω ∂μ = 0) :
    Y =ᵐ[μ] 0 ↔ Var[Y; μ] = 0 := by
  rw [variance, ENNReal.toReal_eq_zero_iff, or_iff_left (evariance_lt_top hY).ne,
    evariance_eq_zero_iff hY.aemeasurable, h0]
  rfl

end LinComb

/-! ### Problem 2.12.4: time reversal -/

section TimeReversal

variable [IsProbabilityMeasure μ]

/-- `t s (t⁻¹ ∧ s⁻¹) = t ∧ s` for `t, s > 0`. -/
theorem mul_mul_min_inv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    t * s * min t⁻¹ s⁻¹ = min t s := by
  rcases le_total t s with hts | hst
  · rw [min_eq_right (inv_anti₀ ht hts), min_eq_left hts, mul_assoc,
      mul_inv_cancel₀ hs.ne', mul_one]
  · rw [min_eq_left (inv_anti₀ hs hst), min_eq_right hst, mul_comm t s, mul_assoc,
      mul_inv_cancel₀ ht.ne', mul_one]

omit [IsProbabilityMeasure μ] in
/-- **Problem 2.12.4** (time reversal, p. 322): if `Z` is a Kiefer–Müller process indexed by
`[1, ∞) × 𝓕` with covariance `(s ∧ t) K(f, g)`, then `(t, f) ↦ t Z(1/t, f)` is a Kiefer–Müller
process indexed by `(0, 1] × 𝓕` with the same `K`. -/
theorem IsKieferMullerProcess.timeReversal {ι : Type*} {Z : ℝ → ι → Ω → ℝ} {K : ι → ι → ℝ}
    (hZ : IsKieferMullerProcess (Ici 1) Z μ K) :
    IsKieferMullerProcess (Ioc 0 1) (fun t f ω => t * Z t⁻¹ f ω) μ K := by
  set φ : Ioc (0 : ℝ) 1 × ι → Ici (1 : ℝ) × ι :=
    fun p => (⟨(p.1 : ℝ)⁻¹, (one_le_inv₀ p.1.2.1).2 p.1.2.2⟩, p.2) with hφ
  have hG : IsGaussianProcess (fun p : Ioc (0 : ℝ) 1 × ι => Z (p.1 : ℝ)⁻¹ p.2) μ :=
    hZ.isGaussianProcess.comp_right φ
  refine ⟨?_, fun p => ?_, fun p q => ?_⟩
  · have := hG.smul (fun p => (p.1 : ℝ))
    simpa only [smul_eq_mul] using this
  · simp only
    rw [integral_const_mul]
    have := hZ.integral_eq_zero (φ p)
    simp only [hφ] at this
    rw [this, mul_zero]
  · simp only
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have := hZ.covariance_eq (φ p) (φ q)
    simp only [hφ] at this
    rw [this, ← mul_assoc, ← mul_assoc, mul_mul_min_inv p.1.2.1 q.1.2.1]

end TimeReversal

/-! ### Problem 2.12.7 -/

section Sheet

variable [IsProbabilityMeasure μ]

/-- **Problem 2.12.7** (p. 322): if `W` is a standard Brownian sheet on `[0, ∞) × [0, 1]`, then
`(s, u) ↦ W(s, u) − u W(s, 1)` is a Kiefer–Müller process on `[0, ∞) × [0, 1]` with
`K(u, v) = u ∧ v − uv`. This `K` is `Pfg − PfPg` for `P` uniform on `[0, 1]`, `f = 1_{[0, u]}`
and `g = 1_{[0, v]}` (`integral_indicator_Icc_mul_sub_uniform`), so the process is the
classical Kiefer–Müller process. -/
theorem IsBrownianSheet.isKieferMullerProcess_sub {W : ℝ → ℝ → Ω → ℝ}
    (hW : IsBrownianSheet (Ici 0) (Icc 0 1) W μ) :
    IsKieferMullerProcess (Ici 0) (fun s (u : Icc (0 : ℝ) 1) ω => W s u ω - u * W s 1 ω) μ
      fun u v => min (u : ℝ) v - u * v := by
  set one : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have h := hW.linComb (S := Ici (0 : ℝ) × Icc (0 : ℝ) 1) (k := 2)
    (fun p => ![1, -(p.2 : ℝ)]) (fun p => ![(p.1, p.2), (p.1, one)])
    (C' := fun p q => min (p.1 : ℝ) q.1 * (min (p.2 : ℝ) q.2 - p.2 * q.2)) (fun p q => by
      have hu1 : min (p.2 : ℝ) 1 = p.2 := min_eq_left p.2.2.2
      have hv1 : min 1 (q.2 : ℝ) = q.2 := min_eq_right q.2.2.2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one]
      rw [hu1, hv1, min_self]
      ring)
  have heq : (fun p : Ici (0 : ℝ) × Icc (0 : ℝ) 1 => fun ω =>
      ∑ i, ![1, -(p.2 : ℝ)] i * W ((![(p.1, p.2), (p.1, one)] i).1)
        ((![(p.1, p.2), (p.1, one)] i).2) ω) =
      fun p ω => W p.1 p.2 ω - p.2 * W p.1 1 ω := by
    funext p ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one]
    ring
  rw [heq] at h
  exact h

/-- `P 1_{[0, a]} = a` for `P` uniform on `[0, 1]` and `a ∈ [0, 1]`. -/
theorem integral_indicator_Icc_uniform {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ x, (Icc 0 a).indicator 1 x ∂(volume.restrict (Icc (0 : ℝ) 1)) = a := by
  rw [integral_indicator_one measurableSet_Icc, measureReal_def,
    Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_self, min_eq_left ha.2,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha.1]

/-- **The kernel of Problem 2.12.7 is the classical Kiefer–Müller kernel**: for `P` uniform on
`[0, 1]`, `f = 1_{[0, u]}` and `g = 1_{[0, v]}` with `u, v ∈ [0, 1]`,
`Pfg − PfPg = u ∧ v − uv` (p. 317). -/
theorem integral_indicator_Icc_mul_sub_uniform {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ x, (Icc 0 u).indicator 1 x * (Icc 0 v).indicator 1 x ∂(volume.restrict (Icc (0 : ℝ) 1)) -
      (∫ x, (Icc 0 u).indicator 1 x ∂(volume.restrict (Icc (0 : ℝ) 1))) *
        ∫ x, (Icc 0 v).indicator 1 x ∂(volume.restrict (Icc (0 : ℝ) 1)) = min u v - u * v := by
  have hmul : (fun x : ℝ => (Icc 0 u).indicator (1 : ℝ → ℝ) x * (Icc 0 v).indicator 1 x) =
      (Icc 0 (min u v)).indicator 1 := by
    funext x
    rw [← Pi.mul_apply, ← inter_indicator_one, Icc_inter_Icc, max_self]
  rw [hmul, integral_indicator_Icc_uniform ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩,
    integral_indicator_Icc_uniform hu, integral_indicator_Icc_uniform hv]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Continuity of the paths of `W` gives continuity of the paths of `W(s, u) − u W(s, 1)`. -/
theorem continuous_brownianSheet_sub {W : ℝ → ℝ → Ω → ℝ} {ω : Ω}
    (hW : Continuous fun p : ℝ × ℝ => W p.1 p.2 ω) :
    Continuous fun p : ℝ × ℝ => W p.1 p.2 ω - p.2 * W p.1 1 ω :=
  hW.sub (continuous_snd.mul (hW.comp (continuous_fst.prodMk continuous_const)))

end Sheet

/-! ### Problem 2.12.8 -/

section Pinned

variable [IsProbabilityMeasure μ]

/-- The process `S(s, u) − su S(1, 1)` of Problem 2.12.8. -/
def sheetPinnedCorner (W : ℝ → ℝ → Ω → ℝ) (s u : ℝ) (ω : Ω) : ℝ :=
  W s u ω - s * u * W 1 1 ω

/-- The process `S(s, u) − u S(s, 1) − s S(1, u) + us S(1, 1)` of Problem 2.12.8 (the book prints
`v S(1, u)` for the third term; see the module docstring). -/
def sheetPinned (W : ℝ → ℝ → Ω → ℝ) (s u : ℝ) (ω : Ω) : ℝ :=
  W s u ω - u * W s 1 ω - s * W 1 u ω + u * s * W 1 1 ω

/-- **Problem 2.12.8, first process**: `S(s, u) − su S(1, 1)` for a standard Brownian sheet on
`[0, 1]²` is centered Gaussian with variance `su(1 − su)` at `(s, u)`. -/
theorem IsBrownianSheet.isCenteredGaussianProcess_sheetPinnedCorner {W : ℝ → ℝ → Ω → ℝ}
    (hW : IsBrownianSheet (Icc 0 1) (Icc 0 1) W μ) :
    IsCenteredGaussianProcess
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => sheetPinnedCorner W p.1 p.2)
      (fun p q => min (p.1 : ℝ) q.1 * min (p.2 : ℝ) q.2 - p.1 * p.2 * (q.1 * q.2)) μ := by
  set one : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have h := hW.linComb (S := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (k := 2)
    (fun p => ![1, -((p.1 : ℝ) * p.2)]) (fun p => ![(p.1, p.2), (one, one)])
    (C' := fun p q => min (p.1 : ℝ) q.1 * min (p.2 : ℝ) q.2 - p.1 * p.2 * (q.1 * q.2))
    (fun p q => by
      have h1 : min (p.1 : ℝ) 1 = p.1 := min_eq_left p.1.2.2
      have h2 : min (p.2 : ℝ) 1 = p.2 := min_eq_left p.2.2.2
      have h3 : min 1 (q.1 : ℝ) = q.1 := min_eq_right q.1.2.2
      have h4 : min 1 (q.2 : ℝ) = q.2 := min_eq_right q.2.2.2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one]
      rw [h1, h2, h3, h4, min_self]
      ring)
  have heq : (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => fun ω =>
      ∑ i, ![1, -((p.1 : ℝ) * p.2)] i * W ((![(p.1, p.2), (one, one)] i).1)
        ((![(p.1, p.2), (one, one)] i).2) ω) =
      fun p => sheetPinnedCorner W p.1 p.2 := by
    funext p ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one,
      sheetPinnedCorner]
    ring
  rw [heq] at h
  exact h

/-- **Problem 2.12.8, second process**: `S(s, u) − u S(s, 1) − s S(1, u) + us S(1, 1)` for a
standard Brownian sheet on `[0, 1]²` is centered Gaussian with covariance
`(s ∧ t − st)(u ∧ v − uv)` (the tied-down Brownian sheet). -/
theorem IsBrownianSheet.isCenteredGaussianProcess_sheetPinned {W : ℝ → ℝ → Ω → ℝ}
    (hW : IsBrownianSheet (Icc 0 1) (Icc 0 1) W μ) :
    IsCenteredGaussianProcess (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => sheetPinned W p.1 p.2)
      (fun p q => (min (p.1 : ℝ) q.1 - p.1 * q.1) * (min (p.2 : ℝ) q.2 - p.2 * q.2)) μ := by
  set one : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have h := hW.linComb (S := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (k := 4)
    (fun p => ![1, -(p.2 : ℝ), -(p.1 : ℝ), (p.2 : ℝ) * p.1])
    (fun p => ![(p.1, p.2), (p.1, one), (one, p.2), (one, one)])
    (C' := fun p q => (min (p.1 : ℝ) q.1 - p.1 * q.1) * (min (p.2 : ℝ) q.2 - p.2 * q.2))
    (fun p q => by
      have h1 : min (p.1 : ℝ) 1 = p.1 := min_eq_left p.1.2.2
      have h2 : min (p.2 : ℝ) 1 = p.2 := min_eq_left p.2.2.2
      have h3 : min 1 (q.1 : ℝ) = q.1 := min_eq_right q.1.2.2
      have h4 : min 1 (q.2 : ℝ) = q.2 := min_eq_right q.2.2.2
      simp [Fin.sum_univ_four, one, h1, h2, h3, h4]
      ring)
  have heq : (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => fun ω =>
      ∑ i, ![1, -(p.2 : ℝ), -(p.1 : ℝ), (p.2 : ℝ) * p.1] i *
        W ((![(p.1, p.2), (p.1, one), (one, p.2), (one, one)] i).1)
          ((![(p.1, p.2), (p.1, one), (one, p.2), (one, one)] i).2) ω) =
      fun p => sheetPinned W p.1 p.2 := by
    funext p ω
    simp [Fin.sum_univ_four, one, sheetPinned]
    ring
  rw [heq] at h
  exact h

/-- **Problem 2.12.8, first process** (p. 322): for a standard Brownian sheet on `[0, 1]²`,
`S(s, u) − su S(1, 1) = 0` almost surely if and only if `s = 0`, `u = 0`, or `s = u = 1`. So the
process vanishes almost surely on the sides `{s = 0}` and `{u = 0}` of the unit square (and at
the corner `(1, 1)`), and at no other point. -/
theorem IsBrownianSheet.ae_eq_zero_sheetPinnedCorner_iff {W : ℝ → ℝ → Ω → ℝ}
    (hW : IsBrownianSheet (Icc 0 1) (Icc 0 1) W μ) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    sheetPinnedCorner W s u =ᵐ[μ] 0 ↔ s = 0 ∨ u = 0 ∨ (s = 1 ∧ u = 1) := by
  have h := hW.isCenteredGaussianProcess_sheetPinnedCorner
  set p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨s, hs⟩, ⟨u, hu⟩)
  rw [ae_eq_zero_iff_variance_eq_zero (h.memLp_two p) (h.integral_eq_zero p),
    ← covariance_self (h.memLp_two p).aemeasurable, h.covariance_eq p p]
  simp only [p, min_self]
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hu0, hu1⟩ := hu
  constructor
  · intro h0
    have h' : s * u * (1 - s * u) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · right; right
      have hsu : s * u = 1 := by linarith
      constructor
      · nlinarith
      · nlinarith
  · rintro (h0 | h0 | ⟨h0, h1⟩)
    · rw [h0]; ring
    · rw [h0]; ring
    · rw [h0, h1]; ring

/-- **Problem 2.12.8, second process** (p. 322): for a standard Brownian sheet on `[0, 1]²`,
`S(s, u) − u S(s, 1) − s S(1, u) + us S(1, 1) = 0` almost surely if and only if `(s, u)` lies on
one of the four sides of the unit square (`s ∈ {0, 1}` or `u ∈ {0, 1}`). -/
theorem IsBrownianSheet.ae_eq_zero_sheetPinned_iff {W : ℝ → ℝ → Ω → ℝ}
    (hW : IsBrownianSheet (Icc 0 1) (Icc 0 1) W μ) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    sheetPinned W s u =ᵐ[μ] 0 ↔ s = 0 ∨ s = 1 ∨ u = 0 ∨ u = 1 := by
  have h := hW.isCenteredGaussianProcess_sheetPinned
  set p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨s, hs⟩, ⟨u, hu⟩)
  rw [ae_eq_zero_iff_variance_eq_zero (h.memLp_two p) (h.integral_eq_zero p),
    ← covariance_self (h.memLp_two p).aemeasurable, h.covariance_eq p p]
  simp only [p, min_self]
  have e1 : s - s * s = s * (1 - s) := by ring
  have e2 : u - u * u = u * (1 - u) := by ring
  rw [e1, e2]
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by linarith))
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (h0 | h0 | h0 | h0) <;> rw [h0] <;> ring

/-- **Non-vacuity for Problem 2.12.8**: the covariance of
`IsBrownianSheet.isCenteredGaussianProcess_sheetPinned` is realized by a centered Gaussian process
on `[0, 1]²` with continuous paths vanishing on the four sides of the square, the completely
tucked Brownian sheet `exists_completelyTuckedBrownianSheet`. -/
theorem exists_isCenteredGaussianProcess_sheetPinned_kernel :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ ω, Continuous fun p => X p ω) ∧
      IsCenteredGaussianProcess X
        (fun p q => (min (p.1 : ℝ) q.1 - p.1 * q.1) * (min (p.2 : ℝ) q.2 - p.2 * q.2)) P ∧
      ∀ ω t, X (0, t) ω = 0 ∧ X (t, 0) ω = 0 ∧ X (1, t) ω = 0 ∧ X (t, 1) ω = 0 := by
  obtain ⟨Ω, m, P, X, hP, -, hc, h0, hg, hi, hcov⟩ := exists_completelyTuckedBrownianSheet
  exact ⟨Ω, m, P, X, hP, hc, ⟨hg, hi, hcov⟩, h0⟩

end Pinned

end EmpiricalProcess
