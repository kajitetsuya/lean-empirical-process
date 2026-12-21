/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionDependentCLT
import EmpiricalProcess.Weak.ProhorovConversePolish

/-!
# The weighted functional central limit theorem for stationary `m`-dependent sequences

The data are the coordinates `X₀, X₁, …` of `ℝ^ℕ` under the law `μ` of a strictly stationary
`m`-dependent sequence (`IsStationarySeq`, `IsMDependentSeq`) with marginal `P` and distribution
function `F`. Notation as in `Literature/WeightedEmpiricalDF.lean` (`weightedIndicator`,
`weightedIndicatorClass`, `weightedEmpProc`, `BoundedMeasurable`) and
`Literature/DistortionDependentCLT.lean` (`mDepSumVec`, `mDepLongRunCov`,
`mDepLongRunCovMatrix`). BZ16 = E. Beutner and H. Zähle, *Functional delta-method for the
bootstrap of quasi-Hadamard differentiable functionals*, Electron. J. Stat. 10 (2016),
1181–1222.

## Main results

* `eventually_measure_empProc_le_of_mDep`: **asymptotic equicontinuity transfers from i.i.d. to
  stationary `m`-dependent data**: if the i.i.d. `P` empirical process over a class `𝓕` is
  asymptotically `L₂(P)`-equicontinuous in outer probability, so is the empirical process of the
  first `n` coordinates under `μ`.
* `exists_weakConv_empProcLInfOf_of_mDep`: **Donsker classes of bounded functions are Donsker for
  stationary `m`-dependent data**: for a nonempty class of bounded measurable functions with the
  `L₂(P)` Donsker property (`IsDonskerL2`), the empirical process
  `f ↦ n^{-1/2} Σ_{i<n} (f(Xᵢ) − Pf)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law with
  `N(0, Σ)` marginals, `Σ` the long-run covariance matrix.
* `exists_weakConv_weightedEmpProc_of_mDep`: **the weighted FCLT**: for a measurable,
  right-continuous weight `φ ≥ 0` and a measurable envelope `G ∈ L₂(P)` of the weighted class,
  `φ √n (𝔽ₙ − F) ⇝ L` in `B_m(ℝ)`, `L` tight, with centred Gaussian coordinate process of
  covariance kernel the long-run covariance `σ(f_s, f_t)`.
* `mDependentWeightedFCLT`: the statement `MDependentWeightedFCLT` of
  `Literature/DistortionDependent.lean` holds. Consequently
  `avar_empiricalCDF_deltaMethod_maxPair'`, `mDependentCircBlockBootstrap_of_osc` and
  `exists_gaussian_weakConv_and_blockBootstrap_of_mDependent'` state the results that used it,
  without it (the last two take `MDependentCircBlockBootOsc`, which is proved as
  `mDependentCircBlockBootOsc` in `Literature/DistortionDependentBlockOsc.lean`; the hypothesis-free
  versions are
  `mDependentCircBlockBootstrap` and `exists_gaussian_weakConv_and_blockBootstrap_of_mDep`).
* Non-vacuity: `exists_weakConv_weightedEmpProc_maxPair` (the `1`-dependent moving maxima
  `max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ`, not independent by
  `not_indepFun_maxPairLaw_unitUniform`, with the unbounded weight `φ(t) = (1 + |t|)²`, every
  hypothesis verified), and an example of the block-bootstrap reduction for the same sequence
  given `MDependentCircBlockBootOsc` (hypothesis-free examples are in
  `Literature/DistortionDependentBlockOsc.lean`).
* Beyond the moment condition `E φ(X)^p < ∞`, `p > 2`:
  `exists_weakConv_weightedEmpProc_negExpLaw`, for the i.i.d. (`0`-dependent:
  `isStationarySeq_canonLaw`, `isMDependentSeq_canonLaw_zero`) sequence with the law of `−E`,
  `E` standard exponential (unbounded support), and `φ(t) = 2 e^{|t|/2} / (2 + |t|) ≥ 1`
  (`expHalfWeight`): `∫ φ² dP < ∞` but `∫ φ^p dP = ∞` for every `p > 2`, and the weighted FCLT
  holds. The example is i.i.d., not genuinely dependent.

## Method

Thinning. For `r ≤ m` the residue-class subsequence `k ↦ X_{(m+1)k + r}` is i.i.d. with law `P`:
its coordinates are spaced `m + 1` apart, so the product formula for cylinder sets follows by
induction from `m`-dependence (past and future at distance `> m` are independent) and
stationarity, and the law is the infinite product `P^ℕ` (`Measure.eq_infinitePi`). The indices
`i < n` split into the `m + 1` residue classes, so
`|𝔾ₙ h| ≤ Σ_{r ≤ m} |𝔾^{(r)}_{N_r} h|` with `𝔾^{(r)}_{N}` the empirical process of the first
`N_r ≤ n` members of class `r` (normalized by `√N_r`), and `N_r ≥ ⌊n/(m+1)⌋ → ∞`. A union bound
and the i.i.d. equicontinuity at level `x/(m+1)`, `η/(m+1)` give equicontinuity under `μ` (outer
measures transfer along the measurable thinning map since `μ(T⁻¹A) ≤ (μ ∘ T⁻¹)(A)` for every
set `A`). Weak convergence then follows from van der Vaart and Wellner (2023), Theorems 1.5.4 and
1.5.6 (`exists_weakConv_of_asymptoticallyTight`, `asymptoticallyTight_of_partition`), with the
marginals given by the `m`-dependent finite-dimensional central limit theorem
(`tendstoInDistribution_mDepSumVec`). The weighted class is `P`-Donsker
(`isDonsker_weightedIndicatorClass`); the passage from `ℓ^∞` of the class to `B_m(ℝ)` is that of
`exists_weakConv_weightedEmpProc`.

## Conventions and deviations

* The weighted FCLT needs only an `L₂(P)` envelope; BZ16, Example 4.4 (p. 1192), state it for
  β-mixing data under `E φ(X₁)^p < ∞` with `p > 2` and a mixing rate, which `m`-dependent data
  satisfy. For `m`-dependent data the stronger moment condition is not needed.
* The limit is identified through the long-run covariance kernel
  `Cov(f_s(X₀), f_t(X₀)) + Σ_{j=1}^{m} (Cov(f_s(X₀), f_t(X_j)) + Cov(f_t(X₀), f_s(X_j)))`,
  which is BZ16's covariance `Γ(s, t)` for `m`-dependent data weighted by `φ(s) φ(t)` (BZ16's
  `Γ` is the unweighted kernel of the indicators; `f_t` differs from BZ16's `f_x` by a constant
  for `t ≥ 0`, which does not change covariances). Convergence is Hoffmann-Jørgensen
  convergence in `B_m(ℝ)` with the Borel σ-field, not BZ16's convergence for the open-ball
  σ-field.
* Members of the class must be bounded for the finite-dimensional central limit theorem
  (`exists_weakConv_empProcLInfOf_of_mDep`); every weighted indicator is bounded by `|φ(t)|`.

## Not formalized

β-mixing sequences beyond `m`-dependence (Arcones and Yu (1994)); the finite-dimensional central
limit theorem for unbounded members; BZ16's almost sure condition (f) and the moving-block
scheme of Beutner and Zähle (2018). The conditional equicontinuity `MDependentCircBlockBootOsc`
of the block bootstrap is proved in `Literature/DistortionDependentBlockOsc.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section Residue

variable {μ : Measure (ℕ → ℝ)} {m : ℕ}

/-- The residue-class subsequence `k ↦ ω_{(m+1)k + r}`. -/
private def resSub (m r : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun k => ω ((m + 1) * k + r)

private theorem measurable_resSub (m r : ℕ) : Measurable (resSub m r) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply ((m + 1) * k + r)

private theorem measurable_comap_coord_of_mem {S : Set ℕ} {i : ℕ} (hi : i ∈ S) :
    Measurable[⨆ j ∈ S, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j) inferInstance]
      fun ω : ℕ → ℝ => ω i :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ S) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j) inferInstance) i hi)

/-- Along a residue class the coordinates of a stationary `m`-dependent sequence are
independent with the common marginal: the product formula for cylinder sets. -/
private theorem measure_biInter_resSub [IsProbabilityMeasure μ] (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (r : ℕ) (t : ℕ → Set ℝ) (s : Finset ℕ)
    (ht : ∀ k ∈ s, MeasurableSet (t k)) :
    μ (⋂ k ∈ s, {ω : ℕ → ℝ | ω ((m + 1) * k + r) ∈ t k}) =
      ∏ k ∈ s, (μ.map fun ω : ℕ → ℝ => ω 0) (t k) := by
  have hcoord : ∀ j (T : Set ℝ), MeasurableSet T →
      μ {ω : ℕ → ℝ | ω j ∈ T} = (μ.map fun ω : ℕ → ℝ => ω 0) T := fun j T hT => by
    rw [← hs.map_eval j, Measure.map_apply (measurable_pi_apply j) hT]
    rfl
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hta := ht a (Finset.mem_insert_self _ _)
    have hts : ∀ k ∈ s, MeasurableSet (t k) := fun k hk => ht k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert fun ha => lt_irrefl a (hlt a ha), Finset.set_biInter_insert]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, inter_univ,
        Finset.prod_empty, mul_one]
      exact hcoord _ _ hta
    obtain ⟨b, hb⟩ := hne
    have ha1 : 1 ≤ a := lt_of_le_of_lt (Nat.zero_le b) (hlt b hb)
    set N := (m + 1) * a + r - (m + 1) with hN
    have hNa : N + m + 1 = (m + 1) * a + r := by
      have : m + 1 ≤ (m + 1) * a := Nat.le_mul_of_pos_right _ ha1
      omega
    have hA : MeasurableSet[⨆ j ∈ Iic N, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j)
        inferInstance] (⋂ k ∈ s, {ω : ℕ → ℝ | ω ((m + 1) * k + r) ∈ t k}) := by
      refine Finset.measurableSet_biInter s fun k hk => ?_
      have hk' : (m + 1) * k + r ∈ Iic N := by
        have hka : k + 1 ≤ a := hlt k hk
        have : (m + 1) * (k + 1) ≤ (m + 1) * a := Nat.mul_le_mul_left _ hka
        simp only [mem_Iic]
        rw [mul_add, mul_one] at this
        omega
      exact measurable_comap_coord_of_mem hk' (hts k hk)
    have hB : MeasurableSet[⨆ j ∈ Ici (N + m + 1), MeasurableSpace.comap
        (fun ω : ℕ → ℝ => ω j) inferInstance] {ω : ℕ → ℝ | ω ((m + 1) * a + r) ∈ t a} :=
      measurable_comap_coord_of_mem (show (m + 1) * a + r ∈ Ici (N + m + 1) by
        rw [hNa]; exact mem_Ici.2 le_rfl) hta
    have hind := (Indep_iff _ _ μ).1 (hm N) _ _ hA hB
    rw [inter_comm, hind, ih hts, hcoord _ _ hta, mul_comm]

/-- **The residue-class subsequences of a stationary `m`-dependent sequence are i.i.d.**: the law
of `k ↦ ω_{(m+1)k + r}` is the infinite product of the marginal. -/
private theorem map_resSub [IsProbabilityMeasure μ] (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (r : ℕ) :
    μ.map (resSub m r) = Measure.infinitePi fun _ : ℕ => μ.map fun ω : ℕ → ℝ => ω 0 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_resSub m r) (MeasurableSet.pi s.countable_toSet
    fun k hk => ht k hk), ← measure_biInter_resSub hs hm r t s ht]
  congr 1
  ext ω
  simp [resSub]

end Residue

section Counting

/-- The number of `k` with `(m+1)k + r < n`. -/
private def resCount (m r n : ℕ) : ℕ := (n + m - r) / (m + 1)

private theorem lt_resCount_iff {m r n k : ℕ} (hr : r ≤ m) :
    k < resCount m r n ↔ (m + 1) * k + r < n := by
  unfold resCount
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (Nat.succ_pos m)]
  have e : (k + 1) * (m + 1) = (m + 1) * k + (m + 1) := by ring
  rw [e]
  generalize (m + 1) * k = X
  omega

private theorem resCount_le (m r n : ℕ) : resCount m r n ≤ n := by
  unfold resCount
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_add]
    exact (Nat.div_eq_of_lt (by omega)).le
  · refine Nat.div_le_of_le_mul ?_
    have h1 := Nat.le_mul_of_pos_right m hn
    have e : (m + 1) * n = m * n + n := by ring
    rw [e]
    omega

private theorem div_le_resCount {m r n : ℕ} (hr : r ≤ m) : n / (m + 1) ≤ resCount m r n :=
  Nat.div_le_div_right (by omega)

/-- Splitting `Σ_{i<n}` into the `m + 1` residue classes mod `m + 1`. -/
private theorem sum_range_eq_sum_resCount {M : Type*} [AddCommMonoid M] (m n : ℕ)
    (c : ℕ → M) :
    ∑ i ∈ Finset.range n, c i =
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (resCount m r n), c ((m + 1) * k + r) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_nbij' (M := M) (fun i : ℕ => (⟨i % (m + 1), i / (m + 1)⟩ : (_ : ℕ) × ℕ))
    (fun x : (_ : ℕ) × ℕ => (m + 1) * x.2 + x.1) ?_ ?_ ?_ ?_ ?_)
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_sigma, Finset.mem_range]
    have hr := Nat.mod_lt i (Nat.succ_pos m)
    refine ⟨hr, (lt_resCount_iff (Nat.lt_succ_iff.1 hr)).2 ?_⟩
    rw [Nat.div_add_mod]
    exact hi
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_range]
    exact (lt_resCount_iff (Nat.lt_succ_iff.1 hx.1)).1 hx.2
  · intro i _
    simp only
    exact Nat.div_add_mod i (m + 1)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have h1 : ((m + 1) * x.2 + x.1) % (m + 1) = x.1 := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx.1
    have h2 : ((m + 1) * x.2 + x.1) / (m + 1) = x.2 := by
      rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hx.1, add_zero]
    ext <;> simp [h1, h2]
  · intro i _
    simp only
    rw [Nat.div_add_mod]

/-- The empirical process of the first `n` coordinates is bounded by the sum over residue
classes of the empirical processes of the residue-class subsamples. -/
private theorem abs_empProc_le_sum_resSub (P : Measure ℝ) (h : ℝ → ℝ) (m n : ℕ)
    (ω : ℕ → ℝ) :
    |empProc P h (fun i : Fin n => ω i)| ≤
      ∑ r ∈ Finset.range (m + 1),
        |empProc P h (fun k : Fin (resCount m r n) => resSub m r ω k)| := by
  set d : ℕ → ℝ := fun i => h (ω i) - ∫ z, h z ∂P
  have hsplit : empProc P h (fun i : Fin n => ω i) = (Real.sqrt n)⁻¹ *
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (resCount m r n), d ((m + 1) * k + r) := by
    rw [empProc, ← sum_range_eq_sum_resCount, Fin.sum_univ_eq_sum_range (fun i => d i)]
  have hr : ∀ r, empProc P h (fun k : Fin (resCount m r n) => resSub m r ω k) =
      (Real.sqrt (resCount m r n))⁻¹ *
        ∑ k ∈ Finset.range (resCount m r n), d ((m + 1) * k + r) := fun r => by
    show _ * ∑ i : Fin _, d ((m + 1) * (i : ℕ) + r) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => d ((m + 1) * k + r))]
  rw [hsplit, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.2 (Real.sqrt_nonneg _))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [hr, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  rcases Nat.eq_zero_or_pos (resCount m r n) with h0 | hpos
  · rw [h0]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast hpos)) ?_
    exact Real.sqrt_le_sqrt (by exact_mod_cast resCount_le m r n)

end Counting

section Equicontinuity

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

/-- **Asymptotic equicontinuity passes from i.i.d. to stationary `m`-dependent data.** Let `μ` be
the law of a strictly stationary `m`-dependent sequence with marginal `P` and `𝓕` a class of
functions on `ℝ`. If the empirical process of an i.i.d. `P` sample is asymptotically
`L₂(P)`-equicontinuous over `𝓕` in outer probability (the third clause of `IsDonskerL2`), then so
is the empirical process `n^{-1/2} Σ_{i<n} (f(ωᵢ) − Pf)` of the first `n` coordinates under `μ`.
Proof: the indices `i < n` split into the `m + 1` residue classes mod `m + 1`; along each class
the coordinates are i.i.d. with law `P` (`m`-dependence and stationarity), the empirical process
of the first `n` coordinates is at most the sum of the `m + 1` residue-class empirical processes
(each normalized by its own sample size `≤ n`), and a union bound with the i.i.d. hypothesis at
level `x / (m + 1)`, `η / (m + 1)` concludes. -/
theorem eventually_measure_empProc_le_of_mDep (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    {𝓕 : Set (ℝ → ℝ)}
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw (μ.map fun ω : ℕ → ℝ => ω 0) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 (μ.map fun ω : ℕ → ℝ => ω 0) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map fun ω : ℕ → ℝ => ω 0) (f - g)
          (fun i : Fin n => canonSample i ω)|} ≤ η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 (μ.map fun ω : ℕ → ℝ => ω 0) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map fun ω : ℕ → ℝ => ω 0) (f - g) (fun i : Fin n => ω i)|} ≤ η := by
  intro x hx η hη
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have hM : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨δ, hδ, hev⟩ := haec (x / (m + 1)) (div_pos hx hM) (η / ((m + 1 : ℕ) : ℝ≥0∞))
    (ENNReal.div_pos hη.ne' (ENNReal.natCast_ne_top _))
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨(m + 1) * N₀, fun n hn => ?_⟩
  set A : ℕ → Set (ℕ → ℝ) := fun N => {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
    eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
    x / (m + 1) < |empProc P (f - g) (fun i : Fin N => canonSample i ω)|} with hA
  have hsub : {ω : ℕ → ℝ | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => ω i)|} ⊆
      ⋃ r ∈ Finset.range (m + 1), resSub m r ⁻¹' A (resCount m r n) := by
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    have hsum := hlt.trans_le (abs_empProc_le_sum_resSub P (f - g) m n ω)
    have hconst : ∑ _r ∈ Finset.range (m + 1), x / (m + 1) = x := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    rw [← hconst] at hsum
    obtain ⟨r, hr, hr'⟩ := Finset.exists_lt_of_sum_lt hsum
    exact mem_iUnion₂.2 ⟨r, hr, f, hf, g, hg, hfg, hr'⟩
  have hNr : ∀ r ∈ Finset.range (m + 1), N₀ ≤ resCount m r n := fun r hr => by
    refine le_trans ?_ (div_le_resCount (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)))
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos m), mul_comm]
    exact hn
  calc μ {ω : ℕ → ℝ | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => ω i)|}
      ≤ μ (⋃ r ∈ Finset.range (m + 1), resSub m r ⁻¹' A (resCount m r n)) := measure_mono hsub
    _ ≤ ∑ r ∈ Finset.range (m + 1), μ (resSub m r ⁻¹' A (resCount m r n)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.range (m + 1), canonLaw P (A (resCount m r n)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [canonLaw, hP, ← map_resSub hs hm r]
        exact Measure.le_map_apply (measurable_resSub m r).aemeasurable _
    _ ≤ ∑ _r ∈ Finset.range (m + 1), η / ((m + 1 : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun r hr => hN₀ _ (hNr r hr)
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _)

end Equicontinuity


section ClassFCLT

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

omit [IsProbabilityMeasure μ] in
/-- The coordinates of the empirical process of the first `n` coordinates, at finitely many
members of the class, form the normalized centred sum vector `mDepSumVec`. -/
private theorem coordVec_empProcLInfOf_eq {𝓕 : Set (ℝ → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hB : IsPointwiseCentredBounded (μ.map fun ω : ℕ → ℝ => ω 0) 𝓕) {k : ℕ} (c : Fin k → 𝓕)
    (n : ℕ) (ω : ℕ → ℝ) :
    coordVec c (empProcLInfOf (μ.map fun ω : ℕ → ℝ => ω 0) hB (fun i : Fin n => ω i)) =
      mDepSumVec μ (fun j => (c j : ℝ → ℝ)) n ω := by
  simp only [coordVec, mDepSumVec, empProcLInfOf_apply, empProc]
  congr 1
  funext j
  rw [integral_map (measurable_pi_apply 0).aemeasurable
    (hFm _ (c j).2).aestronglyMeasurable]
  rw [Fin.sum_univ_eq_sum_range (fun i => (c j : ℝ → ℝ) (ω i) -
    ∫ ω' : ℕ → ℝ, (c j : ℝ → ℝ) (ω' 0) ∂μ)]
  rfl

/-- **Weak convergence of the empirical process of a stationary `m`-dependent sequence in
`ℓ^∞(𝓕)`.** Let `μ` be the law of a strictly stationary `m`-dependent sequence with marginal `P`,
and `𝓕` a nonempty class of bounded measurable functions that satisfies the `L₂(P)` form of the
Donsker property (`IsDonskerL2`: members in `L₂(P)`, total boundedness in `L₂(P)` and asymptotic
`L₂(P)`-equicontinuity of the i.i.d. empirical process). Then the empirical process
`f ↦ n^{-1/2} Σ_{i<n} (f(ωᵢ) − Pf)` of the first `n` coordinates converges weakly
(Hoffmann-Jørgensen) in `ℓ^∞(𝓕)` to a tight Borel probability measure `ν` whose
finite-dimensional laws are `N(0, Σ)`, `Σ` the long-run covariance matrix
(`mDepLongRunCovMatrix`). Proof: van der Vaart and Wellner (2023), Theorem 1.5.4 with
Theorem 1.5.6 (`exists_weakConv_of_asymptoticallyTight`, `asymptoticallyTight_of_partition`):
the marginals converge by the `m`-dependent finite-dimensional central limit theorem
(`tendstoInDistribution_mDepSumVec`), the coordinates are therefore asymptotically tight, and
the finite-cover condition (1.5.5) follows from the `L₂(P)`-nets and from
`eventually_measure_empProc_le_of_mDep`. Boundedness of the members is used only by the
finite-dimensional central limit theorem. -/
theorem exists_weakConv_empProcLInfOf_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {𝓕 : Set (ℝ → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 (μ.map fun ω : ℕ → ℝ => ω 0) 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hbdd : ∀ f ∈ 𝓕, ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hB : IsPointwiseCentredBounded (μ.map fun ω : ℕ → ℝ => ω 0) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInfOf (μ.map fun ω : ℕ → ℝ => ω 0) hB (fun i : Fin n => ω i))
        atTop ν ∧
      ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) =
        multivariateGaussian 0 (mDepLongRunCovMatrix μ m fun j => (c j : ℝ → ℝ)) := by
  classical
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨h2, hnet, haec⟩ := hD
  set Y : ℕ → (ℕ → ℝ) → LInf 𝓕 := fun n ω => empProcLInfOf P hB (fun i : Fin n => ω i)
    with hY
  set Lm : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) := fun k c =>
    multivariateGaussian 0 (mDepLongRunCovMatrix μ m fun j => (c j : ℝ → ℝ)) with hLm
  -- marginals
  have hfidi : ∀ k (c : Fin k → 𝓕),
      WeakConv (fun _ : ℕ => μ) (fun n ω => coordVec c (Y n ω)) atTop (Lm k c) := by
    intro k c
    choose B hB' using fun j => hbdd _ (c j).2
    have hf : ∀ a, Measurable (c a : ℝ → ℝ) := fun a => hFm _ (c a).2
    have hbound : ∀ a x, |(c a : ℝ → ℝ) x| ≤ ∑ j, |B j| := fun a x =>
      ((hB' a x).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ a))
    have h2 := tendstoInDistribution_mDepSumVec hs hm hf hbound
    have h2' := (weakConv_iff_tendstoInDistribution (measurable_mDepSumVec (μ := μ) hf)
      measurable_id).2 h2
    rw [Measure.map_id] at h2'
    refine h2'.congr_of_eventually_eq (Eventually.of_forall fun n ω => ?_)
    exact (coordVec_empProcLInfOf_eq hFm hB c n ω).symm
  -- coordinates
  have hcoord : ∀ f : 𝓕, AsymptoticallyTight (fun _ : ℕ => μ) (fun n ω => Y n ω f) atTop := by
    intro f
    have h1 : WeakConv (D := ℝ) (fun _ : ℕ => μ) (fun n ω => Y n ω f) atTop
        ((Lm 1 ![f]).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (hfidi 1 ![f]).map (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) (by fun_prop)
    have : IsProbabilityMeasure ((Lm 1 ![f]).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    exact WeakConv.asymptoticallyTight_of_polishSpace (D := ℝ) h1
  -- finite covers
  have hmem : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (h2 f hf).integrable one_le_two
  have haec' := eventually_measure_empProc_le_of_mDep hs hm haec
  have htight : AsymptoticallyTight (fun _ : ℕ => μ) Y atTop := by
    refine asymptoticallyTight_of_partition hcoord fun ε η hε hη => ?_
    obtain ⟨δ, hδ, hev⟩ := haec' ε hε (ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.2 (half_pos hη))
    obtain ⟨S, hS𝓕, hSnet⟩ := hnet (δ / 2) (half_pos hδ)
    let e := S.equivFin
    let Pc : Fin S.card → Set 𝓕 := fun j =>
      {f | eLpNorm ((f : ℝ → ℝ) - (e.symm j : ℝ → ℝ)) 2 P < ENNReal.ofReal (δ / 2)}
    refine ⟨S.card, Pc, fun t => ?_, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff hη |>.2
      (half_lt_self hη))⟩
    · obtain ⟨g, hgS, hg⟩ := hSnet t t.2
      exact ⟨e ⟨g, hgS⟩, by simpa [Pc] using hg⟩
    · refine limsup_le_of_le (h := hev.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn)
      obtain ⟨j, s, hs', t, ht, hst⟩ := hω
      refine ⟨s, s.2, t, t.2, ?_, ?_⟩
      · set g : ℝ → ℝ := ((e.symm j : S) : ℝ → ℝ) with hgdef
        have hs'' : eLpNorm ((s : ℝ → ℝ) - g) 2 P < ENNReal.ofReal (δ / 2) := hs'
        have ht' : eLpNorm ((t : ℝ → ℝ) - g) 2 P < ENNReal.ofReal (δ / 2) := ht
        have hsub : (s : ℝ → ℝ) - t = ((s : ℝ → ℝ) - g) - ((t : ℝ → ℝ) - g) := by abel
        rw [hsub]
        calc eLpNorm (((s : ℝ → ℝ) - g) - ((t : ℝ → ℝ) - g)) 2 P
            ≤ eLpNorm ((s : ℝ → ℝ) - g) 2 P + eLpNorm ((t : ℝ → ℝ) - g) 2 P :=
              eLpNorm_sub_le one_le_two
          _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hs'' ht'
          _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
      · rw [empProc_sub (hmem s s.2) (hmem t t.2)]
        simpa [Y] using hst
  obtain ⟨ν, hν, htν, hconv, hint⟩ := exists_weakConv_of_asymptoticallyTight Lm htight hfidi
  refine ⟨ν, hν, htν, hconv, fun k c => ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_coordVec c).aemeasurable g.continuous.aestronglyMeasurable]
  exact hint k c g

end ClassFCLT

section WeightedFCLT

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

/-- Passage from `ℓ^∞(weightedIndicatorClass φ)` to `B_m(ℝ)` (the argument of
`exists_weakConv_weightedEmpProc`, for an arbitrary law of the data). -/
private theorem exists_weakConv_weightedEmpProc_of_weakConv_lInf (P : Measure ℝ)
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    {ν : Measure (LInf (weightedIndicatorClass φ))} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (weightedIndicatorClass φ)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hconv : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L := by
  set S : Set (LInf ℝ) := (boundedMeasurableSubmodule ℝ : Set (LInf ℝ)) with hS
  have hSc : IsClosed S := isClosed_boundedMeasurableSubmodule
  set Ψ : LInf (weightedIndicatorClass φ) → LInf ℝ := lInfPrecomp (weightedIndicatorFn φ)
  have hΨ : Continuous Ψ := continuous_lInfPrecomp _
  have h1 : WeakConv (fun _ : ℕ => μ)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (ν.map Ψ) := by
    have := hconv.map hΨ
    refine this.congr_of_eventually_eq (Eventually.of_forall fun n ω => ?_)
    exact (coe_weightedEmpProc P hφ hB n ω).symm
  have : IsProbabilityMeasure (ν.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  have hSmeas : MeasurableSet S := hSc.measurableSet
  have hS1 : ν.map Ψ S = 1 := by
    refine le_antisymm prob_le_one ?_
    have := h1.limsup_measure_le_of_isClosed hSc
    have e : ∀ n : ℕ, μ {ω | (weightedEmpProc P φ n ω : LInf ℝ) ∈ S} = 1 :=
      fun n => by
        have : {ω | (weightedEmpProc P φ n ω : LInf ℝ) ∈ S} = univ :=
          eq_univ_of_forall fun ω => (weightedEmpProc P φ n ω).2
        rw [this, measure_univ]
    simp only [e, limsup_const] at this
    exact this
  have hpath : ∀ᵐ z ∂(ν.map Ψ), z ∈ S := by
    rw [ae_iff, ← compl_def, prob_compl_eq_one_sub hSmeas, hS1, tsub_self]
  set L : Measure (BoundedMeasurable ℝ) := (ν.map Ψ).comap Subtype.val with hL
  have hmapL : L.map Subtype.val = ν.map Ψ :=
    (map_comap_subtypeVal hSmeas (ν.map Ψ)).trans (Measure.restrict_eq_self_of_ae_mem hpath)
  have hLp : IsProbabilityMeasure L := by
    constructor
    have := congrArg (fun m : Measure (LInf ℝ) => m univ) hmapL
    simp only [measure_univ] at this
    rwa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at this
  refine ⟨L, hLp, fun η hη => ?_, ?_⟩
  · obtain ⟨K, hK, hKS, hKc⟩ := exists_isCompact_subset_measure_compl_le hSc
      (isTight_map_of_continuous htight hΨ) hpath η hη
    refine ⟨Subtype.val ⁻¹' K, hSc.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
    rw [← preimage_compl,
      ← Measure.map_apply measurable_subtypeVal hK.isClosed.measurableSet.compl,
      hmapL]
    exact hKc
  · have e2 : L.map (Subtype.val : S → LInf ℝ) = ν.map Ψ := hmapL
    exact (weakConv_subtype_iff (D₀ := S)).2 (by rw [e2]; exact h1)

/-- **The weighted functional central limit theorem for stationary `m`-dependent sequences**
(the library's general form). Let `μ` be the law of a strictly stationary `m`-dependent sequence
with marginal `P` and distribution function `F`, `φ ≥ 0` a measurable, right-continuous weight,
and `G ∈ L₂(P)` a measurable envelope of the weighted class, `|f_t| ≤ G`
(`f_t = weightedIndicator φ t`). Then `Zₙ = φ √n (𝔽ₙ − F)` converges weakly
(Hoffmann-Jørgensen) in `B_m(ℝ)` with the sup norm to a tight Borel probability law `L`; its
coordinate process is centred Gaussian with the long-run covariance kernel
`(s, t) ↦ σ(f_s, f_t) = Cov(f_s(X₀), f_t(X₀)) + Σ_{j=1}^{m} (Cov(f_s(X₀), f_t(X_j)) +
Cov(f_t(X₀), f_s(X_j)))`. Only second moments of the envelope are used: no `p > 2`, no
mixing rate, no continuity from the left, monotonicity or lower bound on `φ`. Proof: the
weighted class is `P`-Donsker (`isDonsker_weightedIndicatorClass`), hence `IsDonskerL2`
(`isDonsker_iff_isDonskerL2`); its members are bounded (`|f_t| ≤ φ(t)`);
`exists_weakConv_empProcLInfOf_of_mDep` gives weak convergence in `ℓ^∞` of the class, which
passes to `B_m(ℝ)` as in `exists_weakConv_weightedEmpProc`, and the limit is identified by
`isCenteredGaussianProcess_of_weakConv_weightedEmpProc_of_mDep`. -/
theorem exists_weakConv_weightedEmpProc_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ} (hGm : Measurable G)
    (hG2 : MemLp G 2 (μ.map fun ω : ℕ → ℝ => ω 0))
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov μ m (weightedIndicator φ s) (weightedIndicator φ t)) L ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω : ℕ → ℝ => ω 0) φ) atTop L := by
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hDon := isDonsker_weightedIndicatorClass P hφ0 hφr hGm hG2 hG
  have hFm : ∀ f ∈ weightedIndicatorClass φ, Measurable f := by
    rintro _ ⟨t, rfl⟩; exact measurable_weightedIndicator φ t
  have henv : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hf2 : ∀ f ∈ weightedIndicatorClass φ, MemLp f 2 P := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (henv f hf z).trans (le_abs_self _))
  have hGi : Integrable G P := hG2.integrable one_le_two
  have : Nonempty (weightedIndicatorClass φ) := ⟨weightedIndicatorFn φ 0⟩
  have hL2 : IsDonskerL2 P (weightedIndicatorClass φ) :=
    (isDonsker_iff_isDonskerL2 hFm hf2 hGi henv).1 hDon
  have hbdd : ∀ f ∈ weightedIndicatorClass φ, ∃ B : ℝ, ∀ x, |f x| ≤ B := by
    rintro _ ⟨t, rfl⟩
    refine ⟨|φ t|, fun x => ?_⟩
    rw [weightedIndicator, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  have hB := isPointwiseCentredBounded_of_envelope hGi henv
  obtain ⟨ν, hν, htν, hconv, -⟩ := exists_weakConv_empProcLInfOf_of_mDep hs hm hL2 hFm hbdd hB
  obtain ⟨L, hL, hLt, hLconv⟩ :=
    exists_weakConv_weightedEmpProc_of_weakConv_lInf (μ := μ) P hφm hB htν hconv
  exact ⟨L, hL, hLt, isCenteredGaussianProcess_of_weakConv_weightedEmpProc_of_mDep hs hm hφm hB
    hLconv, hLconv⟩

/-- **`MDependentWeightedFCLT` holds**: the weighted functional
central limit theorem for stationary `m`-dependent sequences, for a continuous weight `φ ≥ 1`,
nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ φ^p dP < ∞`, `p > 2`. It is
the special case of `exists_weakConv_weightedEmpProc_of_mDep` with envelope `G = φ`
(`abs_weightedIndicator_le`); `∫ φ² dP ≤ ∫ φ^p dP` since `φ ≥ 1`. -/
theorem mDependentWeightedFCLT : MDependentWeightedFCLT := by
  intro μ _ m φ p hs hm hp hφc hφ1 hanti hmono hint
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => zero_le_one.trans (hφ1 t)
  have hG2 : MemLp φ 2 (μ.map fun ω : ℕ → ℝ => ω 0) := by
    refine (memLp_two_iff_integrable_sq hφc.measurable.aestronglyMeasurable).2 ?_
    refine hint.mono' (hφc.measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hφ1 x) (by push_cast; linarith)
  obtain ⟨L, hL, hLt, -, hconv⟩ := exists_weakConv_weightedEmpProc_of_mDep hs hm
    hφc.measurable hφ0 (fun _ => hφc.continuousWithinAt) hφc.measurable hG2
    (abs_weightedIndicator_le hφ0 hanti hmono)
  exact ⟨L, hL, hLt, hconv⟩

end WeightedFCLT


section Consequences

/-- **The delta method for the empirical `AVaR_{1/2}` of the `1`-dependent moving maxima**, with
no hypothesis: `avar_empiricalCDF_deltaMethod_maxPair` with `mDependentWeightedFCLT`, for
`Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` i.i.d. uniform on `[0, 1]`, and `φ(t) = (1 + |t|)²`. -/
theorem avar_empiricalCDF_deltaMethod_maxPair' :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
        (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0) fun t => (1 + |t|) ^ 2)
        atTop L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2))
            (cdf ((maxPairLaw unitUniform).map fun ω => ω 0)))) atTop
        (L.map fun h => ∫ x, avarDeriv (1 / 2)
          (cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x)
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) :=
  avar_empiricalCDF_deltaMethod_maxPair mDependentWeightedFCLT

/-- **`MDependentCircBlockBootstrap` from conditional equicontinuity alone**: with the weighted
FCLT supplied by `mDependentWeightedFCLT`, the block-bootstrap statement follows from
`MDependentCircBlockBootOsc` (`mDependentCircBlockBootstrap_of_fclt_of_osc`). Both are proved:
`mDependentCircBlockBootstrap` and `mDependentCircBlockBootOsc` in
`Literature/DistortionDependentBlockOsc.lean`. -/
theorem mDependentCircBlockBootstrap_of_osc (hO : MDependentCircBlockBootOsc) :
    MDependentCircBlockBootstrap :=
  mDependentCircBlockBootstrap_of_fclt_of_osc mDependentWeightedFCLT hO

/-- **Corrected BZ16, Theorem 5.4, for `m`-dependent data, with the limit identified**, given
`MDependentCircBlockBootOsc` (the weighted FCLT is `mDependentWeightedFCLT`):
`exists_gaussian_weakConv_and_blockBootstrap_of_mDependent` with `mDependentWeightedFCLT`. The
hypothesis-free version is `exists_gaussian_weakConv_and_blockBootstrap_of_mDep` in
`Literature/DistortionDependentBlockOsc.lean`. -/
theorem exists_gaussian_weakConv_and_blockBootstrap_of_mDependent'
    (hO : MDependentCircBlockBootOsc) (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    {m : ℕ} {φ : ℝ → ℝ} {p γ : ℝ} {ℓ : ℕ → ℕ} (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hp : 2 < p) (hφc : Continuous φ) (hφ1 : ∀ t, 1 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hint : Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0)) (hℓm : Monotone ℓ)
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : ∀ᶠ n in atTop, ℓ n < n) (hγ0 : 0 < γ)
    (hγ : γ < (p - 2) / (2 * (p - 1)))
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov μ m (weightedIndicator φ s) (weightedIndicator φ t)) L ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
          weightedBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L}) atTop (𝓝 0) :=
  exists_gaussian_weakConv_and_blockBootstrap_of_mDependent mDependentWeightedFCLT hO μ hs hm hp
    hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ

end Consequences

section NonVacuity

/-- **Non-vacuity of the `m`-dependent weighted FCLT, with no cited hypothesis**: for the
stationary `1`-dependent moving maxima `Xᵢ = max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ` on `[0, 1]`
(not independent, `not_indepFun_maxPairLaw_unitUniform`) and the unbounded weight
`φ(t) = (1 + |t|)²`, the weighted empirical process `φ √n (𝔽ₙ − F)` converges weakly in
`B_m(ℝ)` to a tight law whose coordinate process is centred Gaussian with the long-run
covariance kernel (`exists_weakConv_weightedEmpProc_of_mDep` with the envelope `G = φ`, square
integrable since the data lie in `[0, 1]`). -/
theorem exists_weakConv_weightedEmpProc_maxPair :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov (maxPairLaw unitUniform) 1
          (weightedIndicator (fun x => (1 + |x|) ^ 2) s)
          (weightedIndicator (fun x => (1 + |x|) ^ 2) t)) L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
        (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
          (fun x => (1 + |x|) ^ 2)) atTop L := by
  have hP := maxPairLaw_map_zero_compl_Icc
  have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hφc, hpos, hanti, hmono, -⟩ := polySqWeight_props
  have hae : ∀ᵐ x ∂((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0),
      x ∈ Icc (0 : ℝ) 1 := ae_iff.2 hP
  have hG2 : MemLp (fun x : ℝ => (1 + |x|) ^ 2) 2
      ((maxPairLaw unitUniform).map fun ω => ω 0) := by
    refine MemLp.of_bound hφc.aestronglyMeasurable 4 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hx.1]
    nlinarith [hx.1, hx.2]
  exact exists_weakConv_weightedEmpProc_of_mDep (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) hφc.measurable (fun t => (hpos t).le)
    (fun _ => hφc.continuousWithinAt) hφc.measurable hG2
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono)

/-- Non-vacuity of the reduction to `MDependentCircBlockBootOsc` (proved as
`mDependentCircBlockBootOsc`; hypothesis-free examples are in
`Literature/DistortionDependentBlockOsc.lean`), for the moving maxima of i.i.d. uniform variables,
`φ(t) = (1 + |t|)²` (`p = 3`) and
`ℓₙ = ⌊n^{1/8}⌋` (`γ = 1/8`). -/
example (hO : MDependentCircBlockBootOsc) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov (maxPairLaw unitUniform) 1
          (weightedIndicator (fun x => (1 + |x|) ^ 2) s)
          (weightedIndicator (fun x => (1 + |x|) ^ 2) t)) L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
        (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
          (fun x => (1 + |x|) ^ 2)) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n =>
          weightedBlockBootProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n)
            (n / eighthRootBlockLength n) ω I) L}) atTop (𝓝 0) := by
  have hP := maxPairLaw_map_zero_compl_Icc
  have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hφc, -, hanti, hmono, -⟩ := polySqWeight_props
  obtain ⟨hℓm, hℓ, hℓn, hℓγ⟩ := eighthRootBlockLength_props
  have hae : ∀ᵐ x ∂((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0),
      x ∈ Icc (0 : ℝ) 1 := ae_iff.2 hP
  have hint : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ (3 : ℝ))
      ((maxPairLaw unitUniform).map fun ω => ω 0) := by
    refine Integrable.mono' (integrable_const ((4 : ℝ) ^ (3 : ℝ)))
      (hφc.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have h4 : (1 + |x|) ^ 2 ≤ 4 := by rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  exact exists_gaussian_weakConv_and_blockBootstrap_of_mDependent' hO
    (maxPairLaw unitUniform) (m := 1) (p := 3) (γ := 1 / 8) (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) (by norm_num) hφc
    (fun t => one_le_pow₀ (by linarith [abs_nonneg t])) hanti hmono hint hℓm hℓ hℓn
    (by norm_num) (by norm_num) hℓγ

end NonVacuity

section Examples

/-- `unitUniform (−∞, 1/2] = 1/2`. -/
private theorem unitUniform_Iic_half : unitUniform (Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Iic,
    show Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩, Real.volume_Icc, sub_zero]

private theorem canonLaw_unitUniform_pi (s : Finset ℕ) :
    canonLaw unitUniform (Set.pi s fun _ => Iic (1 / 2 : ℝ)) =
      ENNReal.ofReal (1 / 2) ^ s.card := by
  rw [canonLaw, Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic, Finset.prod_const,
    unitUniform_Iic_half]

/-- **The moving maxima are not independent**: for `Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` i.i.d. uniform on
`[0, 1]`, `P(X₀ ≤ 1/2, X₁ ≤ 1/2) = 1/8` (all of `ξ₀, ξ₁, ξ₂` at most `1/2`), while
`P(X₀ ≤ 1/2) P(X₁ ≤ 1/2) = 1/16`; so `X₀` and `X₁` are dependent and `maxPairLaw unitUniform` is
a genuinely `1`-dependent sequence. -/
theorem not_indepFun_maxPairLaw_unitUniform :
    ¬ IndepFun (fun ω : ℕ → ℝ => ω 0) (fun ω : ℕ → ℝ => ω 1) (maxPairLaw unitUniform) := by
  intro h
  have key := h.measure_inter_preimage_eq_mul _ _ (measurableSet_Iic (a := (1 / 2 : ℝ)))
    (measurableSet_Iic (a := (1 / 2 : ℝ)))
  have hpre : ∀ S : Set (ℕ → ℝ), MeasurableSet S →
      maxPairLaw unitUniform S = canonLaw unitUniform (maxPairMap ⁻¹' S) := fun S hS => by
    rw [maxPairLaw, Measure.map_apply measurable_maxPairMap hS]
  have hm0 : MeasurableSet ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Iic (1 / 2)) :=
    measurable_pi_apply 0 measurableSet_Iic
  have hm1 : MeasurableSet ((fun ω : ℕ → ℝ => ω 1) ⁻¹' Iic (1 / 2)) :=
    measurable_pi_apply 1 measurableSet_Iic
  rw [hpre _ (hm0.inter hm1), hpre _ hm0, hpre _ hm1] at key
  have e01 : maxPairMap ⁻¹' ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Iic (1 / 2)) =
      Set.pi ({0, 1} : Finset ℕ) fun _ => Iic (1 / 2 : ℝ) := by
    ext ξ; simp [maxPairMap]
  have e12 : maxPairMap ⁻¹' ((fun ω : ℕ → ℝ => ω 1) ⁻¹' Iic (1 / 2)) =
      Set.pi ({1, 2} : Finset ℕ) fun _ => Iic (1 / 2 : ℝ) := by
    ext ξ; simp [maxPairMap]
  have e012 : maxPairMap ⁻¹' ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Iic (1 / 2) ∩
      (fun ω : ℕ → ℝ => ω 1) ⁻¹' Iic (1 / 2)) =
      Set.pi ({0, 1, 2} : Finset ℕ) fun _ => Iic (1 / 2 : ℝ) := by
    ext ξ; simp [maxPairMap]; exact fun h _ _ => h
  rw [e01, e12, e012, canonLaw_unitUniform_pi, canonLaw_unitUniform_pi,
    canonLaw_unitUniform_pi] at key
  have c2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  have c2' : ({1, 2} : Finset ℕ).card = 2 := by decide
  have c3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  rw [c2, c2', c3] at key
  rw [← pow_add, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at key
  norm_num at key

/-- The i.i.d. sequence with law `Q` is strictly stationary. -/
theorem isStationarySeq_canonLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    IsStationarySeq (canonLaw Q) :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => Q) (f := fun i => i + 1)
    fun _ _ h => Nat.succ_injective h

/-- The i.i.d. sequence with law `Q` is `0`-dependent. -/
theorem isMDependentSeq_canonLaw_zero (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    IsMDependentSeq (canonLaw Q) 0 := by
  intro n
  have hiI : iIndep (fun i => MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance)
      (canonLaw Q) := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
    rwa [iIndepFun_iff_iIndep] at h
  exact indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hiI
    (Set.disjoint_left.2 fun i hi hj => by simp only [mem_Iic, mem_Ici] at hi hj; omega)

/-- The weight `φ(t) = 2 e^{|t|/2} / (2 + |t|)`. -/
noncomputable def expHalfWeight (t : ℝ) : ℝ := 2 * Real.exp (|t| / 2) / (2 + |t|)

private theorem expHalfWeight_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * Real.exp (a / 2) / (2 + a) ≤ 2 * Real.exp (b / 2) / (2 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 := Real.add_one_le_exp ((b - a) / 2)
  have h2 : Real.exp (b / 2) = Real.exp (a / 2) * Real.exp ((b - a) / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  have he := Real.exp_pos (a / 2)
  have h3 : 2 + b ≤ Real.exp ((b - a) / 2) * (2 + a) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 he.le]

/-- `φ` is continuous, `φ ≥ 1`, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`. -/
theorem expHalfWeight_props :
    Continuous expHalfWeight ∧ (∀ t, 1 ≤ expHalfWeight t) ∧
      AntitoneOn expHalfWeight (Iic 0) ∧ MonotoneOn expHalfWeight (Ici 0) := by
  refine ⟨?_, fun t => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · unfold expHalfWeight
    exact Continuous.div (show Continuous (fun t : ℝ => 2 * Real.exp (|t| / 2)) by fun_prop)
      (show Continuous (fun t : ℝ => 2 + |t|) by fun_prop)
      fun t => (show 0 < 2 + |t| by positivity).ne'
  · unfold expHalfWeight
    rw [le_div_iff₀ (by positivity), one_mul]
    have := Real.add_one_le_exp (|t| / 2)
    linarith
  · simp only [mem_Iic] at ha hb
    unfold expHalfWeight
    exact expHalfWeight_mono (abs_nonneg b) (by rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith)
  · simp only [mem_Ici] at ha hb
    unfold expHalfWeight
    exact expHalfWeight_mono (abs_nonneg a) (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith)

/-- `∫ φ² dP < ∞` for `P` the law of `−E`, `E` standard exponential: `φ(x)² eˣ = 4/(2 + |x|)²`
on `(−∞, 0]`. -/
theorem integrable_expHalfWeight_sq :
    Integrable (fun x => expHalfWeight x ^ 2) negExpLaw := by
  rw [negExpLaw, integrable_withDensity_iff (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (((integrable_polyWeight (lam := 2) one_lt_two).const_mul 4).restrict)
    (((expHalfWeight_props.1.pow 2).measurable.mul
      Real.measurable_exp.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx' : x ≤ 0 := hx
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, expHalfWeight,
    abs_of_nonneg (by positivity), Real.norm_eq_abs, Real.rpow_neg (by positivity),
    Real.rpow_two, div_pow, mul_pow, ← Real.exp_natCast_mul, abs_of_nonpos hx']
  have e : Real.exp ((2 : ℕ) * (-x / 2)) * Real.exp x = 1 := by
    rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  rw [div_mul_eq_mul_div, mul_assoc, e, mul_one, ← div_eq_mul_inv,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)

/-- `∫ φ^p dP = ∞` for every `p > 2`: on `(−∞, 0]`, `φ(x)^p eˣ ≥ 1` once
`log(1 + |x|/2) ≤ c|x|`, `c = (p − 2)/(2p)`, which holds for `|x| ≥ 1/c²`. -/
theorem not_integrable_expHalfWeight_rpow {p : ℝ} (hp : 2 < p) :
    ¬ Integrable (fun x => expHalfWeight x ^ p) negExpLaw := by
  intro hint
  rw [negExpLaw, integrable_withDensity_iff (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint
  set c : ℝ := (p - 2) / (2 * p) with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  set Y : ℝ := 1 / c ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hge : ∀ x ≤ -Y, 1 ≤ ‖expHalfWeight x ^ p * (ENNReal.ofReal (Real.exp x)).toReal‖ := by
    intro x hx
    set y := -x with hy
    have hyY : Y ≤ y := by linarith
    have hy0 : 0 ≤ y := hY0.trans hyY
    have habs : |x| = y := by rw [abs_of_nonpos (by linarith)]
    have ha : 0 < expHalfWeight x := by unfold expHalfWeight; positivity
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.rpow_def_of_pos ha, ← Real.exp_add,
      Real.one_le_exp_iff]
    -- `log(1 + y/2) ≤ c y`
    have hcy : 1 + y / 2 ≤ Real.exp (c * y) := by
      have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc0.le hy0)
      have : c ^ 2 * y ≥ 1 := by
        rw [hY] at hyY
        rw [ge_iff_le, ← div_le_iff₀' (by positivity)]
        exact hyY
      nlinarith [mul_nonneg hc0.le hy0]
    have hlog : Real.log (1 + y / 2) ≤ c * y := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact hcy
    have hla : Real.log (expHalfWeight x) = y / 2 - Real.log (1 + y / 2) := by
      unfold expHalfWeight
      rw [habs, show 2 + y = 2 * (1 + y / 2) by ring, mul_div_mul_left _ _ two_ne_zero,
        Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    rw [hla, hy]
    have hpc : p * c = (p - 2) / 2 := by rw [hc]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ p)]
  have hfin := hint.measure_norm_ge_lt_top (ε := 1) one_pos
  have hsub : Iic (-Y) ⊆ {x | 1 ≤ ‖expHalfWeight x ^ p *
      (ENNReal.ofReal (Real.exp x)).toReal‖} := fun x hx => hge x hx
  have hinf : (volume.restrict (Iic (0 : ℝ))) (Iic (-Y)) = ∞ := by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic,
      min_eq_left (by linarith), Real.volume_Iic]
  exact (measure_mono hsub).trans_lt hfin |>.ne hinf

/-- **An instance beyond `E φ(X)^p < ∞`, `p > 2`**: for the i.i.d. (`0`-dependent) sequence with
the law `P` of `−E`, `E` standard exponential (unbounded support), and the continuous weight
`φ(t) = 2 e^{|t|/2} / (2 + |t|) ≥ 1`, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`,
one has `∫ φ² dP < ∞` but `∫ φ^p dP = ∞` for every `p > 2`, so the moment hypothesis of
`MDependentWeightedFCLT` (and of BZ16, Example 4.4) fails, while
`exists_weakConv_weightedEmpProc_of_mDep` applies: `φ √n (𝔽ₙ − F)` converges weakly in `B_m(ℝ)`
to a tight centred Gaussian law with the (lag-`0`) long-run covariance kernel. -/
theorem exists_weakConv_weightedEmpProc_negExpLaw :
    Continuous expHalfWeight ∧ (∀ t, 1 ≤ expHalfWeight t) ∧
      AntitoneOn expHalfWeight (Iic 0) ∧ MonotoneOn expHalfWeight (Ici 0) ∧
      Integrable (fun x => expHalfWeight x ^ 2) negExpLaw ∧
      (∀ p : ℝ, 2 < p → ¬ Integrable (fun x => expHalfWeight x ^ p) negExpLaw) ∧
      ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
        (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
        IsCenteredGaussianProcess
          (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
          (fun s t => mDepLongRunCov (canonLaw negExpLaw) 0
            (weightedIndicator expHalfWeight s) (weightedIndicator expHalfWeight t)) L ∧
        WeakConv (fun _ : ℕ => canonLaw negExpLaw)
          (weightedEmpProc ((canonLaw negExpLaw).map fun ω => ω 0) expHalfWeight) atTop L := by
  obtain ⟨hφc, hφ1, hanti, hmono⟩ := expHalfWeight_props
  have hφ0 : ∀ t, 0 ≤ expHalfWeight t := fun t => zero_le_one.trans (hφ1 t)
  have hP : (canonLaw negExpLaw).map (fun ω : ℕ → ℝ => ω 0) = negExpLaw :=
    Measure.infinitePi_map_eval _ 0
  have hG2 : MemLp expHalfWeight 2 ((canonLaw negExpLaw).map fun ω : ℕ → ℝ => ω 0) := by
    rw [hP]
    exact (memLp_two_iff_integrable_sq hφc.measurable.aestronglyMeasurable).2
      integrable_expHalfWeight_sq
  refine ⟨hφc, hφ1, hanti, hmono, integrable_expHalfWeight_sq,
    fun p hp => not_integrable_expHalfWeight_rpow hp, ?_⟩
  exact exists_weakConv_weightedEmpProc_of_mDep (isStationarySeq_canonLaw _)
    (isMDependentSeq_canonLaw_zero _) hφc.measurable hφ0 (fun _ => hφc.continuousWithinAt)
    hφc.measurable hG2 (abs_weightedIndicator_le hφ0 hanti hmono)

end Examples

end EmpiricalProcess
