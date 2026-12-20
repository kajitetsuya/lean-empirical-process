/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionDependent

/-!
# Block bootstrap consistency for stationary `m`-dependent data

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16): Section 5.2,
(26)–(27) and Lemma 5.3 (p. 1197), Theorem 5.4 and its proof (p. 1198), with condition (f′),
(22) (p. 1191), and the space `D_φ` (p. 1189). Definitions and encodings as in
`Literature/DistortionDependent.lean` (`circBlockSample`, `circBlockEmpiricalCDF`,
`blockBootEmpiricalCDF`, `weightedBlockBootProc`, `IsStationarySeq`, `IsMDependentSeq`,
`maxPairLaw`), `Literature/WeightedEmpiricalDF.lean` (`weightedIndicator`, `weightedEmpProc`,
`BoundedMeasurable`) and `Bootstrap/InProbability.lean` (`unifLaw`, `dBL`).

## Setting

The data are the coordinates `X₀, X₁, …` of `ℝ^ℕ` under a probability `μ` with marginal `P`
(distribution function `F`), `𝔽ₙ` is the empirical distribution function of `X₀, …, X_{n−1}`,
and the circular block bootstrap draws `kₙ = ⌊n/ℓₙ⌋` block start points `I : Fin kₙ → Fin n`
uniformly (BZ16, p. 1197). Bootstrap consistency is consistency in outer probability for the
bounded Lipschitz distance, `μ*(d_BL(law_I Ẑ*ₙ, L) > ε) → 0` (the form of BZ16, (22)).

## The source error and its repair

BZ16's `𝔽*ₙ = circBlockEmpiricalCDF` has total mass `kₙℓₙ/n`, so `√n (𝔽*ₙ − 𝔽ₙ)` is not in
`D_φ` whenever `ℓₙ ∤ n` and BZ16, Lemma 5.3, fails (`circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero`
in `Literature/DistortionDependent.lean`). The proof of Theorem 5.4 (p. 1198) obtains the
bootstrap limit from a result on the block bootstrap of empirical processes indexed by the class
`{f_x}` (Radulovic (1996), Theorem 1) and identifies `x ↦ φ(x) √n (𝔽*ₙ(x) − 𝔽ₙ(x))` with
`f_x ↦ √n (∫ f_x d𝔽*ₙ − ∫ f_x d𝔽ₙ)`. The second object is `circBlockBootProc` here; by
`circBlockBootProcFun_eq` the two differ by `φ(x) 1_{x ≥ 0} √n (kₙℓₙ/n − 1)`, which is not small
in `‖·‖_φ` for unbounded `φ`. The class-indexed process `V*ₙ` is always bounded, and Theorem 5.4
is read here for it (`MDependentCircBlockBootstrap`). The repaired statement, for the normalized
resample distribution function `𝔽̃*ₙ = blockBootEmpiricalCDF` (total mass one) and
`Ẑ*ₙ = φ √n (𝔽̃*ₙ − 𝔽ₙ) = weightedBlockBootProc`, is then PROVED from it:

* `circBlockBootProcFun_eq`: `V*ₙ(x) = φ(x) √n (𝔽*ₙ(x) − 𝔽ₙ(x)) − φ(x) 1_{x≥0} √n (kℓ/n − 1)`.
* `weightedBlockBootProcFun_sub_circBlockBootProcFun`,
  `dist_weightedBlockBootProc_circBlockBootProc_le`: `‖Ẑ*ₙ − V*ₙ‖ ≤ |√n (1 − kℓ/n)| Ḡ*`, with
  `Ḡ*` the resample mean of an envelope `G` of the weighted class.
* `avg_sum_circBlockSample`: the bootstrap mean of `Ḡ*` is the sample mean `n⁻¹ Σ G(Xᵢ)`
  (every position of a circular block is uniform on the sample).
* `dBL_unifLaw_weightedBlockBootProc_circBlockBootProc_le`:
  `d_BL(law_I Ẑ*ₙ, law_I V*ₙ) ≤ |√n (1 − kℓ/n)| n⁻¹ Σ_{i<n} G(Xᵢ)`.
* `tendsto_measure_dBL_weightedBlockBootProc_of_circBlockBootProc`: for identically distributed
  coordinates, `G ∈ L₁(P)` and `√n (1 − kₙℓₙ/n) → 0`, consistency of `V*ₙ` implies consistency
  of `Ẑ*ₙ` for the same limit (Markov's inequality in the data).
* `tendsto_sqrt_mul_one_sub_div_blocks`: with `kₙ = ⌊n/ℓₙ⌋` and `ℓₙ = O(n^γ)`, `γ < 1/2`,
  `0 ≤ √n (1 − kₙℓₙ/n) ≤ ℓₙ/√n → 0`. BZ16's condition (c) gives
  `γ < (p − 2)/(2(p − 1)) < 1/2`.

## Main declarations

* `MDependentCircBlockBootstrap` (stated as a Prop; proved as `mDependentCircBlockBootstrap` in
  `Literature/DistortionDependentBlockOsc.lean`): BZ16, Theorem 5.4, specialized to strictly
  stationary `m`-dependent data, for the class-indexed process `V*ₙ`; see its docstring.
* `exists_weakConv_and_blockBootstrap_of_mDependent` (corrected Theorem 5.4): given the
  Prop as a hypothesis (supplied by `mDependentCircBlockBootstrap`), for strictly stationary
  `m`-dependent data, a weight `φ ≥ 1` as in BZ16, Section 4,
  `∫ φ^p dF < ∞` (`p > 2`), and block lengths `ℓₙ ↗ ∞`, `ℓₙ < n`, `ℓₙ = O(n^γ)`,
  `0 < γ < (p − 2)/(2(p − 1))`, there is a tight law `L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L`
  and the normalized circular block bootstrap `Ẑ*ₙ` consistent for `L` in outer probability.
  This discharges the bootstrap hypothesis of `QuasiHadamardDiff.empiricalCDF_blockBootstrap`.
* `QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDependent`: the block-bootstrap delta
  method for stationary `m`-dependent data (BZ16, Corollary 4.2 (iii), with Theorem 5.4
  corrected).
* `avar_empiricalCDF_blockBootstrap_maxPair` (non-vacuity, genuinely dependent data): for the
  stationary `1`-dependent sequence `Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` i.i.d. uniform on `[0, 1]`,
  `φ(t) = (1 + |t|)²` (`p = 3`), `ℓₙ = ⌊n^{1/8}⌋` (`γ = 1/8 < 1/4`) and `AVaR_{1/2}`: every
  hypothesis other than the Prop is verified (the hypothesis-free form is
  `avar_empiricalCDF_blockBootstrap_maxPair_of_mDep`), including the a.e. differentiability of the
  distortion at `F(x)` (`cdf_maxPairLaw_map_zero`: `F(t) = t²` on `[0, 1]`;
  `volume_cdf_maxPairLaw_eq_half`), and the normalized block bootstrap of
  `√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F))` is consistent.

## Conventions and deviations

* The library's `f_x = weightedIndicator φ x` is `φ(x) 1_{(−∞, x]}` for `x < 0` and
  `−φ(x) 1_{(x, ∞)}` for `x ≥ 0`; BZ16 (p. 1198) put `x = 0` in the first branch. At `x = 0`
  the two class-indexed processes differ by the constant `φ(0) √n (kₙℓₙ/n − 1)`, of size at most
  `φ(0) ℓₙ/√n → 0`, so the two readings of the statement are equivalent.
* The Prop keeps BZ16's `kₙ = ⌊n/ℓₙ⌋` and `ℓₙ ↗ ∞` (monotone, tending to infinity), with
  `ℓₙ < n` for large `n` (BZ16: for all `n`); `m`-dependent sequences have `βᵢ = 0` for `i > m`,
  so BZ16's mixing condition (b) holds for every `b`.
* Outer probabilities and the Borel bounded Lipschitz distance on `B_m(ℝ)` replace BZ16's `d°_BL`
  on `(D_φ, ‖·‖_φ)` (open-ball σ-algebra); `> ε` replaces `≥ δ` in (22).

## Proved elsewhere

The Prop `MDependentCircBlockBootstrap` is proved for `m`-dependent data in
`Literature/DistortionDependentBlockOsc.lean` (`mDependentCircBlockBootstrap`, from the general
`tendsto_measure_dBL_circBlockBootProc_of_mDep`), with hypothesis-free versions
`exists_gaussian_weakConv_and_blockBootstrap_of_mDep`,
`QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDep` and
`avar_empiricalCDF_blockBootstrap_maxPair_of_mDep`. Its ingredients are the conditional
finite-dimensional CLT (`Literature/DistortionDependentBlockFidi.lean`), the identification of the
limit's marginals (`Literature/DistortionDependentCLT.lean`), the weighted FCLT
`mDependentWeightedFCLT` (`Literature/DistortionDependentFCLT.lean`) and conditional asymptotic
equicontinuity over the weighted class (`Literature/DistortionDependentBlockOsc.lean`).

## Not formalized

Block-bootstrap consistency for β-mixing data beyond `m`-dependence. Radulovic (1996) and Arcones
and Yu (1994) are not available locally.
Also not formalized: BZ16's almost sure condition (f) and Bühlmann (1995), and the almost sure
consistency of the blockwise scheme of Beutner and Zähle (2018), Section 2.2 (pp. 4–5), with
`kₙ − 1` blocks of length `ℓₙ` and one of length `n − (kₙ − 1)ℓₙ`, start points uniform on
`{1, …, n − ℓₙ + 1}`, and centring at `Cₙ = E′[𝔽*ₙ]`. Its consistency in outer probability for
stationary `m`-dependent data is proved in
`EmpiricalProcess.Literature.DistortionDependentMovingBlock`
(`tendsto_measure_dBL_movBlockBootProc_of_mDep`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal

section CircBlockProc

/-- **BZ16's circular block bootstrap process, indexed by the class** (proof of Theorem 5.4,
p. 1198): `t ↦ √n (∫ f_t d𝔽*ₙ − ∫ f_t d𝔽ₙ)`, `f_t = weightedIndicator φ t`, with BZ16's
`𝔽*ₙ = n⁻¹ Σᵢ Wₙᵢ 1_{[Xᵢ, ∞)}` of (26)–(27), written as a sum over the `kℓ` resampled values. -/
noncomputable def circBlockBootProcFun (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) (t : ℝ) : ℝ :=
  Real.sqrt n * ((n : ℝ)⁻¹ *
    ∑ m : Fin (k * ℓ), weightedIndicator φ t (circBlockSample n ℓ k ω I m) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, weightedIndicator φ t (ω i))

open Classical in
/-- BZ16's class-indexed circular block bootstrap process `V*ₙ` as an element of `B_m(ℝ)` (it is
bounded and measurable for measurable `φ` with an envelope of the weighted class,
`boundedMeasurableEval_circBlockBootProc`; `0` otherwise, the library's encoding). -/
noncomputable def circBlockBootProc (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) : BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (circBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) then
    ⟨_, h⟩ else 0

/-- **The offset in the proof of BZ16, Theorem 5.4**: the class-indexed process is
`φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))` minus `φ(t) 1_{t ≥ 0} √n (kℓ/n − 1)`; the offset vanishes only for
`t < 0` or `kℓ = n` (or `φ(t) = 0`). -/
theorem circBlockBootProcFun_eq (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin n)
    (t : ℝ) :
    circBlockBootProcFun φ n ℓ k ω I t =
      φ t * (Real.sqrt n * (circBlockEmpiricalCDF n ℓ k ω I t - empiricalCDF n ω t)) -
        φ t * (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t *
          (Real.sqrt n * (((k * ℓ : ℕ) : ℝ) / n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [circBlockBootProcFun]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [circBlockBootProcFun, circBlockEmpiricalCDF, empiricalCDF, weightedIndicator,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem measurable_weightedIndicator_left {φ : ℝ → ℝ} (hφ : Measurable φ) (x : ℝ) :
    Measurable fun t => weightedIndicator φ t x := by
  have e : (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) x) =
      (Ici x).indicator fun _ => (1 : ℝ) := by
    funext t
    by_cases h : x ≤ t
    · rw [indicator_of_mem (mem_Iic.2 h), indicator_of_mem (mem_Ici.2 h)]
    · rw [indicator_of_notMem (fun h' => h (mem_Iic.1 h')),
        indicator_of_notMem (fun h' => h (mem_Ici.1 h'))]
  unfold weightedIndicator
  refine hφ.mul (Measurable.sub ?_ (measurable_const.indicator measurableSet_Ici))
  change Measurable fun t => (Iic t).indicator (fun _ => (1 : ℝ)) x
  rw [e]
  exact measurable_const.indicator measurableSet_Ici

variable {φ G : ℝ → ℝ}

/-- For measurable `φ` and an envelope `G` of the weighted class, `V*ₙ` has the values
`circBlockBootProcFun`. -/
theorem boundedMeasurableEval_circBlockBootProc (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) (t : ℝ) :
    boundedMeasurableEval ℝ (circBlockBootProc φ n ℓ k ω I) t =
      circBlockBootProcFun φ n ℓ k ω I t := by
  set y := circBlockSample n ℓ k ω I
  set M := Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin (k * ℓ), G (y i) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i))
  have hb : ∀ (p : ℕ) (a : ℕ → ℝ) (s : ℝ),
      |(n : ℝ)⁻¹ * ∑ i : Fin p, weightedIndicator φ s (a i)| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin p, G (a i) := fun p a s => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hG s (a i))) (by positivity)
  have hbd : ∀ s, |circBlockBootProcFun φ n ℓ k ω I s| ≤ M := fun s => by
    rw [circBlockBootProcFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hb _ y s) (hb _ ω s)))
      (Real.sqrt_nonneg _)
  have hfun : (⇑(linfOfFun (circBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) =
      circBlockBootProcFun φ n ℓ k ω I := funext fun s => linfOfFun_apply hbd s
  have hm : Measurable (⇑(linfOfFun (circBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) := by
    rw [hfun]
    unfold circBlockBootProcFun
    refine measurable_const.mul (Measurable.sub (measurable_const.mul ?_)
      (measurable_const.mul ?_))
    · exact Finset.measurable_sum (Finset.univ : Finset (Fin (k * ℓ))) fun m _ =>
        measurable_weightedIndicator_left hφ (circBlockSample n ℓ k ω I m)
    · exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun m _ =>
        measurable_weightedIndicator_left hφ (ω m)
  unfold circBlockBootProc
  simp only [hm, ↓reduceDIte]
  rw [boundedMeasurableEval_apply]
  exact congrFun hfun t

end CircBlockProc

section Averages

private theorem natCast_mul_sum_comp_eval {n k : ℕ} [NeZero n] (j : Fin k) (h : Fin n → ℝ) :
    (n : ℝ) * ∑ I : Fin k → Fin n, h (I j) =
      (Fintype.card (Fin k → Fin n) : ℝ) * ∑ a, h a := by
  have hshift : ∀ c : Fin n, ∑ I : Fin k → Fin n, h (I j) = ∑ I : Fin k → Fin n, h (I j + c) :=
    fun c => by
      have := Equiv.sum_comp (Equiv.addRight (Pi.single j c : Fin k → Fin n)) (fun I => h (I j))
      rw [← this]
      simp
  calc (n : ℝ) * ∑ I : Fin k → Fin n, h (I j)
      = ∑ c : Fin n, ∑ I : Fin k → Fin n, h (I j + c) := by
        rw [Finset.sum_congr rfl fun c _ => (hshift c).symm, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ I : Fin k → Fin n, ∑ c : Fin n, h (I j + c) := Finset.sum_comm
    _ = ∑ _I : Fin k → Fin n, ∑ a, h a := Finset.sum_congr rfl fun I _ =>
        Equiv.sum_comp (Equiv.addLeft (I j)) h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sum_comp_add_mod_eq {n : ℕ} [NeZero n] (g : ℕ → ℝ) (r : ℕ) :
    ∑ a : Fin n, g (((a : ℕ) + r) % n) = ∑ a : Fin n, g a := by
  have := Equiv.sum_comp (Equiv.addRight (Fin.ofNat n r)) (fun a : Fin n => g a)
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Fin.val_add, Nat.add_mod_mod]

/-- The bootstrap mean of the envelope over the circular block resample is the sample mean. -/
theorem avg_sum_circBlockSample {n ℓ k : ℕ} (hn : 0 < n) (hkℓ : 0 < k * ℓ) (G : ℝ → ℝ)
    (ω : ℕ → ℝ) :
    (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ * ∑ I : Fin k → Fin n,
        (((k * ℓ : ℕ) : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), G (circBlockSample n ℓ k ω I m)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkℓ' : ((k * ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkℓ.ne'
  have hc : (Fintype.card (Fin k → Fin n) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Fin k → Fin n) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hm : ∀ m : Fin (k * ℓ), (n : ℝ) * ∑ I : Fin k → Fin n, G (circBlockSample n ℓ k ω I m) =
      (Fintype.card (Fin k → Fin n) : ℝ) * ∑ i : Fin n, G (ω i) := fun m => by
    have hj : (m : ℕ) / ℓ < k := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.2 (Nat.mul_comm k ℓ))
    have e : ∀ I : Fin k → Fin n, circBlockSample n ℓ k ω I m =
        ω ((((I ⟨m / ℓ, hj⟩ : Fin n) : ℕ) + m % ℓ) % n) := fun I => by
      simp only [circBlockSample, m.2, ↓reduceDIte]
    simp only [e]
    rw [natCast_mul_sum_comp_eval (n := n) (k := k) ⟨m / ℓ, hj⟩
        fun a : Fin n => G (ω (((a : ℕ) + m % ℓ) % n)),
      sum_comp_add_mod_eq (fun i => G (ω i)) (m % ℓ)]
  have hm' : ∀ m : Fin (k * ℓ), ∑ I : Fin k → Fin n, G (circBlockSample n ℓ k ω I m) =
      (Fintype.card (Fin k → Fin n) : ℝ) * (∑ i : Fin n, G (ω i)) / n := fun m => by
    rw [eq_div_iff hn', mul_comm, hm m]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun m _ => hm' m,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Averages

section Comparison

variable {φ G : ℝ → ℝ}

/-- The normalized and BZ16's block bootstrap processes differ by `√n (1 − kℓ/n)` times the
resample mean of `f_t`. -/
theorem weightedBlockBootProcFun_sub_circBlockBootProcFun {n ℓ k : ℕ} (hn : 0 < n)
    (hkℓ : 0 < k * ℓ) (ω : ℕ → ℝ) (I : Fin k → Fin n) (t : ℝ) :
    weightedBlockBootProcFun φ n ℓ k ω I t - circBlockBootProcFun φ n ℓ k ω I t =
      Real.sqrt n * (1 - ((k * ℓ : ℕ) : ℝ) / n) * (((k * ℓ : ℕ) : ℝ)⁻¹ *
        ∑ m : Fin (k * ℓ), weightedIndicator φ t (circBlockSample n ℓ k ω I m)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkℓ' : ((k * ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkℓ.ne'
  simp only [weightedBlockBootProcFun, blockBootEmpiricalCDF, circBlockBootProcFun,
    empiricalCDF, weightedIndicator, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **The normalization error in `B_m(ℝ)`**: for an envelope `G` of the weighted class,
`‖Ẑ*ₙ − V*ₙ‖ ≤ |√n (1 − kℓ/n)| (kℓ)⁻¹ Σₘ G(Y*ₘ)`, with `Ẑ*ₙ` the normalized and `V*ₙ` BZ16's
block bootstrap process and `Y*` the resample. -/
theorem dist_weightedBlockBootProc_circBlockBootProc_le (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n) (hkℓ : 0 < k * ℓ)
    (ω : ℕ → ℝ) (I : Fin k → Fin n) :
    dist (weightedBlockBootProc φ n ℓ k ω I) (circBlockBootProc φ n ℓ k ω I) ≤
      |Real.sqrt n * (1 - ((k * ℓ : ℕ) : ℝ) / n)| *
        (((k * ℓ : ℕ) : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), G (circBlockSample n ℓ k ω I m)) := by
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hG 0 x)
  have hS : 0 ≤ ((k * ℓ : ℕ) : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), G (circBlockSample n ℓ k ω I m) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hG0 _)
  rw [dist_eq_norm]
  change ‖((weightedBlockBootProc φ n ℓ k ω I - circBlockBootProc φ n ℓ k ω I :
    BoundedMeasurable ℝ) : LInf ℝ)‖ ≤ _
  rw [Submodule.coe_sub]
  refine lp.norm_le_of_forall_le (mul_nonneg (abs_nonneg _) hS) fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, ← boundedMeasurableEval_apply,
    ← boundedMeasurableEval_apply, boundedMeasurableEval_weightedBlockBootProc hφ hG hn hkℓ,
    boundedMeasurableEval_circBlockBootProc hφ hG, Real.norm_eq_abs,
    weightedBlockBootProcFun_sub_circBlockBootProcFun hn hkℓ, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ => hG t _)) (by positivity)

/-- **Comparison of the two conditional laws**: `d_BL(law_I Ẑ*ₙ, law_I V*ₙ) ≤
|√n (1 − kℓ/n)| n⁻¹ Σ_{i<n} G(Xᵢ)`. -/
theorem dBL_unifLaw_weightedBlockBootProc_circBlockBootProc_le (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n) (hkℓ : 0 < k * ℓ)
    (ω : ℕ → ℝ) :
    dBL (unifLaw fun I : Fin k → Fin n => weightedBlockBootProc φ n ℓ k ω I)
        (unifLaw fun I : Fin k → Fin n => circBlockBootProc φ n ℓ k ω I) ≤
      |Real.sqrt n * (1 - ((k * ℓ : ℕ) : ℝ) / n)| * ((n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine (dBL_unifLaw_le _ _).trans ?_
  rw [← avg_sum_circBlockSample hn hkℓ G ω, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dist_weightedBlockBootProc_circBlockBootProc_le hφ hG hn hkℓ
    ω I) (by positivity)

end Comparison

section Reduction

/-- Under a stationary law every coordinate has the law of the first. -/
theorem IsStationarySeq.map_eval {μ : Measure (ℕ → ℝ)} (hs : IsStationarySeq μ) (i : ℕ) :
    μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hsh : Measurable (fun ω : ℕ → ℝ => fun j => ω (j + 1)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (j + 1)
    calc μ.map (fun ω : ℕ → ℝ => ω (i + 1))
        = μ.map ((fun ω : ℕ → ℝ => ω i) ∘ fun ω : ℕ → ℝ => fun j => ω (j + 1)) := rfl
      _ = (μ.map fun ω : ℕ → ℝ => fun j => ω (j + 1)).map fun ω : ℕ → ℝ => ω i :=
          (Measure.map_map (measurable_pi_apply i) hsh).symm
      _ = μ.map fun ω : ℕ → ℝ => ω 0 := by rw [show μ.map _ = μ from hs, ih]

variable {φ G : ℝ → ℝ}

/-- Markov's inequality for the sample mean of `G` under identically distributed coordinates:
`μ(a ≤ c n⁻¹ Σ_{i<n} G(Xᵢ)) ≤ c E G(X₀) / a`. -/
private theorem measure_le_mul_avg_le (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G (μ.map fun ω : ℕ → ℝ => ω 0)) {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 < a) (n : ℕ) :
    μ {ω | a ≤ c * ((n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i))} ≤
      ENNReal.ofReal (c * (∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0)) / a) := by
  have hi : ∀ i : ℕ, Integrable (fun ω : ℕ → ℝ => G (ω i)) μ := fun i =>
    (show Integrable G (μ.map fun ω : ℕ → ℝ => ω i) from (hmarg i).symm ▸ hGi).comp_measurable
      (measurable_pi_apply i)
  have hint : Integrable (fun ω : ℕ → ℝ => c * ((n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i))) μ :=
    ((integrable_finsetSum (Finset.univ : Finset (Fin n))
      fun (i : Fin n) _ => hi (i : ℕ)).const_mul _).const_mul _
  have hval : ∫ ω, c * ((n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i)) ∂μ ≤
      c * ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0) := by
    have he : ∀ i : ℕ, ∫ ω, G (ω i) ∂μ = ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0) := fun i => by
      rw [← hmarg i, integral_map (measurable_pi_apply i).aemeasurable
        ((hmarg i).symm ▸ hGi).aestronglyMeasurable]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun (i : Fin n) _ => hi (i : ℕ)]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      exact integral_nonneg fun x => hG0 x
    · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
    mul_nonneg hc (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hG0 _))) hint a
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ha, mul_comm]
  exact hM.trans hval

/-- **From BZ16's block bootstrap process to the normalized one.** Let the coordinates be
identically distributed under `μ` with marginal `P`, `G ∈ L₁(P)` an envelope of
`weightedIndicatorClass φ`, `φ` measurable, and `k, ℓ` with `kₙℓₙ > 0` eventually and
`√n (1 − kₙℓₙ/n) → 0`. If the conditional law of BZ16's process `V*ₙ = circBlockBootProc` is
consistent for `L` in outer probability, so is the conditional law of the normalized process
`Ẑ*ₙ = weightedBlockBootProc`. -/
theorem tendsto_measure_dBL_weightedBlockBootProc_of_circBlockBootProc
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0)
    (hφ : Measurable φ) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hGi : Integrable G (μ.map fun ω : ℕ → ℝ => ω 0)) {ℓ k : ℕ → ℕ}
    (hkℓ : ∀ᶠ n in atTop, 0 < k n * ℓ n)
    (hc : Tendsto (fun n : ℕ => Real.sqrt n * (1 - ((k n * ℓ n : ℕ) : ℝ) / n)) atTop (𝓝 0))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => circBlockBootProc φ n (ℓ n) (k n) ω I) L})
      atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I) L})
      atTop (𝓝 0) := by
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hG 0 x)
  set EG := ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0)
  set c : ℕ → ℝ := fun n => |Real.sqrt n * (1 - ((k n * ℓ n : ℕ) : ℝ) / n)|
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun n => μ {ω | ε / 2 <
      dBL (unifLaw fun I : Fin (k n) → Fin n => circBlockBootProc φ n (ℓ n) (k n) ω I) L} +
      ENNReal.ofReal (c n * EG / (ε / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (c n * EG / (ε / 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have := ((hc.abs).mul_const EG).div_const (ε / 2)
      rw [abs_zero, zero_mul, zero_div] at this
      exact this
    simpa using (hV (ε / 2) hε2).add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hkℓ, eventually_gt_atTop 0] with n hkn hn
  have : NeZero n := ⟨hn.ne'⟩
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_le_mul_avg_le μ hmarg hG0 hGi (abs_nonneg _) hε2 n)))
  have := isProbabilityMeasure_unifLaw
    fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I
  have := isProbabilityMeasure_unifLaw
    fun I : Fin (k n) → Fin n => circBlockBootProc φ n (ℓ n) (k n) ω I
  have htri := dBL_triangle
    (unifLaw fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I)
    (unifLaw fun I : Fin (k n) → Fin n => circBlockBootProc φ n (ℓ n) (k n) ω I) L
  have hcmp := dBL_unifLaw_weightedBlockBootProc_circBlockBootProc_le hφ hG hn hkn ω
  simp only [mem_ofPred_eq] at hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
  linarith [hcon.1, hcon.2]

/-- With `kₙ = ⌊n/ℓₙ⌋` blocks and `ℓₙ = O(n^γ)`, `γ < 1/2`, the normalization error
`√n (1 − kₙℓₙ/n) = (n mod ℓₙ)/√n` tends to `0`. -/
theorem tendsto_sqrt_mul_one_sub_div_blocks {ℓ : ℕ → ℕ} {γ : ℝ} (hγ : γ < 1 / 2)
    (hℓ : Tendsto ℓ atTop atTop)
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    Tendsto (fun n : ℕ => Real.sqrt n * (1 - ((n / ℓ n * ℓ n : ℕ) : ℝ) / n)) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ γ * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - γ by linarith)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_neg hn'.le,
      ← Real.rpow_add hn']
    ring_nf
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n * ((ℓ n : ℝ) / n)) atTop (𝓝 0) := by
    refine ((hℓγ.mul (Asymptotics.isBigO_refl (fun n : ℕ => (Real.sqrt n)⁻¹)
      atTop)).trans_tendsto hg).congr fun n => ?_
    rw [mul_div_assoc', mul_comm (Real.sqrt n), mul_div_assoc, Real.sqrt_div_self', one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hℓ1 hn
    have hle : ((n / ℓ n * ℓ n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (ℓ n)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    rw [sub_nonneg, div_le_one hn']
    exact hle
  · filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hℓ1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hdm := Nat.div_add_mod n (ℓ n)
    have hmod := Nat.mod_lt n (show 0 < ℓ n by omega)
    have hr : (n : ℝ) - ((n / ℓ n * ℓ n : ℕ) : ℝ) ≤ ℓ n := by
      have e : ((n / ℓ n * ℓ n : ℕ) : ℝ) + ((n % ℓ n : ℕ) : ℝ) = n := by
        exact_mod_cast (by rw [Nat.mul_comm]; exact hdm)
      have : ((n % ℓ n : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast hmod.le
      linarith
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [one_sub_div hn'.ne']
    exact div_le_div_of_nonneg_right hr hn'.le

end Reduction

section Corrected

/-- **BZ16, Theorem 5.4, for stationary `m`-dependent data, class-indexed form** (stated as a
Prop; proved as `mDependentCircBlockBootstrap` in `Literature/DistortionDependentBlockOsc.lean`,
which does not use the sources below). For every probability `μ` on `ℝ^ℕ` under which the
coordinates are strictly stationary and `m`-dependent with marginal `P`, every continuous weight
`φ ≥ 1`, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ φ^p dP < ∞` for some
`p > 2`, and block lengths `ℓₙ` nondecreasing to `∞` with `ℓₙ < n` eventually and
`ℓₙ = O(n^γ)` for some `0 < γ < (p − 2)/(2(p − 1))`: there is a tight Borel probability `L` on
`B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and, with `kₙ = ⌊n/ℓₙ⌋` uniform block start points, BZ16's
class-indexed circular block bootstrap process `V*ₙ = circBlockBootProc` is consistent for `L`
in outer probability for `d_BL`.

Source: Beutner and Zähle (2016), Theorem 5.4, p. 1198 (checked): under (a) `∫ φ^p dF < ∞`,
`p > 2`, (b) strict stationarity and β-mixing with `βᵢ = O(i^{−b})`, `b > p/(p − 2)`, and
(c) `ℓₙ = O(n^γ)`, `γ ∈ (0, (p − 2)/(2(p − 1)))`, with the standing assumptions of Section 5.2,
p. 1197 (checked: `ℓₙ ↗ ∞`, `ℓₙ < n`, `kₙ = ⌊n/ℓₙ⌋`, i.i.d. uniform start points) and the
weight conditions of Section 4, p. 1189 (checked), "(condition (a) and) the second part of
condition (f′)" of Corollary 4.2 hold, i.e. (22), p. 1191 (checked), with limit a centred
Gaussian process. `m`-dependent sequences are β-mixing with `βᵢ = 0` for `i > m`. Reading: as
printed, the conclusion concerns `√n (𝔽*ₙ − 𝔽ₙ)` in `(D_φ, ‖·‖_φ)`, which is false or ill posed
when `ℓₙ ∤ n` (module docstring); the proof on p. 1198 obtains it for the class-indexed process
from Radulovic (1996), Theorem 1, and that form is taken here. Radulovic (1996) and Arcones and
Yu (1994), Theorem 2.1 (used by BZ16 for condition (a)), are not available locally: their
locators, hypotheses and the normalization in Radulovic's theorem are NOT checked. Mode: BZ16's
`d°_BL` uses the open-ball σ-algebra; the Hoffmann-Jørgensen form in `B_m(ℝ)` with the Borel
`d_BL` stated here rests on those unchecked sources (as for `MDependentWeightedFCLT`). -/
def MDependentCircBlockBootstrap : Prop :=
  ∀ (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (m : ℕ) (φ : ℝ → ℝ) (p γ : ℝ) (ℓ : ℕ → ℕ),
    IsStationarySeq μ → IsMDependentSeq μ m → 2 < p → Continuous φ → (∀ t, 1 ≤ φ t) →
    AntitoneOn φ (Iic 0) → MonotoneOn φ (Ici 0) →
    Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0) →
    Monotone ℓ → Tendsto ℓ atTop atTop → (∀ᶠ n in atTop, ℓ n < n) →
    0 < γ → γ < (p - 2) / (2 * (p - 1)) →
    ((fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) →
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
          circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L}) atTop (𝓝 0)

/-- **Corrected BZ16, Theorem 5.4, for stationary `m`-dependent data**: given
`MDependentCircBlockBootstrap` as a hypothesis (it is proved as `mDependentCircBlockBootstrap`;
see also the hypothesis-free `exists_gaussian_weakConv_and_blockBootstrap_of_mDep` in
`Literature/DistortionDependentBlockOsc.lean`) and its hypotheses, the weighted empirical process
converges to a
tight law `L` and the NORMALIZED circular block bootstrap process
`Ẑ*ₙ = φ √n (𝔽̃*ₙ − 𝔽ₙ) = weightedBlockBootProc` (resample distribution function of total mass
one, `kₙ = ⌊n/ℓₙ⌋` blocks) is consistent for the same `L` in outer probability. Proved from the
class-indexed form by `tendsto_measure_dBL_weightedBlockBootProc_of_circBlockBootProc`,
with the envelope `φ ∈ L₁(P)` (from `∫ φ^p dP < ∞`, `φ ≥ 1`). -/
theorem exists_weakConv_and_blockBootstrap_of_mDependent
    (hBZ : MDependentCircBlockBootstrap) (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    {m : ℕ} {φ : ℝ → ℝ} {p γ : ℝ} {ℓ : ℕ → ℕ} (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hp : 2 < p) (hφc : Continuous φ) (hφ1 : ∀ t, 1 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hint : Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0)) (hℓm : Monotone ℓ)
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : ∀ᶠ n in atTop, ℓ n < n) (hγ0 : 0 < γ)
    (hγ : γ < (p - 2) / (2 * (p - 1)))
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
          weightedBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L}) atTop (𝓝 0) := by
  obtain ⟨L, hL, hcpt, hconv, hV⟩ :=
    hBZ μ m φ p γ ℓ hs hm hp hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ
  have hγ2 : γ < 1 / 2 := by
    refine hγ.trans ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hG := abs_weightedIndicator_le (fun t => zero_le_one.trans (hφ1 t)) hanti hmono
  have hGi : Integrable φ (μ.map fun ω => ω 0) := by
    refine hint.mono' hφc.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hφ1 x))]
    exact Real.self_le_rpow_of_one_le (hφ1 x) (by linarith)
  have hkℓ : ∀ᶠ n in atTop, 0 < n / ℓ n * ℓ n := by
    filter_upwards [hℓ.eventually_ge_atTop 1, hℓn] with n h1 h2
    exact Nat.mul_pos (Nat.div_pos h2.le (by omega)) (by omega)
  exact ⟨L, hL, hcpt, hconv, fun ε hε =>
    tendsto_measure_dBL_weightedBlockBootProc_of_circBlockBootProc μ hs.map_eval
      hφc.measurable hG hGi hkℓ (tendsto_sqrt_mul_one_sub_div_blocks hγ2 hℓ hℓγ) hV ε hε⟩

/-- **The block-bootstrap delta method for stationary `m`-dependent data** (BZ16, Corollary 4.2
(i) and (iii), pp. 1190–1191, with Theorem 5.4 in the corrected form
`exists_weakConv_and_blockBootstrap_of_mDependent`). Given `MDependentCircBlockBootstrap` as a
hypothesis (the hypothesis-free version is `QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDep`
in `Literature/DistortionDependentBlockOsc.lean`) and its hypotheses, for every functional `ρ`
quasi-Hadamard
differentiable at `F` (linear derivative `ρ̇`) along `h ↦ h/φ`, tangentially to `B_m(ℝ)`, on a
domain containing every empirical distribution function, there is a tight `L` with
`√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and the normalized circular block bootstrap of `ρ(𝔽ₙ)` is
consistent for `L ∘ ρ̇⁻¹` in outer probability. -/
theorem QuasiHadamardDiff.empiricalCDF_blockBootstrap_of_mDependent
    (hBZ : MDependentCircBlockBootstrap) (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    {m : ℕ} {φ : ℝ → ℝ} {p γ : ℝ} {ℓ : ℕ → ℕ} (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hp : 2 < p) (hφc : Continuous φ) (hφ1 : ∀ t, 1 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hint : Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0)) (hℓm : Monotone ℓ)
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : ∀ᶠ n in atTop, ℓ n < n) (hγ0 : 0 < γ)
    (hγ : γ < (p - 2) / (2 * (p - 1)))
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ)
    {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf (μ.map fun ω => ω 0))
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (ρ (empiricalCDF n ω) - ρ (cdf (μ.map fun ω => ω 0)))) atTop (L.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n => Real.sqrt n *
          (ρ (blockBootEmpiricalCDF n (ℓ n) (n / ℓ n) ω I) - ρ (empiricalCDF n ω)))
          (L.map ρ')}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ := exists_weakConv_and_blockBootstrap_of_mDependent hBZ μ hs
    hm hp hφc hφ1 hanti hmono hint hℓm hℓ hℓn hγ0 hγ hℓγ
  have hG := abs_weightedIndicator_le (fun t => zero_le_one.trans (hφ1 t)) hanti hmono
  have hGi : Integrable φ (μ.map fun ω => ω 0) := by
    refine hint.mono' hφc.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hφ1 x))]
    exact Real.self_le_rpow_of_one_le (hφ1 x) (by linarith)
  have hkℓ : ∀ᶠ n in atTop, 0 < n / ℓ n * ℓ n := by
    filter_upwards [hℓ.eventually_ge_atTop 1, hℓn] with n h1 h2
    exact Nat.mul_pos (Nat.div_pos h2.le (by omega)) (by omega)
  have h := QuasiHadamardDiff.empiricalCDF_blockBootstrap μ _ hφc.measurable
    (fun t => (zero_lt_one.trans_le (hφ1 t)).ne')
    (isPointwiseCentredBounded_weightedIndicatorClass _ hG hGi) hG (ℓ := ℓ)
    (k := fun n => n / ℓ n) (fun n => Nat.div_le_self _ _) hkℓ hρ hV hconv hcpt hboot
  exact ⟨L, hL, h⟩

end Corrected

section MaxPairExample

/-- The distribution function of `max(ξ₀, ξ₁)`, `ξᵢ` i.i.d. uniform on `[0, 1]`, is `t ↦ t²` on
`[0, 1]`. -/
theorem cdf_maxPairLaw_map_zero (x : ℝ) :
    cdf ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) x = uniformCDF x ^ 2 := by
  have hev : Measurable (fun ω : ℕ → ℝ => ω 0) := measurable_pi_apply 0
  have hiI : iIndepFun (fun i (ξ : ℕ → ℝ) => ξ i) (canonLaw unitUniform) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unitUniform) (X := fun _ (x : ℝ) => x)
      fun _ => measurable_id
  have h01 := hiI.indepFun (show (0 : ℕ) ≠ 1 by decide)
  have hU : ∀ i, canonLaw unitUniform ((fun ξ : ℕ → ℝ => ξ i) ⁻¹' Iic x) = unitUniform (Iic x) :=
    fun i => by
      rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, canonLaw,
        Measure.infinitePi_map_eval]
  have hset : maxPairMap ⁻¹' ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Iic x) =
      (fun ξ : ℕ → ℝ => ξ 0) ⁻¹' Iic x ∩ (fun ξ : ℕ → ℝ => ξ 1) ⁻¹' Iic x := by
    ext ξ
    simp [maxPairMap]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hev measurableSet_Iic, maxPairLaw,
    Measure.map_apply measurable_maxPairMap (hev measurableSet_Iic), hset,
    h01.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic, hU 0, hU 1,
    ENNReal.toReal_mul, ← measureReal_def, ← cdf_eq_real, cdf_unitUniform, sq]

/-- `F(x) = 1/2` only at `x = 2^{−1/2}` for the marginal of `max(ξ₀, ξ₁)`. -/
theorem volume_cdf_maxPairLaw_eq_half :
    volume {x | cdf ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) x = 1 / 2} = 0 := by
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  simp only [mem_ofPred_eq, cdf_maxPairLaw_map_zero] at hx hy
  have key : ∀ z, uniformCDF z ^ 2 = 1 / 2 → z = Real.sqrt (1 / 2) := fun z hz => by
    have h0 := uniformCDF_mem z
    have hu : uniformCDF z = Real.sqrt (1 / 2) := by
      rw [← hz, Real.sqrt_sq h0.1]
    have hs0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
    have hs1 : Real.sqrt (1 / 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num
    unfold uniformCDF at hu
    by_cases hz0 : z ≤ 0
    · rw [min_eq_left (hz0.trans zero_le_one), max_eq_left hz0] at hu; linarith
    by_cases hz1 : 1 ≤ z
    · rw [min_eq_right hz1, max_eq_right zero_le_one] at hu; linarith
    push Not at hz0 hz1
    rwa [min_eq_left hz1.le, max_eq_right hz0.le] at hu
  rw [key x hx, key y hy]

private theorem integrable_of_compl_Icc_null' {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) : Integrable f P := by
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) 1 := ae_iff.2 hP
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private theorem integrable_avar_maxPair :
    Integrable fun t => avarDistortion (1 / 2)
      (cdf ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  refine Integrable.mono' ((integrable_indicator_iff (s := Icc (0 : ℝ) 1) measurableSet_Icc).2
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])))
      ((((continuous_id.div_const _).min continuous_const).measurable.comp
        (monotone_cdf _).measurable).sub
        (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, cdf_maxPairLaw_map_zero]
  unfold avarDistortion uniformCDF
  by_cases h0 : t < 0
  · rw [min_eq_left (h0.le.trans zero_le_one), max_eq_left h0.le,
      indicator_of_notMem (show t ∉ Ici (0 : ℝ) from not_le.2 h0),
      indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => not_le.2 h0 h.1)]
    norm_num
  by_cases h1 : 1 < t
  · rw [min_eq_right h1.le, max_eq_right zero_le_one,
      indicator_of_mem (show t ∈ Ici (0 : ℝ) from (zero_le_one.trans h1.le)),
      indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => not_le.2 h1 h.2)]
    norm_num
  push Not at h0 h1
  rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩),
    indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
  have hm : min ((max 0 (min t 1)) ^ 2 / (1 / 2)) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

/-- The block length `ℓₙ = ⌊n^{1/8}⌋` of the `m`-dependent example. -/
noncomputable def eighthRootBlockLength (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 8 : ℝ)⌋₊

/-- `ℓₙ = ⌊n^{1/8}⌋` is nondecreasing, tends to infinity, is below `n` for `n ≥ 2`, and is
`O(n^{1/8})`. -/
theorem eighthRootBlockLength_props :
    Monotone eighthRootBlockLength ∧ Tendsto eighthRootBlockLength atTop atTop ∧
      (∀ᶠ n in atTop, eighthRootBlockLength n < n) ∧
      (fun n => (eighthRootBlockLength n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (1 / 8 : ℝ) := by
  refine ⟨fun a b hab => Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg a)
      (by exact_mod_cast hab) (by norm_num)),
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop), ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    rw [eighthRootBlockLength, Nat.floor_lt (by positivity)]
    calc (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num)
      _ = n := Real.rpow_one _
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
    exact Nat.floor_le (by positivity)

/-- **Non-vacuity of the block bootstrap for genuinely dependent data**: given
`MDependentCircBlockBootstrap` (the hypothesis-free version is
`avar_empiricalCDF_blockBootstrap_maxPair_of_mDep`), for the stationary `1`-dependent (not
independent) sequence
`Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` i.i.d. uniform on `[0, 1]` (marginal `F(t) = t²` on `[0, 1]`), the
weight `φ(t) = (1 + |t|)²` (`p = 3`), block length `ℓₙ = ⌊n^{1/8}⌋` with `kₙ = ⌊n/ℓₙ⌋` blocks
(`γ = 1/8 < 1/4 = (p − 2)/(2(p − 1))`) and `AVaR_{1/2}`: every other hypothesis of
`distortionOfCDF_empiricalCDF_blockBootstrap` is verified, so
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ L ∘ ρ̇⁻¹` and its normalized circular block bootstrap is
consistent in outer probability, with `ρ̇(h) = ∫ 2 · 1_{F(x) < 1/2} h(x)/φ(x) dx`. -/
theorem avar_empiricalCDF_blockBootstrap_maxPair (hBZ : MDependentCircBlockBootstrap) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2))
            (cdf ((maxPairLaw unitUniform).map fun ω => ω 0)))) atTop
        (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
          then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (blockBootEmpiricalCDF n
            (eighthRootBlockLength n) (n / eighthRootBlockLength n) ω I) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
            then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))})
        atTop (𝓝 0) := by
  have hP := maxPairLaw_map_zero_compl_Icc
  have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hℓm, hℓ, hℓn, hℓγ⟩ := eighthRootBlockLength_props
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, (1 + |x|) ^ 2 ≤ 4 := fun x hx => by
    rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
  have hint : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ (3 : ℝ))
      ((maxPairLaw unitUniform).map fun ω => ω 0) :=
    integrable_of_compl_Icc_null' hP (hφc.measurable.pow_const _) (C := 4 ^ (3 : ℝ))
      fun x hx => by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_rpow (by positivity) (hbd x hx) (by norm_num)
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ := exists_weakConv_and_blockBootstrap_of_mDependent hBZ
    (maxPairLaw unitUniform) (m := 1) (p := 3) (γ := 1 / 8) (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) (by norm_num) hφc
    (fun t => one_le_pow₀ (by linarith [abs_nonneg t])) hanti hmono hint hℓm hℓ hℓn
    (by norm_num) (by norm_num) hℓγ
  have hφi : Integrable (fun x : ℝ => (1 + |x|) ^ 2)
      ((maxPairLaw unitUniform).map fun ω => ω 0) :=
    integrable_of_compl_Icc_null' hP hφc.measurable (C := 4) fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact hbd x hx
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hB := isPointwiseCentredBounded_weightedIndicatorClass _ hG hφi
  have hkℓ : ∀ᶠ n in atTop, 0 < n / eighthRootBlockLength n * eighthRootBlockLength n := by
    filter_upwards [hℓ.eventually_ge_atTop 1, hℓn] with n h1 h2
    exact Nat.mul_pos (Nat.div_pos h2.le (by omega)) (by omega)
  exact ⟨L, hL, distortionOfCDF_empiricalCDF_blockBootstrap (maxPairLaw unitUniform) _
    hφc.measurable hpos hB hG (ℓ := eighthRootBlockLength)
    (k := fun n => n / eighthRootBlockLength n) (fun n => Nat.div_le_self _ _) hkℓ
    (lipschitzWith_avarDistortion (by norm_num : (0 : ℝ) < 1 / 2)) hw integrable_avar_maxPair
    ((measure_eq_zero_iff_ae_notMem.1 volume_cdf_maxPairLaw_eq_half).mono fun _ hx =>
      hasDerivAt_avarDistortion (by norm_num) hx) hconv hcpt hboot⟩

end MaxPairExample

end EmpiricalProcess
