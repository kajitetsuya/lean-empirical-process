/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Distortion.DependentBlockOsc

/-!
# The blockwise bootstrap centered at its bootstrap mean, for `m`-dependent data

Beutner and Zähle (2018), "Bootstrapping Average Value at Risk of single and collective risks",
Risks 6, 96, Section 2.2, pp. 4–5, bootstrap the Average Value at Risk of a strictly stationary
β-mixing sequence `X₀, X₁, …` with marginal distribution function `F` by the blockwise (moving
block) bootstrap. For a block length `ℓ = ℓₙ < n` let `kₙ = ⌈n/ℓₙ⌉` and draw block start points
`I₁, …, I_{kₙ}` independently and uniformly from `{0, …, n − ℓ}` (indices from `0`); the resample
consists of the blocks `X_{Iⱼ}, …, X_{Iⱼ+ℓ−1}` for `j < kₙ` and the first `n − (kₙ − 1)ℓ`
values of the last block, `n` values in all ((8), p. 4). Its empirical distribution function is
`𝔽*ₙ` (`movBlockEmpiricalCDF`). The bootstrap is centered at `Ĉₙ = E′[𝔽*ₙ]` (p. 5,
`movBlockCentreCDF`), not at the empirical distribution function `𝔽ₙ`: the observations near the
ends of the sample are under-represented in the blocks, with the weights `wₙᵢ` of (9), p. 5.
`avg_movBlockEmpiricalCDF` proves that `Ĉₙ` is the bootstrap mean of `𝔽*ₙ` for every `ℓₙ ≤ n`.
Reading note on (9): its five index ranges are disjoint, and the formula agrees with `E′[Wₙᵢ]`,
only when `2ℓₙ ≤ n` (which holds eventually under A3); for `ℓₙ > n/2` the ranges overlap. The
definition `Ĉₙ = E′[𝔽*ₙ]` is used here, not the case formula.

## Main results

* `dBL_unifLaw_movBlockBootProc_circBlockBootProc_le`: a deterministic bound on the bounded
  Lipschitz distance between the bootstrap laws of the weighted blockwise process
  `φ √n (𝔽*ₙ − Ĉₙ)` and of the class-indexed circular block bootstrap process, by coupling the
  block start points. In expectation the bound is `O(ℓₙ/√n)`.
* `tendsto_measure_dBL_movBlockBootProc_of_mDep`: for the law of a strictly stationary
  `m`-dependent sequence, a continuous weight `φ ≥ 0` (nonincreasing on `(−∞, 0]`,
  nondecreasing on `[0, ∞)`) with `∫ φ² dF < ∞`, `ℓₙ → ∞` and `ℓₙ²/n → 0`, the blockwise process
  is consistent in outer probability for the tight limit `L` of `φ √n (𝔽ₙ − F)`.
* `weakConv_weightedEmpProc_add_movBlockCentreProc`: `φ √n (Ĉₙ − F) ⇝ L` as well.
* `exists_gaussian_weakConv_and_movBlockBootstrap_of_mDep`: the above with `L` identified as a
  centered Gaussian law with the long-run covariance kernel.
* `QuasiHadamardDiff.empiricalCDF_movBlockBootstrap_of_mDep`: the blockwise-bootstrap delta
  method `√n (ρ(𝔽*ₙ) − ρ(Ĉₙ))` for quasi-Hadamard differentiable `ρ`; and
  `avar_movBlockBootstrap_maxPair_of_mDep`, the case of `AVaR_{1/2}` for the `1`-dependent moving
  maxima of i.i.d. uniform variables with `φ(t) = (1 + |t|)²` and `ℓₙ = ⌊n^{1/8}⌋`, with no
  hypothesis left to verify.

## Deviations from the source

* Mode of consistency: in outer probability, not almost surely. Beutner and Zähle (2018),
  Theorem 3, (11), p. 5, and Example A2 with Theorem A5, pp. 25–26, claim almost sure
  consistency; their proof rests on results of Bühlmann (1995) and Rio (1995) on the
  blockwise bootstrap empirical process, which are not formalized here.
* Dependence: stationary `m`-dependent sequences (β-mixing with `βᵢ = 0` for `i > m`) instead of
  geometrically β-mixing sequences (A2, p. 4).
* Moment and block conditions: `∫ φ² dF < ∞` instead of `∫ φ^p dF < ∞` with `p > 4` (A1), and
  `ℓₙ → ∞`, `ℓₙ²/n → 0` instead of `ℓₙ = O(n^γ)`, `γ < 1/2` (A3); A3 together with `ℓₙ → ∞`
  implies these. The delta method assumes `ℓₙ ≤ n` for every `n`, which is part of BZ18's
  standing condition `ℓₙ < n` (Section 2.2, p. 4), not a deviation.
* The weight `φ` and the functional: any quasi-Hadamard differentiable `ρ` (linear derivative)
  along `h ↦ h/φ`, with Average Value at Risk as the worked example.

## Not formalized

Almost sure consistency (Beutner and Zähle (2018), (11); Beutner and Zähle (2016), Corollary 4.2,
condition (f), p. 1191), and β-mixing sequences that are not `m`-dependent.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section UniformCounting

/-- Summing along a map whose fibres all have `d` elements. -/
private theorem sum_comp_of_card_fiber {W V M : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (π : W → V) {d : ℕ} (hfib : ∀ v, Fintype.card {w // π w = v} = d)
    (h : V → M) : ∑ w, h (π w) = d • ∑ v, h v := by
  rw [← Fintype.sum_fiberwise' π h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, Finset.card_univ, hfib]

/-- A uniform law is unchanged by composing with a map whose fibres all have `d > 0` elements. -/
private theorem unifLaw_comp_of_card_fiber {W V B : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] [MeasurableSpace B] (π : W → V) {d : ℕ} (hd : d ≠ 0)
    (hfib : ∀ v, Fintype.card {w // π w = v} = d) (f : V → B) :
    unifLaw (fun w => f (π w)) = unifLaw f := by
  have hcard : Fintype.card W = d * Fintype.card V := by
    have := sum_comp_of_card_fiber π hfib (fun _ => (1 : ℕ))
    simpa [Finset.card_univ] using this
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  unfold unifLaw
  rw [sum_comp_of_card_fiber π hfib (fun v => Measure.dirac (f v)), hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hd') (Or.inl (ENNReal.natCast_ne_top d)), ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hd' (ENNReal.natCast_ne_top d), one_mul]

/-- Fibres of a coordinatewise map `w ↦ (c (w j))_j` on `Fin k → A`. -/
private theorem card_fiber_pi {k : ℕ} {A B : Type*} [Fintype A] [DecidableEq B] (c : A → B)
    {d : ℕ} (hfib : ∀ b, Fintype.card {a // c a = b} = d) (I : Fin k → B) :
    Fintype.card {w : Fin k → A // (fun j => c (w j)) = I} = d ^ k := by
  have e : {w : Fin k → A // (fun j => c (w j)) = I} ≃ ∀ j, {a : A // c a = I j} :=
    (Equiv.subtypeEquivRight fun w => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun j a => c a = I j))
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [hfib]

/-- Fibres of the restriction `(Fin k → X) → (Fin k' → X)` to the first `k'` coordinates. -/
private theorem card_fiber_restrict {k k' : ℕ} (h : k' ≤ k) {X : Type*} [Fintype X]
    [DecidableEq X] (I : Fin k' → X) :
    Fintype.card {J : Fin k → X // (fun j => J (Fin.castLE h j)) = I} =
      ∏ i : Fin k, if (i : ℕ) < k' then 1 else Fintype.card X := by
  have e : {J : Fin k → X // (fun j => J (Fin.castLE h j)) = I} ≃
      ∀ i : Fin k, {x : X // ∀ hi : (i : ℕ) < k', x = I ⟨i, hi⟩} := by
    refine (Equiv.subtypeEquivRight fun J => ?_).trans
      (Equiv.subtypePiEquivPi (p := fun (i : Fin k) x => ∀ hi : (i : ℕ) < k', x = I ⟨i, hi⟩))
    constructor
    · rintro hJ i hi
      have := congrFun hJ ⟨i, hi⟩
      rwa [show Fin.castLE h ⟨i, hi⟩ = i from Fin.ext rfl] at this
    · intro hJ
      funext j
      exact hJ (Fin.castLE h j) j.2
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨I ⟨i, hi⟩, fun _ => rfl⟩, fun y => Subtype.ext (y.2 hi)⟩
  · exact Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, fun h' => absurd h' hi⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- Averaging a function of one coordinate of a uniform `w : Fin k → A`. -/
private theorem card_mul_sum_comp_eval {k : ℕ} {A : Type*} [Fintype A] (j : Fin k)
    (u : A → ℝ) :
    (Fintype.card A : ℝ) * ∑ w : Fin k → A, u (w j) =
      (Fintype.card (Fin k → A) : ℝ) * ∑ a, u a := by
  classical
  set e := Equiv.funSplitAt j A
  have h1 : ∑ w : Fin k → A, u (w j) = ∑ p : A × ({i // i ≠ j} → A), u p.1 :=
    Equiv.sum_comp e (fun p => u p.1)
  have h2 : Fintype.card (Fin k → A) = Fintype.card A * Fintype.card ({i // i ≠ j} → A) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [h1, Fintype.sum_prod_type, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  ring

end UniformCounting

section Definitions

/-- **The blockwise (moving block) resample of Beutner and Zähle (2018)**, Section 2.2, (8),
p. 4, with indices from `0`: for block start points `I : Fin k → Fin (n + 1 − ℓ)` the resampled
value number `q < n` is `ω_{I_j + r}` with `j = ⌊q/ℓ⌋`, `r = q mod ℓ`. With `k = ⌈n/ℓ⌉` these
are the first `k − 1` blocks of length `ℓ` followed by the first `n − (k − 1)ℓ` values of the
last block; every block lies inside the sample `ω₀, …, ω_{n−1}`. Padded with `0` when
`⌊q/ℓ⌋ ≥ k` (not used for `q < n ≤ kℓ`). -/
noncomputable def movBlockSample (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ))
    (q : ℕ) : ℝ :=
  if h : q / ℓ < k then ω ((I ⟨q / ℓ, h⟩ : ℕ) + q % ℓ) else 0

/-- **The blockwise bootstrap distribution function** `𝔽*ₙ = n⁻¹ Σᵢ Wₙᵢ 1_{[Xᵢ, ∞)}` of
Beutner and Zähle (2018), (8), p. 4: the empirical distribution function of the `n` resampled
values (a probability distribution function). -/
noncomputable def movBlockEmpiricalCDF (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ)) :
    ℝ → ℝ :=
  empiricalCDF n (movBlockSample n ℓ k ω I)

/-- The values `ω_{a + (q mod ℓ)}`, `q < n`, `a < n + 1 − ℓ`, listed as `m = q (n + 1 − ℓ) + a`. -/
noncomputable def movBlockCentreSample (n ℓ : ℕ) (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  ω (m % (n + 1 - ℓ) + m / (n + 1 - ℓ) % ℓ)

/-- **The centring `Ĉₙ = E′[𝔽*ₙ]` of Beutner and Zähle (2018)**, p. 5:
`Ĉₙ(t) = n⁻¹ Σ_{q<n} (n + 1 − ℓ)⁻¹ Σ_{a < n + 1 − ℓ} 1{ω_{a + (q mod ℓ)} ≤ t}`, written as the
empirical distribution function of the `n (n + 1 − ℓ)` values `movBlockCentreSample`
(`avg_movBlockEmpiricalCDF`: it is the bootstrap mean of `𝔽*ₙ`). -/
noncomputable def movBlockCentreCDF (n ℓ : ℕ) (ω : ℕ → ℝ) : ℝ → ℝ :=
  empiricalCDF (n * (n + 1 - ℓ)) (movBlockCentreSample n ℓ ω)

/-- The weighted blockwise bootstrap process `t ↦ φ(t) √n (𝔽*ₙ(t) − Ĉₙ(t))` as a function. -/
noncomputable def movBlockBootProcFun (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin (n + 1 - ℓ)) (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (movBlockEmpiricalCDF n ℓ k ω I t - movBlockCentreCDF n ℓ ω t))

open Classical in
/-- **The weighted blockwise bootstrap process** `φ √n (𝔽*ₙ − Ĉₙ)` as an element of `B_m(ℝ)`
(when bounded and measurable, `boundedMeasurableEval_movBlockBootProc`; `0` otherwise, the
library's encoding). -/
noncomputable def movBlockBootProc (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin (n + 1 - ℓ)) : BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (movBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) then
    ⟨_, h⟩ else 0

/-- The weighted centring difference `t ↦ φ(t) √n (Ĉₙ(t) − 𝔽ₙ(t))` as a function. -/
noncomputable def movBlockCentreProcFun (φ : ℝ → ℝ) (n ℓ : ℕ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (movBlockCentreCDF n ℓ ω t - empiricalCDF n ω t))

open Classical in
/-- The weighted centring difference `φ √n (Ĉₙ − 𝔽ₙ)` as an element of `B_m(ℝ)`. -/
noncomputable def movBlockCentreProc (φ : ℝ → ℝ) (n ℓ : ℕ) (ω : ℕ → ℝ) :
    BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (movBlockCentreProcFun φ n ℓ ω)) : ℝ → ℝ) then
    ⟨_, h⟩ else 0

end Definitions

section Representation

/-- The double-sum form of a sum over the centring values. -/
theorem sum_movBlockCentreSample {n ℓ : ℕ} (hN : 0 < n + 1 - ℓ) (g : ℝ → ℝ) (ω : ℕ → ℝ) :
    ∑ m : Fin (n * (n + 1 - ℓ)), g (movBlockCentreSample n ℓ ω m) =
      ∑ q : Fin n, ∑ a : Fin (n + 1 - ℓ), g (ω (a + q % ℓ)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [finProdFinEquiv_apply_val, movBlockCentreSample]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2, Nat.add_mul_div_left _ _ hN,
    Nat.div_eq_of_lt a.2, zero_add]

/-- The resampled value number `q < n ≤ kℓ` lies in block `⌊q/ℓ⌋ < k`. -/
theorem movBlockSample_of_lt {n ℓ k : ℕ} (hk : n ≤ k * ℓ) (ω : ℕ → ℝ)
    (I : Fin k → Fin (n + 1 - ℓ)) {q : ℕ} (hq : q < n) :
    movBlockSample n ℓ k ω I q =
      ω ((I ⟨q / ℓ, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩ : ℕ) + q % ℓ) := by
  have hj : q / ℓ < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp only [movBlockSample, hj, ↓reduceDIte]

/-- **`Ĉₙ = E′[𝔽*ₙ]`** (Beutner and Zähle (2018), p. 5): for `n ≤ kℓ` and `ℓ ≤ n`, the average
of the blockwise bootstrap distribution function over the uniformly drawn block start points is
`Ĉₙ`. -/
theorem avg_movBlockEmpiricalCDF {n ℓ k : ℕ} (hN : 0 < n + 1 - ℓ) (hk : n ≤ k * ℓ)
    (ω : ℕ → ℝ) (t : ℝ) :
    (Fintype.card (Fin k → Fin (n + 1 - ℓ)) : ℝ)⁻¹ *
        ∑ I : Fin k → Fin (n + 1 - ℓ), movBlockEmpiricalCDF n ℓ k ω I t =
      movBlockCentreCDF n ℓ ω t := by
  set N := n + 1 - ℓ
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : (Fintype.card (Fin k → Fin N) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Fin k → Fin N) := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hN⟩⟩
    exact_mod_cast this.ne'
  set u : ℕ → ℝ → ℝ := fun _ x => (Iic t).indicator (fun _ => (1 : ℝ)) x
  have hq : ∀ q : Fin n, ∑ I : Fin k → Fin N, u 0 (movBlockSample n ℓ k ω I q) =
      (Fintype.card (Fin k → Fin N) : ℝ) * (N : ℝ)⁻¹ * ∑ a : Fin N, u 0 (ω (a + q % ℓ)) := by
    intro q
    have hj : (q : ℕ) / ℓ < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    simp only [movBlockSample_of_lt hk ω _ q.2]
    have := card_mul_sum_comp_eval (A := Fin N) ⟨q / ℓ, hj⟩
      (fun a => u 0 (ω ((a : ℕ) + q % ℓ)))
    rw [Fintype.card_fin] at this
    field_simp
    linarith [this]
  have hsw : ∑ I : Fin k → Fin N, ((n : ℝ)⁻¹ * ∑ q : Fin n, u 0 (movBlockSample n ℓ k ω I q)) =
      (n : ℝ)⁻¹ * ∑ q : Fin n, ∑ I : Fin k → Fin N, u 0 (movBlockSample n ℓ k ω I q) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hR := sum_movBlockCentreSample hN (u 0) ω
  unfold movBlockCentreCDF movBlockEmpiricalCDF empiricalCDF
  change (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ I : Fin k → Fin N,
      ((n : ℝ)⁻¹ * ∑ q : Fin n, u 0 (movBlockSample n ℓ k ω I q)) =
    ((n * N : ℕ) : ℝ)⁻¹ * ∑ m : Fin (n * N), u 0 (movBlockCentreSample n ℓ ω m)
  rw [hsw, hR, Finset.sum_congr rfl fun q _ => hq q, ← Finset.mul_sum, Nat.cast_mul]
  field_simp
  rfl

/-- `φ(t) (𝔽_p(t) − 1_{0 ≤ t}) = p⁻¹ Σ_{i < p} f_t(aᵢ)`. -/
private theorem mul_empiricalCDF_sub_indicator' (φ : ℝ → ℝ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℝ)
    (t : ℝ) :
    φ t * (empiricalCDF p a t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      (p : ℝ)⁻¹ * ∑ i : Fin p, weightedIndicator φ t (a i) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [empiricalCDF, weightedIndicator, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `φ(t) (Ĉₙ(t) − 1_{0 ≤ t})` as a double average of `f_t`. -/
private theorem mul_movBlockCentreCDF_sub_indicator (φ : ℝ → ℝ) {n ℓ : ℕ} (hn : 0 < n)
    (hN : 0 < n + 1 - ℓ) (ω : ℕ → ℝ) (t : ℝ) :
    φ t * (movBlockCentreCDF n ℓ ω t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      (n : ℝ)⁻¹ * ∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ *
        ∑ a : Fin (n + 1 - ℓ), weightedIndicator φ t (ω (a + q % ℓ)) := by
  rw [movBlockCentreCDF, mul_empiricalCDF_sub_indicator' φ (Nat.mul_pos hn hN),
    sum_movBlockCentreSample hN, Nat.cast_mul, mul_inv, ← Finset.mul_sum, mul_assoc]

/-- The blockwise bootstrap process in sum form:
`φ(t) √n (𝔽*ₙ(t) − Ĉₙ(t)) = √n n⁻¹ (Σ_{q<n} f_t(X*_q) − Σ_{q<n} (n+1−ℓ)⁻¹ Σ_a f_t(X_{a + q mod ℓ}))`
(both distribution functions have total mass one, so the centring `1_{0 ≤ t}` of `f_t` cancels). -/
theorem movBlockBootProcFun_eq (φ : ℝ → ℝ) {n ℓ k : ℕ} (hn : 0 < n) (hN : 0 < n + 1 - ℓ)
    (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ)) (t : ℝ) :
    movBlockBootProcFun φ n ℓ k ω I t = Real.sqrt n * (n : ℝ)⁻¹ *
      (∑ q : Fin n, weightedIndicator φ t (movBlockSample n ℓ k ω I q) -
        ∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ *
          ∑ a : Fin (n + 1 - ℓ), weightedIndicator φ t (ω (a + q % ℓ))) := by
  have h1 := mul_empiricalCDF_sub_indicator' φ hn (movBlockSample n ℓ k ω I) t
  have h2 := mul_movBlockCentreCDF_sub_indicator φ hn hN ω t
  rw [movBlockBootProcFun, movBlockEmpiricalCDF]
  linear_combination (Real.sqrt n) * h1 - (Real.sqrt n) * h2

/-- The centring difference in sum form: `φ(t) √n (Ĉₙ(t) − 𝔽ₙ(t))` equals
`√n n⁻¹ (Σ_{q<n} (n+1−ℓ)⁻¹ Σ_a f_t(X_{a + q mod ℓ}) − Σ_{i<n} f_t(Xᵢ))`. -/
theorem movBlockCentreProcFun_eq (φ : ℝ → ℝ) {n ℓ : ℕ} (hn : 0 < n) (hN : 0 < n + 1 - ℓ)
    (ω : ℕ → ℝ) (t : ℝ) :
    movBlockCentreProcFun φ n ℓ ω t = Real.sqrt n * (n : ℝ)⁻¹ *
      (∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ *
          ∑ a : Fin (n + 1 - ℓ), weightedIndicator φ t (ω (a + q % ℓ)) -
        ∑ i : Fin n, weightedIndicator φ t (ω i)) := by
  have h1 := mul_empiricalCDF_sub_indicator' φ hn ω t
  have h2 := mul_movBlockCentreCDF_sub_indicator φ hn hN ω t
  rw [movBlockCentreProcFun]
  linear_combination (Real.sqrt n) * h2 - (Real.sqrt n) * h1

end Representation

section Evaluation

variable {φ G : ℝ → ℝ}

/-- For measurable `φ` and an envelope `G` of the weighted class, the blockwise bootstrap process
has the values `φ(t) √n (𝔽*ₙ(t) − Ĉₙ(t))` (`n > 0`, `ℓ ≤ n`). -/
theorem boundedMeasurableEval_movBlockBootProc (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n)
    (hN : 0 < n + 1 - ℓ) (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ)) (t : ℝ) :
    boundedMeasurableEval ℝ (movBlockBootProc φ n ℓ k ω I) t =
      movBlockBootProcFun φ n ℓ k ω I t := by
  set M := Real.sqrt n * (n : ℝ)⁻¹ * (∑ q : Fin n, G (movBlockSample n ℓ k ω I q) +
      ∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ * ∑ a : Fin (n + 1 - ℓ), G (ω (a + q % ℓ)))
  have hbd : ∀ s, |movBlockBootProcFun φ n ℓ k ω I s| ≤ M := fun s => by
    rw [movBlockBootProcFun_eq φ hn hN, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hG s _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => hG s _)) (by positivity)
  have hfun : (⇑(linfOfFun (movBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) =
      movBlockBootProcFun φ n ℓ k ω I := funext fun s => linfOfFun_apply hbd s
  have hm : Measurable (⇑(linfOfFun (movBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) := by
    rw [hfun]
    exact hφ.mul (measurable_const.mul ((measurable_empiricalCDF _ _).sub
      (measurable_empiricalCDF _ _)))
  unfold movBlockBootProc
  simp only [hm, ↓reduceDIte]
  rw [boundedMeasurableEval_apply]
  exact congrFun hfun t

/-- For measurable `φ` and an envelope `G` of the weighted class, the centring difference has
the values `φ(t) √n (Ĉₙ(t) − 𝔽ₙ(t))` (`n > 0`, `ℓ ≤ n`). -/
theorem boundedMeasurableEval_movBlockCentreProc (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ : ℕ} (hn : 0 < n)
    (hN : 0 < n + 1 - ℓ) (ω : ℕ → ℝ) (t : ℝ) :
    boundedMeasurableEval ℝ (movBlockCentreProc φ n ℓ ω) t = movBlockCentreProcFun φ n ℓ ω t := by
  set M := Real.sqrt n * (n : ℝ)⁻¹ * (∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ *
      ∑ a : Fin (n + 1 - ℓ), G (ω (a + q % ℓ)) + ∑ i : Fin n, G (ω i))
  have hbd : ∀ s, |movBlockCentreProcFun φ n ℓ ω s| ≤ M := fun s => by
    rw [movBlockCentreProcFun_eq φ hn hN, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => hG s _)) (by positivity)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hG s _)
  have hfun : (⇑(linfOfFun (movBlockCentreProcFun φ n ℓ ω)) : ℝ → ℝ) =
      movBlockCentreProcFun φ n ℓ ω := funext fun s => linfOfFun_apply hbd s
  have hm : Measurable (⇑(linfOfFun (movBlockCentreProcFun φ n ℓ ω)) : ℝ → ℝ) := by
    rw [hfun]
    exact hφ.mul (measurable_const.mul ((measurable_empiricalCDF _ _).sub
      (measurable_empiricalCDF _ _)))
  unfold movBlockCentreProc
  simp only [hm, ↓reduceDIte]
  rw [boundedMeasurableEval_apply]
  exact congrFun hfun t

/-- `√n (𝔽*ₙ − Ĉₙ) = w Ẑ*ₙ` with `w = 1/φ`, for a measurable weight without zeros. -/
theorem weightedEmbedOf_movBlockBootProc (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n)
    (hN : 0 < n + 1 - ℓ) (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ)) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ) (movBlockBootProc φ n ℓ k ω I) =
      Real.sqrt n • (movBlockEmpiricalCDF n ℓ k ω I - movBlockCentreCDF n ℓ ω) := by
  funext t
  rw [weightedEmbedOf_apply, boundedMeasurableEval_movBlockBootProc hφ hG hn hN,
    movBlockBootProcFun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (hφ0 t), one_mul]

/-- `√n (Ĉₙ − 𝔽ₙ) = w Dₙ` with `w = 1/φ`, for a measurable weight without zeros. -/
theorem weightedEmbedOf_movBlockCentreProc (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ : ℕ} (hn : 0 < n)
    (hN : 0 < n + 1 - ℓ) (ω : ℕ → ℝ) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ) (movBlockCentreProc φ n ℓ ω) =
      Real.sqrt n • (movBlockCentreCDF n ℓ ω - empiricalCDF n ω) := by
  funext t
  rw [weightedEmbedOf_apply, boundedMeasurableEval_movBlockCentreProc hφ hG hn hN,
    movBlockCentreProcFun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (hφ0 t), one_mul]

/-- A sup-norm bound in `B_m(ℝ)` from pointwise bounds. -/
private theorem dist_le_of_forall_abs_eval_sub_le {x y : BoundedMeasurable ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ t, |boundedMeasurableEval ℝ x t - boundedMeasurableEval ℝ y t| ≤ c) :
    dist x y ≤ c := by
  rw [dist_eq_norm]
  change ‖((x - y : BoundedMeasurable ℝ) : LInf ℝ)‖ ≤ c
  rw [Submodule.coe_sub]
  refine lp.norm_le_of_forall_le hc fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, ← boundedMeasurableEval_apply,
    ← boundedMeasurableEval_apply, Real.norm_eq_abs]
  exact h t

end Evaluation

section Counting

/-- `Σ_{b < N} g(b + r) ≤ Σ_{i < n} g(i)` for `g ≥ 0` and `r + N ≤ n`. -/
private theorem sum_fin_add_le_sum_range {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {N r n : ℕ}
    (h : r + N ≤ n) : ∑ b : Fin N, g (b + r) ≤ ∑ i ∈ Finset.range n, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun b => g (b + r)) N]
  have e : ∑ b ∈ Finset.range N, g (b + r) = ∑ i ∈ Finset.Ico r (r + N), g i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun b _ => by rw [Nat.add_comm]
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
    fun i _ _ => hg i

/-- The decomposition `Σ_{b < N} g(b + r) = Σ_{i<n} g(i) − Σ_{i<r} g(i) − Σ_{r+N ≤ i < n} g(i)`. -/
private theorem sum_fin_add_eq {g : ℕ → ℝ} {N r n : ℕ} (h : r + N ≤ n) :
    ∑ b : Fin N, g (b + r) = ∑ i ∈ Finset.range n, g i - ∑ i ∈ Finset.range r, g i -
      ∑ i ∈ Finset.Ico (r + N) n, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun b => g (b + r)) N]
  have e : ∑ b ∈ Finset.range N, g (b + r) = ∑ i ∈ Finset.Ico r (r + N), g i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun b _ => by rw [Nat.add_comm]
  rw [e, ← Finset.sum_range_add_sum_Ico g (show r ≤ n by omega),
    ← Finset.sum_Ico_consecutive g (show r ≤ r + N by omega) h]
  ring

/-- The wrapped block positions `(a + r) mod n`, `N ≤ a < n`, lie in the two edges
`{0, …, ℓ − 1}` and `{N, …, n − 1}` of the sample (`N + ℓ = n + 1`, `r < ℓ`). -/
private theorem sum_Ico_mod_le {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {n N ℓ r : ℕ}
    (hNℓ : N + ℓ = n + 1) (hN : 0 < N) (hr : r < ℓ) :
    ∑ a ∈ Finset.Ico N n, g ((a + r) % n) ≤
      ∑ i ∈ Finset.range ℓ, g i + ∑ i ∈ Finset.Ico N n, g i := by
  have h1 : N ≤ n - r := by omega
  have h2 : n - r ≤ n := Nat.sub_le n r
  rw [← Finset.sum_Ico_consecutive _ h1 h2, add_comm]
  refine add_le_add ?_ ?_
  · have e : ∑ a ∈ Finset.Ico (n - r) n, g ((a + r) % n) = ∑ i ∈ Finset.range r, g i := by
      rw [Finset.sum_Ico_eq_sum_range, show n - (n - r) = r by omega]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      congr 1
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr.le)
      fun i _ _ => hg i
  · have e : ∑ a ∈ Finset.Ico N (n - r), g ((a + r) % n) =
        ∑ i ∈ Finset.Ico (N + r) n, g i := by
      rw [show ∑ a ∈ Finset.Ico N (n - r), g ((a + r) % n) =
          ∑ a ∈ Finset.Ico N (n - r), g (a + r) from Finset.sum_congr rfl fun a ha => by
            rw [Nat.mod_eq_of_lt (by simp only [Finset.mem_Ico] at ha; omega)],
        Finset.sum_Ico_add', show n - r + r = n by omega]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega) fun i _ _ => hg i

/-- A sum over `a < n` restricted to `a ≥ N` is a sum over `Ico N n`. -/
private theorem sum_fin_ite_le_eq {n N : ℕ} (hN : N ≤ n) (h : ℕ → ℝ) :
    ∑ a : Fin n, (if N ≤ (a : ℕ) then h a else 0) = ∑ a ∈ Finset.Ico N n, h a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if N ≤ a then h a else 0) n,
    ← Finset.sum_range_add_sum_Ico _ hN,
    Finset.sum_eq_zero fun a ha => by
      simp only [Finset.mem_range] at ha
      simp only [show ¬ N ≤ a by omega, ↓reduceIte],
    zero_add]
  exact Finset.sum_congr rfl fun a ha => by simp only [(Finset.mem_Ico.1 ha).1, ↓reduceIte]

/-- **The centring error**: for `|f| ≤ G`, `1 ≤ ℓ ≤ n` and `N = n + 1 − ℓ`,
`|Σ_{q<n} N⁻¹ Σ_{a<N} f(X_{a + q mod ℓ}) − Σ_{i<n} f(Xᵢ)| ≤ (ℓ/N) S + (n/N) E` with
`S = Σ_{i<n} G(Xᵢ)` and the edge sum `E = Σ_{i<ℓ} G(Xᵢ) + Σ_{N ≤ i < n} G(Xᵢ)`. -/
private theorem abs_sum_centre_sub_le {f G : ℝ → ℝ} (hfG : ∀ x, |f x| ≤ G x) {n ℓ : ℕ}
    (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) (ω : ℕ → ℝ) :
    |∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ * ∑ a : Fin (n + 1 - ℓ), f (ω (a + q % ℓ)) -
        ∑ i : Fin n, f (ω i)| ≤
      (ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i) +
        (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * (∑ i ∈ Finset.range ℓ, G (ω i) +
          ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i)) := by
  set N := n + 1 - ℓ with hNdef
  have hN : 0 < N := by omega
  have hn : 0 < n := by omega
  have hNn : N ≤ n := by omega
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hfG x)
  set S := ∑ i ∈ Finset.range n, G (ω i)
  set E := ∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico N n, G (ω i)
  set T := ∑ i ∈ Finset.range n, f (ω i)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNnr : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hNval : (N : ℝ) = n + 1 - ℓ := by rw [hNdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hT : |T| ≤ S := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hfG _)
  have hper : ∀ q : Fin n, |(N : ℝ)⁻¹ * ∑ a : Fin N, f (ω (a + q % ℓ)) - (n : ℝ)⁻¹ * T| ≤
      ((N : ℝ)⁻¹ - (n : ℝ)⁻¹) * S + (N : ℝ)⁻¹ * E := by
    intro q
    have hr : (q : ℕ) % ℓ < ℓ := Nat.mod_lt _ hℓ
    have hrN : (q : ℕ) % ℓ + N ≤ n := by omega
    rw [sum_fin_add_eq (g := fun i => f (ω i)) hrN]
    set R1 := ∑ i ∈ Finset.range ((q : ℕ) % ℓ), f (ω i)
    set R2 := ∑ i ∈ Finset.Ico ((q : ℕ) % ℓ + N) n, f (ω i)
    have hR1 : |R1| ≤ ∑ i ∈ Finset.range ℓ, G (ω i) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hfG _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr.le)
          fun i _ _ => hG0 _)
    have hR2 : |R2| ≤ ∑ i ∈ Finset.Ico N n, G (ω i) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hfG _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega) fun i _ _ => hG0 _)
    have hcoef : 0 ≤ (N : ℝ)⁻¹ - (n : ℝ)⁻¹ := sub_nonneg.2 (inv_anti₀ hNr hNnr)
    have e : (N : ℝ)⁻¹ * (T - R1 - R2) - (n : ℝ)⁻¹ * T =
        ((N : ℝ)⁻¹ - (n : ℝ)⁻¹) * T - (N : ℝ)⁻¹ * (R1 + R2) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hcoef]
      exact mul_le_mul_of_nonneg_left hT hcoef
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNr.le)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hR1 hR2))
        (inv_nonneg.2 hNr.le)
  have hsplit : ∑ q : Fin n, (N : ℝ)⁻¹ * ∑ a : Fin N, f (ω (a + q % ℓ)) -
      ∑ i : Fin n, f (ω i) =
      ∑ q : Fin n, ((N : ℝ)⁻¹ * ∑ a : Fin N, f (ω (a + q % ℓ)) - (n : ℝ)⁻¹ * T) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnr.ne', one_mul,
      Fin.sum_univ_eq_sum_range (fun i => f (ω i)) n]
  rw [hsplit]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hper q)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hG0 _
  have hE0 : 0 ≤ E := add_nonneg (Finset.sum_nonneg fun i _ => hG0 _)
    (Finset.sum_nonneg fun i _ => hG0 _)
  have h1 : (n : ℝ) * ((N : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ (ℓ : ℝ) / N := by
    rw [mul_sub, mul_inv_cancel₀ hnr.ne', div_eq_mul_inv, ← sub_nonneg]
    have : (ℓ : ℝ) * (N : ℝ)⁻¹ - ((n : ℝ) * (N : ℝ)⁻¹ - 1) = (N : ℝ)⁻¹ := by
      field_simp
      linarith [hNval]
    rw [this]
    exact inv_nonneg.2 hNr.le
  have h2 : (n : ℝ) * ((N : ℝ)⁻¹ * E) = (n : ℝ) / N * E := by ring
  rw [mul_add, ← mul_assoc, h2]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hS0) le_rfl

end Counting

section Coupling

/-- The coupling of a uniform start point on `{0, …, n − 1}` (circular scheme) with a uniform
start point on `{0, …, N − 1}` (blockwise scheme): keep `a` when `a < N`, else use the
independent uniform `b`. -/
private def mbCpl (n N : ℕ) (p : Fin n × Fin N) : Fin N :=
  if h : (p.1 : ℕ) < N then ⟨p.1, h⟩ else p.2

/-- Every fibre of the coupling map has `n` elements (`N ≤ n`): the coupled start point is
uniform. -/
private theorem card_fiber_cplMap {n N : ℕ} (hN : N ≤ n) (v : Fin N) :
    Fintype.card {p : Fin n × Fin N // mbCpl n N p = v} = n := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ a : Fin n, (∑ b : Fin N, if mbCpl n N (a, b) = v then 1 else 0) =
      if N ≤ (a : ℕ) then 1 else (if (a : ℕ) = v then N else 0) := by
    intro a
    by_cases ha : (a : ℕ) < N
    · have hcp : ∀ b, mbCpl n N (a, b) = ⟨a, ha⟩ := fun b => by simp [mbCpl, ha]
      simp only [hcp, show ¬ N ≤ (a : ℕ) by omega, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> simp
    · have hcp : ∀ b, mbCpl n N (a, b) = b := fun b => by simp [mbCpl, ha]
      simp only [hcp, show N ≤ (a : ℕ) by omega, ↓reduceIte]
      simp
  rw [Finset.sum_congr rfl fun a _ => h a,
    Fin.sum_univ_eq_sum_range (fun a => if N ≤ a then 1 else (if a = (v : ℕ) then N else 0)) n,
    ← Finset.sum_range_add_sum_Ico _ hN,
    Finset.sum_congr rfl fun a ha =>
      (show (if N ≤ a then 1 else (if a = (v : ℕ) then N else 0)) =
        if a = (v : ℕ) then N else 0 by
          simp only [Finset.mem_range] at ha
          simp only [show ¬ N ≤ a by omega, ↓reduceIte]),
    Finset.sum_ite_eq' (Finset.range N) (v : ℕ) (fun _ => N),
    Finset.sum_congr rfl fun a ha =>
      (show (if N ≤ a then 1 else (if a = (v : ℕ) then N else 0)) = 1 by
          simp only [(Finset.mem_Ico.1 ha).1, ↓reduceIte])]
  simp only [Finset.mem_range, v.2, ↓reduceIte, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    mul_one]
  omega

/-- Every fibre of the first projection `Fin n × Fin N → Fin n` has `N` elements. -/
private theorem card_fiber_fst {n N : ℕ} (a : Fin n) :
    Fintype.card {p : Fin n × Fin N // p.1 = a} = N := by
  rw [Fintype.card_congr (show {p : Fin n × Fin N // p.1 = a} ≃ Fin N from
    { toFun := fun p => p.1.2
      invFun := fun b => ⟨(a, b), rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨a', b⟩, h⟩ := p
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }), Fintype.card_fin]

/-- The total mismatch between the two resamples over the first `⌊n/ℓ⌋ ℓ` positions. -/
private noncomputable def mbMis (G : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin (n + 1 - ℓ)) (I' : Fin (n / ℓ) → Fin n) : ℝ :=
  ∑ q ∈ Finset.range (n / ℓ * ℓ),
    if movBlockSample n ℓ k ω I q = circBlockSample n ℓ (n / ℓ) ω I' q then 0
    else G (movBlockSample n ℓ k ω I q) + G (circBlockSample n ℓ (n / ℓ) ω I' q)

/-- The resampled values of the blockwise scheme beyond the first `⌊n/ℓ⌋` blocks. -/
private noncomputable def mbTail (G : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin (n + 1 - ℓ)) : ℝ :=
  ∑ q ∈ Finset.Ico (n / ℓ * ℓ) n, G (movBlockSample n ℓ k ω I q)

/-- The bound on the centring error: `(ℓ/N) S + (n/N) E`. -/
private noncomputable def mbCErr (G : ℝ → ℝ) (n ℓ : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i) +
    (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) *
      (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i))

variable {φ G : ℝ → ℝ}

/-- **The pathwise comparison**: for any block start points of the two schemes,
`‖Ẑ*ₙ − V*ₙ‖ ≤ √n n⁻¹ (mismatch + tail + centring error)`. -/
private theorem dist_movBlockBootProc_circBlockBootProc_le (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (ω : ℕ → ℝ) (I : Fin k → Fin (n + 1 - ℓ)) (I' : Fin (n / ℓ) → Fin n) :
    dist (movBlockBootProc φ n ℓ k ω I) (circBlockBootProc φ n ℓ (n / ℓ) ω I') ≤
      Real.sqrt n * (n : ℝ)⁻¹ *
        (mbMis G n ℓ k ω I I' + mbTail G n ℓ k ω I + mbCErr G n ℓ ω) := by
  have hn : 0 < n := by omega
  have hN : 0 < n + 1 - ℓ := by omega
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hG 0 x)
  have hkl : n / ℓ * ℓ ≤ n := Nat.div_mul_le_self n ℓ
  have hmis0 : 0 ≤ mbMis G n ℓ k ω I I' := Finset.sum_nonneg fun q _ => by
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hG0 _) (hG0 _)
  have htail0 : 0 ≤ mbTail G n ℓ k ω I := Finset.sum_nonneg fun q _ => hG0 _
  have hc0 : 0 ≤ mbCErr G n ℓ ω := by
    unfold mbCErr
    refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hG0 _))
      (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ => hG0 _)
        (Finset.sum_nonneg fun i _ => hG0 _)))
  refine dist_le_of_forall_abs_eval_sub_le (by positivity) fun t => ?_
  rw [boundedMeasurableEval_movBlockBootProc hφ hG hn hN, boundedMeasurableEval_circBlockBootProc
    hφ hG, movBlockBootProcFun_eq φ hn hN, circBlockBootProcFun]
  set f := weightedIndicator φ t
  set Y := movBlockSample n ℓ k ω I
  set Y' := circBlockSample n ℓ (n / ℓ) ω I'
  set A := ∑ q : Fin n, ((n + 1 - ℓ : ℕ) : ℝ)⁻¹ *
    ∑ a : Fin (n + 1 - ℓ), f (ω (a + q % ℓ))
  set B := ∑ i : Fin n, f (ω i)
  have h1 : ∑ q : Fin n, f (Y q) = ∑ q ∈ Finset.range (n / ℓ * ℓ), f (Y q) +
      ∑ q ∈ Finset.Ico (n / ℓ * ℓ) n, f (Y q) := by
    rw [Fin.sum_univ_eq_sum_range (fun q => f (Y q)) n, Finset.sum_range_add_sum_Ico _ hkl]
  have h2 : ∑ m : Fin (n / ℓ * ℓ), f (Y' m) = ∑ q ∈ Finset.range (n / ℓ * ℓ), f (Y' q) :=
    Fin.sum_univ_eq_sum_range (fun q => f (Y' q)) _
  have e : Real.sqrt n * (n : ℝ)⁻¹ * (∑ q : Fin n, f (Y q) - A) -
      Real.sqrt n * ((n : ℝ)⁻¹ * ∑ m : Fin (n / ℓ * ℓ), f (Y' m) - (n : ℝ)⁻¹ * B) =
      Real.sqrt n * (n : ℝ)⁻¹ * ((∑ q ∈ Finset.range (n / ℓ * ℓ), (f (Y q) - f (Y' q))) +
        ∑ q ∈ Finset.Ico (n / ℓ * ℓ) n, f (Y q) - (A - B)) := by
    rw [h1, h2, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    split_ifs with hY
    · rw [show Y q = Y' q from hY, sub_self, abs_zero]
    · exact (abs_sub _ _).trans (add_le_add (hG t _) (hG t _))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hG t _)
  · exact abs_sum_centre_sub_le (hG t) hℓ hℓn ω

end Coupling

section CouplingAverage

variable {φ G : ℝ → ℝ}

/-- **The average mismatch**: under the coupling, block `j < ⌊n/ℓ⌋` of the two schemes differs
only if the circular start point `a` lands in `{N, …, n − 1}` (probability `(ℓ − 1)/n`); summing
the resulting bounds gives `avg_w mismatch ≤ (ℓ/N) S + E`. -/
private theorem sum_mismatchSum_le (hG0 : ∀ x, 0 ≤ G x) {n ℓ k : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hk' : n / ℓ ≤ k) (ω : ℕ → ℝ) :
    ∑ w : Fin k → Fin n × Fin (n + 1 - ℓ), mbMis G n ℓ k ω
        (fun j => mbCpl n (n + 1 - ℓ) (w j)) (fun j => (w (Fin.castLE hk' j)).1) ≤
      (Fintype.card (Fin k → Fin n × Fin (n + 1 - ℓ)) : ℝ) *
        ((ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i) +
          (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i))) := by
  set N := n + 1 - ℓ with hNdef
  have hn : 0 < n := by omega
  have hN : 0 < N := by omega
  have hNℓ : N + ℓ = n + 1 := by omega
  set S := ∑ i ∈ Finset.range n, G (ω i)
  set E := ∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico N n, G (ω i)
  set cW := (Fintype.card (Fin k → Fin n × Fin N) : ℝ)
  have hkl : n / ℓ * ℓ ≤ n := Nat.div_mul_le_self n ℓ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hG0 _
  have hE0 : 0 ≤ E := add_nonneg (Finset.sum_nonneg fun i _ => hG0 _)
    (Finset.sum_nonneg fun i _ => hG0 _)
  have hcW : 0 ≤ cW := Nat.cast_nonneg _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ∀ q ∈ Finset.range (n / ℓ * ℓ), ∑ w : Fin k → Fin n × Fin N,
      (if movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q =
          circBlockSample n ℓ (n / ℓ) ω (fun j => (w (Fin.castLE hk' j)).1) q then 0
        else G (movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q) +
          G (circBlockSample n ℓ (n / ℓ) ω (fun j => (w (Fin.castLE hk' j)).1) q)) ≤
      cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S) + E)) := by
    intro q hq
    have hq' : q < n / ℓ * ℓ := Finset.mem_range.1 hq
    have hj' : q / ℓ < n / ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq')
    have hj : q / ℓ < k := lt_of_lt_of_le hj' hk'
    have hr : q % ℓ < ℓ := Nat.mod_lt q hℓ
    set j : Fin k := ⟨q / ℓ, hj⟩
    set r := q % ℓ
    set u : Fin n × Fin N → ℝ := fun p =>
      if N ≤ (p.1 : ℕ) then G (ω (p.2 + r)) + G (ω ((p.1 + r) % n)) else 0
    have hterm : ∀ w : Fin k → Fin n × Fin N,
        (if movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q =
            circBlockSample n ℓ (n / ℓ) ω (fun j => (w (Fin.castLE hk' j)).1) q then 0
          else G (movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q) +
            G (circBlockSample n ℓ (n / ℓ) ω (fun j => (w (Fin.castLE hk' j)).1) q)) ≤
        u (w j) := by
      intro w
      have hY : movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q =
          ω (mbCpl n N (w j) + r) := by
        simp only [movBlockSample, hj, ↓reduceDIte, j, r]
      have hY' : circBlockSample n ℓ (n / ℓ) ω (fun j => (w (Fin.castLE hk' j)).1) q =
          ω (((w j).1 + r) % n) := by
        simp only [circBlockSample, hq', ↓reduceDIte, j, r]
        rfl
      rw [hY, hY']
      by_cases ha : ((w j).1 : ℕ) < N
      · have hc : (mbCpl n N (w j) : ℕ) = (w j).1 := by simp [mbCpl, ha]
        have hmod : ((w j).1 + r) % n = (w j).1 + r := Nat.mod_eq_of_lt (by omega)
        rw [hc, hmod]
        simp [u, show ¬ N ≤ ((w j).1 : ℕ) by omega]
      · have hc : mbCpl n N (w j) = (w j).2 := by simp [mbCpl, ha]
        rw [hc]
        simp only [u, show N ≤ ((w j).1 : ℕ) by omega, ↓reduceIte]
        split_ifs
        · exact add_nonneg (hG0 _) (hG0 _)
        · exact le_rfl
    have hsum := card_mul_sum_comp_eval (A := Fin n × Fin N) j u
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
    have hu : ∑ p : Fin n × Fin N, u p ≤ (ℓ : ℝ) * S + N * E := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : Fin n, ∑ b : Fin N, u (a, b) =
          if N ≤ (a : ℕ) then ∑ b : Fin N, G (ω (b + r)) + N * G (ω ((a + r) % n)) else 0 := by
        intro a
        simp only [u]
        split_ifs
        · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        · simp
      rw [Finset.sum_congr rfl fun a _ => hrow a,
        sum_fin_ite_le_eq (by omega) (fun a => ∑ b : Fin N, G (ω (b + r)) +
          N * G (ω ((a + r) % n))),
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
      have hX : ∑ b : Fin N, G (ω (b + r)) ≤ S :=
        sum_fin_add_le_sum_range (g := fun i => G (ω i)) (fun i => hG0 _) (by omega)
      have hX0 : 0 ≤ ∑ b : Fin N, G (ω (b + r)) := Finset.sum_nonneg fun b _ => hG0 _
      have hW : ∑ a ∈ Finset.Ico N n, G (ω ((a + r) % n)) ≤ E :=
        sum_Ico_mod_le (g := fun i => G (ω i)) (fun i => hG0 _) hNℓ hN hr
      have hc : ((n - N : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (show n - N ≤ ℓ by omega)
      have := mul_le_mul hc hX hX0 (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hW hNr.le]
    calc _ ≤ ∑ w : Fin k → Fin n × Fin N, u (w j) := Finset.sum_le_sum fun w _ => hterm w
      _ = cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ p, u p)) := by
        field_simp
        push_cast at hsum
        linarith [hsum]
      _ ≤ cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S + N * E))) := by
        gcongr
      _ = cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S) + E)) := by
        field_simp
  unfold mbMis
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkl' : ((n / ℓ * ℓ : ℕ) : ℝ) ≤ n := by exact_mod_cast hkl
  have hin : 0 ≤ (n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S) + E) := by positivity
  calc ((n / ℓ * ℓ : ℕ) : ℝ) * (cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S) + E)))
      ≤ (n : ℝ) * (cW * ((n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ((ℓ : ℝ) * S) + E))) :=
        mul_le_mul_of_nonneg_right hkl' (mul_nonneg hcW hin)
    _ = cW * ((ℓ : ℝ) / N * S + E) := by
        field_simp

/-- **The average tail**: the last `n − ⌊n/ℓ⌋ ℓ < ℓ` resampled values of the blockwise scheme
have bootstrap mean at most `(ℓ/N) S`. -/
private theorem sum_tailSum_le (hG0 : ∀ x, 0 ≤ G x) {n ℓ k : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hk : n ≤ k * ℓ) (ω : ℕ → ℝ) :
    ∑ w : Fin k → Fin n × Fin (n + 1 - ℓ),
        mbTail G n ℓ k ω (fun j => mbCpl n (n + 1 - ℓ) (w j)) ≤
      (Fintype.card (Fin k → Fin n × Fin (n + 1 - ℓ)) : ℝ) *
        ((ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i)) := by
  set N := n + 1 - ℓ with hNdef
  have hn : 0 < n := by omega
  have hN : 0 < N := by omega
  set S := ∑ i ∈ Finset.range n, G (ω i)
  set cW := (Fintype.card (Fin k → Fin n × Fin N) : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hG0 _
  have hcW : 0 ≤ cW := Nat.cast_nonneg _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ∀ q ∈ Finset.Ico (n / ℓ * ℓ) n, ∑ w : Fin k → Fin n × Fin N,
      G (movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q) ≤ cW * ((N : ℝ)⁻¹ * S) := by
    intro q hq
    have hqn : q < n := (Finset.mem_Ico.1 hq).2
    have hj : q / ℓ < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    set j : Fin k := ⟨q / ℓ, hj⟩
    set r := q % ℓ
    set v : Fin n × Fin N → ℝ := fun p => G (ω (mbCpl n N p + r))
    have hY : ∀ w : Fin k → Fin n × Fin N,
        G (movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q) = v (w j) := fun w => by
      simp only [movBlockSample, hj, ↓reduceDIte, v, j, r]
    have hsum := card_mul_sum_comp_eval (A := Fin n × Fin N) j v
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
    have hv : ∑ p : Fin n × Fin N, v p = n * ∑ b : Fin N, G (ω (b + r)) := by
      rw [sum_comp_of_card_fiber (mbCpl n N) (card_fiber_cplMap (by omega))
        (fun b : Fin N => G (ω (b + r))), nsmul_eq_mul]
    have hX : ∑ b : Fin N, G (ω (b + r)) ≤ S :=
      sum_fin_add_le_sum_range (g := fun i => G (ω i)) (fun i => hG0 _)
        (by have := Nat.mod_lt q hℓ; omega)
    calc ∑ w : Fin k → Fin n × Fin N, G (movBlockSample n ℓ k ω (fun j => mbCpl n N (w j)) q)
        = ∑ w : Fin k → Fin n × Fin N, v (w j) := Finset.sum_congr rfl fun w _ => hY w
      _ = cW * ((N : ℝ)⁻¹ * ∑ b : Fin N, G (ω (b + r))) := by
        field_simp
        push_cast at hsum
        rw [hv] at hsum
        nlinarith [hsum]
      _ ≤ cW * ((N : ℝ)⁻¹ * S) := by gcongr
  unfold mbTail
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hc : ((n - n / ℓ * ℓ : ℕ) : ℝ) ≤ ℓ := by
    have h1 := Nat.mod_lt n hℓ
    have h2 := Nat.div_add_mod n ℓ
    exact_mod_cast (show n - n / ℓ * ℓ ≤ ℓ by rw [Nat.mul_comm]; omega)
  calc ((n - n / ℓ * ℓ : ℕ) : ℝ) * (cW * ((N : ℝ)⁻¹ * S)) ≤ (ℓ : ℝ) * (cW * ((N : ℝ)⁻¹ * S)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = cW * ((ℓ : ℝ) / N * S) := by ring

/-- **Comparison of the blockwise bootstrap law with the circular block bootstrap law**: for
`1 ≤ ℓ ≤ n` and `n ≤ kℓ`, `N = n + 1 − ℓ`, an envelope `G` of the weighted class,
`S = Σ_{i<n} G(Xᵢ)` and the edge sum `E = Σ_{i<ℓ} G(Xᵢ) + Σ_{N ≤ i < n} G(Xᵢ)`,
`d_BL(law_I Ẑ*ₙ, law_{I'} V*ₙ) ≤ √n n⁻¹ (3 (ℓ/N) S + (1 + n/N) E)`, where `Ẑ*ₙ` is the blockwise
bootstrap process centered at `Ĉₙ` (start points uniform on `{0, …, N − 1}`, `k` blocks) and `V*ₙ`
the class-indexed circular block bootstrap process (start points uniform on `{0, …, n − 1}`,
`⌊n/ℓ⌋` blocks, centered at `𝔽ₙ`). Proof: a coupling of the start points block by block. -/
theorem dBL_unifLaw_movBlockBootProc_circBlockBootProc_le (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hk : n ≤ k * ℓ) (ω : ℕ → ℝ) :
    dBL (unifLaw fun I : Fin k → Fin (n + 1 - ℓ) => movBlockBootProc φ n ℓ k ω I)
        (unifLaw fun I : Fin (n / ℓ) → Fin n => circBlockBootProc φ n ℓ (n / ℓ) ω I) ≤
      Real.sqrt n * (n : ℝ)⁻¹ *
        (3 * ((ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i)) +
          (1 + (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ)) *
            (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i))) := by
  classical
  set N := n + 1 - ℓ with hNdef
  have hn : 0 < n := by omega
  have hN : 0 < N := by omega
  have hNn : N ≤ n := by omega
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hG 0 x)
  have hk' : n / ℓ ≤ k := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hk)
  have : Nonempty (Fin n × Fin N) := ⟨(⟨0, hn⟩, ⟨0, hN⟩)⟩
  have hM := unifLaw_comp_of_card_fiber (fun w : Fin k → Fin n × Fin N => fun j => mbCpl n N (w j))
    (pow_ne_zero k hn.ne') (card_fiber_pi (mbCpl n N) (card_fiber_cplMap hNn))
    (fun I => movBlockBootProc φ n ℓ k ω I)
  have hV1 := unifLaw_comp_of_card_fiber (fun w : Fin k → Fin n × Fin N => fun j => (w j).1)
    (pow_ne_zero k hN.ne') (card_fiber_pi Prod.fst card_fiber_fst)
    (fun J : Fin k → Fin n => circBlockBootProc φ n ℓ (n / ℓ) ω fun j => J (Fin.castLE hk' j))
  have hdR : (∏ i : Fin k, if (i : ℕ) < n / ℓ then 1 else Fintype.card (Fin n)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp [hn.ne']
  have hV2 := unifLaw_comp_of_card_fiber (fun J : Fin k → Fin n => fun j => J (Fin.castLE hk' j))
    hdR (card_fiber_restrict hk') (fun I => circBlockBootProc φ n ℓ (n / ℓ) ω I)
  rw [← hM, ← hV2, ← hV1]
  refine (dBL_unifLaw_le _ _).trans ?_
  set cW := (Fintype.card (Fin k → Fin n × Fin N) : ℝ)
  have hcW : 0 < cW := Nat.cast_pos.2 Fintype.card_pos
  set S := ∑ i ∈ Finset.range n, G (ω i)
  set E := ∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico N n, G (ω i)
  have hpt := fun w : Fin k → Fin n × Fin N => dist_movBlockBootProc_circBlockBootProc_le hφ hG
    hℓ hℓn ω (fun j => mbCpl n N (w j)) (fun j => (w (Fin.castLE hk' j)).1)
  have hmis := sum_mismatchSum_le hG0 hℓ hℓn hk' ω
  have htail := sum_tailSum_le hG0 hℓ hℓn hk ω
  calc cW⁻¹ * ∑ w : Fin k → Fin n × Fin N, dist (movBlockBootProc φ n ℓ k ω
          (fun j => mbCpl n N (w j)))
        (circBlockBootProc φ n ℓ (n / ℓ) ω fun j => (w (Fin.castLE hk' j)).1)
      ≤ cW⁻¹ * ∑ w : Fin k → Fin n × Fin N, Real.sqrt n * (n : ℝ)⁻¹ *
          (mbMis G n ℓ k ω (fun j => mbCpl n N (w j)) (fun j => (w (Fin.castLE hk' j)).1)
            + mbTail G n ℓ k ω (fun j => mbCpl n N (w j)) + mbCErr G n ℓ ω) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
    _ = Real.sqrt n * (n : ℝ)⁻¹ * (cW⁻¹ * (∑ w : Fin k → Fin n × Fin N, mbMis G n ℓ k ω
          (fun j => mbCpl n N (w j)) (fun j => (w (Fin.castLE hk' j)).1)) +
          cW⁻¹ * (∑ w : Fin k → Fin n × Fin N, mbTail G n ℓ k ω
            (fun j => mbCpl n N (w j))) + mbCErr G n ℓ ω) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp
        rfl
    _ ≤ Real.sqrt n * (n : ℝ)⁻¹ * (((ℓ : ℝ) / N * S + E) + (ℓ : ℝ) / N * S +
          mbCErr G n ℓ ω) := by
        have h1 : cW⁻¹ * (∑ w : Fin k → Fin n × Fin N, mbMis G n ℓ k ω
            (fun j => mbCpl n N (w j)) (fun j => (w (Fin.castLE hk' j)).1)) ≤
            (ℓ : ℝ) / N * S + E := by
          rw [inv_mul_le_iff₀ hcW]; exact hmis
        have h2 : cW⁻¹ * (∑ w : Fin k → Fin n × Fin N, mbTail G n ℓ k ω
            (fun j => mbCpl n N (w j))) ≤ (ℓ : ℝ) / N * S := by
          rw [inv_mul_le_iff₀ hcW]; exact htail
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) le_rfl) (by positivity)
    _ = _ := by
        unfold mbCErr
        ring

end CouplingAverage

section Consistency

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

private theorem tendsto_mul_inv_sqrt_of_sq_div {ℓ : ℕ → ℕ}
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ℓ n : ℝ) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hℓ2
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_eq_mul_inv]

/-- Block lengths `ℓₙ = O(n^γ)` with `γ < 1/2` satisfy `ℓₙ²/n → 0`. -/
private theorem tendsto_sq_div_of_isBigO_rpow_half {ℓ : ℕ → ℕ} {γ : ℝ} (hγ : γ < 1 / 2)
    (hℓγ : (fun n => (ℓ n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ γ) :
    Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hℓγ.bound
  have hlim : Tendsto (fun n : ℕ => C ^ 2 * (n : ℝ) ^ (-(1 - 2 * γ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * γ)).comp
      tendsto_natCast_atTop_atTop).const_mul (C ^ 2)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hC, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)] at hn
  have e : ((n : ℝ) ^ γ) ^ 2 = (n : ℝ) ^ (2 * γ) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    ring_nf
  have h2 : (ℓ n : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (2 * γ) := by
    calc (ℓ n : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ γ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
      _ = C ^ 2 * (n : ℝ) ^ (2 * γ) := by rw [mul_pow, e]
  calc (ℓ n : ℝ) ^ 2 / n ≤ C ^ 2 * (n : ℝ) ^ (2 * γ) / n :=
        div_le_div_of_nonneg_right h2 hn'.le
    _ = C ^ 2 * (n : ℝ) ^ (-(1 - 2 * γ)) := by
        rw [show -(1 - 2 * γ) = 2 * γ - 1 by ring, Real.rpow_sub_one hn'.ne', mul_div_assoc]

omit [IsProbabilityMeasure μ] in
/-- Sums of `G(Xᵢ)` over a finite index set under identically distributed coordinates. -/
private theorem integrable_integral_sum_comp
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0) {G : ℝ → ℝ}
    (hGi : Integrable G (μ.map fun ω : ℕ → ℝ => ω 0)) (s : Finset ℕ) :
    Integrable (fun ω : ℕ → ℝ => ∑ i ∈ s, G (ω i)) μ ∧
      ∫ ω, ∑ i ∈ s, G (ω i) ∂μ = s.card * ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0) := by
  have hi : ∀ i : ℕ, Integrable (fun ω : ℕ → ℝ => G (ω i)) μ := fun i =>
    (show Integrable G (μ.map fun ω : ℕ → ℝ => ω i) from (hmarg i).symm ▸ hGi).comp_measurable
      (measurable_pi_apply i)
  have he : ∀ i : ℕ, ∫ ω, G (ω i) ∂μ = ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0) := fun i => by
    rw [← hmarg i, integral_map (measurable_pi_apply i).aemeasurable
      ((hmarg i).symm ▸ hGi).aestronglyMeasurable]
  refine ⟨integrable_finsetSum s fun i _ => hi i, ?_⟩
  rw [integral_finsetSum s fun i _ => hi i, Finset.sum_congr rfl fun i _ => he i,
    Finset.sum_const, nsmul_eq_mul]

/-- The random comparison bound of `dBL_unifLaw_movBlockBootProc_circBlockBootProc_le`. -/
private noncomputable def movBlockBound (G : ℝ → ℝ) (n ℓ : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.sqrt n * (n : ℝ)⁻¹ *
    (3 * ((ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i)) +
      (1 + (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ)) *
        (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i)))

/-- **Markov bound for the comparison term**: for `1 ≤ ℓ`, `2ℓ ≤ n`, identically distributed
coordinates and `G ≥ 0` integrable,
`μ(a ≤ bound) ≤ 12 (ℓ/√n) E G(X₀) / a`. -/
private theorem measure_le_movBlockBound_le
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0) {G : ℝ → ℝ}
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G (μ.map fun ω : ℕ → ℝ => ω 0)) {n ℓ : ℕ}
    (hℓ : 0 < ℓ) (h2ℓ : 2 * ℓ ≤ n) {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ movBlockBound G n ℓ ω} ≤
      ENNReal.ofReal (12 * ((ℓ : ℝ) * (Real.sqrt n)⁻¹) *
        (∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0)) / a) := by
  set EG := ∫ x, G x ∂(μ.map fun ω : ℕ → ℝ => ω 0)
  set N := n + 1 - ℓ with hNdef
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNval : (N : ℝ) = n + 1 - ℓ := by rw [hNdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hℓr : (2 : ℝ) * ℓ ≤ n := by exact_mod_cast h2ℓ
  have hEG : 0 ≤ EG := integral_nonneg hG0
  obtain ⟨hiS, hS⟩ := integrable_integral_sum_comp hmarg hGi (Finset.range n)
  obtain ⟨hiL, hL⟩ := integrable_integral_sum_comp hmarg hGi (Finset.range ℓ)
  obtain ⟨hiI, hI⟩ := integrable_integral_sum_comp hmarg hGi (Finset.Ico N n)
  have hiLI : Integrable (fun ω : ℕ → ℝ => ∑ i ∈ Finset.range ℓ, G (ω i) +
      ∑ i ∈ Finset.Ico N n, G (ω i)) μ := hiL.add hiI
  have hiA : Integrable (fun ω : ℕ → ℝ => 3 * ((ℓ : ℝ) / N * ∑ i ∈ Finset.range n, G (ω i))) μ :=
    (hiS.const_mul _).const_mul 3
  have hiB : Integrable (fun ω : ℕ → ℝ => (1 + (n : ℝ) / N) * (∑ i ∈ Finset.range ℓ, G (ω i) +
      ∑ i ∈ Finset.Ico N n, G (ω i))) μ := hiLI.const_mul _
  have hint : Integrable (fun ω => movBlockBound G n ℓ ω) μ := by
    unfold movBlockBound
    exact (hiA.add hiB).const_mul _
  have hval : ∫ ω, movBlockBound G n ℓ ω ∂μ ≤ 12 * ((ℓ : ℝ) * (Real.sqrt n)⁻¹) * EG := by
    unfold movBlockBound
    rw [integral_const_mul, integral_add hiA hiB, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add hiL hiI, hS, hL, hI]
    simp only [Finset.card_range, Nat.card_Ico]
    have hc : ((n - N : ℕ) : ℝ) = ℓ - 1 := by
      rw [Nat.cast_sub (by omega), hNval]; ring
    rw [hc]
    have hsq : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      rw [← Real.sqrt_sq hnr.le, Real.sqrt_sq hnr.le]
      field_simp
      rw [Real.sq_sqrt hnr.le]
    rw [hsq]
    have h1 : (ℓ : ℝ) / N * n ≤ 2 * ℓ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNr]; nlinarith
    have h2 : (n : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hNr]; nlinarith
    have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hinner : 3 * ((ℓ : ℝ) / N * (n * EG)) + (1 + (n : ℝ) / N) * (ℓ * EG + (ℓ - 1) * EG) ≤
        12 * ℓ * EG := by
      have hA : 3 * ((ℓ : ℝ) / N * (n * EG)) ≤ 6 * ℓ * EG := by
        rw [← mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right h1 hEG]
      have hB : (1 + (n : ℝ) / N) * (ℓ * EG + (ℓ - 1) * EG) ≤ 3 * (2 * ℓ * EG) := by
        have hpos : 0 ≤ (ℓ : ℝ) * EG + (ℓ - 1) * EG := by nlinarith
        calc (1 + (n : ℝ) / N) * (ℓ * EG + (ℓ - 1) * EG) ≤ 3 * (ℓ * EG + (ℓ - 1) * EG) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos
          _ ≤ 3 * (2 * ℓ * EG) := by nlinarith
      linarith
    have hs0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc (Real.sqrt n)⁻¹ * (3 * ((ℓ : ℝ) / N * (n * EG)) +
          (1 + (n : ℝ) / N) * (ℓ * EG + (ℓ - 1) * EG))
        ≤ (Real.sqrt n)⁻¹ * (12 * ℓ * EG) := mul_le_mul_of_nonneg_left hinner hs0
      _ = 12 * ((ℓ : ℝ) * (Real.sqrt n)⁻¹) * EG := by ring
  have hnn : 0 ≤ᵐ[μ] fun ω => movBlockBound G n ℓ ω := Eventually.of_forall fun ω => by
    unfold movBlockBound
    have hs : ∀ s : Finset ℕ, 0 ≤ ∑ i ∈ s, G (ω i) := fun s =>
      Finset.sum_nonneg fun i _ => hG0 (ω i)
    have h1 : (0 : ℝ) ≤ (n : ℝ) / N := by positivity
    have h2 : (0 : ℝ) ≤ (ℓ : ℝ) / N := by positivity
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg h2 (hs _))) (mul_nonneg (by linarith) (add_nonneg (hs _) (hs _))))
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hint a
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ha, mul_comm]
  exact hM.trans hval

/-- Eventually `1 ≤ ℓₙ` and `2ℓₙ ≤ n` when `ℓₙ → ∞` and `ℓₙ²/n → 0`. -/
private theorem eventually_two_mul_le {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < ℓ n ∧ 2 * ℓ n ≤ n := by
  filter_upwards [hℓ.eventually_ge_atTop 1, hℓ2.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 4)), eventually_gt_atTop 0] with n h1 h2 hn
  refine ⟨h1, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : (1 : ℝ) ≤ ℓ n := by exact_mod_cast h1
  rw [div_lt_iff₀ hn'] at h2
  have : (2 : ℝ) * ℓ n ≤ n := by nlinarith
  exact_mod_cast this

/-- `n ≤ ⌈n/ℓ⌉ ℓ` with `⌈n/ℓ⌉ = (n + ℓ − 1)/ℓ`, for `ℓ > 0`. -/
private theorem le_ceilDiv_mul {n ℓ : ℕ} (hℓ : 0 < ℓ) : n ≤ (n + ℓ - 1) / ℓ * ℓ := by
  have h1 := Nat.div_add_mod (n + ℓ - 1) ℓ
  have h2 := Nat.mod_lt (n + ℓ - 1) hℓ
  rw [Nat.mul_comm] at h1
  omega

/-- **Consistency of the blockwise bootstrap centered at `Ĉₙ` for `m`-dependent data**
(Beutner and Zähle (2018), Example A2 and Theorem A5, pp. 25–26, in outer probability instead of
almost surely, for stationary `m`-dependent data instead of geometrically β-mixing data). Let `μ`
be the law of a strictly stationary `m`-dependent sequence with marginal `P`, `φ ≥ 0`
continuous, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` with `∫ φ² dP < ∞`, block
lengths `ℓₙ → ∞` with `ℓₙ²/n → 0`, `kₙ = ⌈n/ℓₙ⌉` blocks with start points uniform on
`{0, …, n − ℓₙ}`, and `L` a tight Borel probability law on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L`.
Then the blockwise bootstrap process `φ √n (𝔽*ₙ − Ĉₙ)` is consistent for `L` in outer
probability: `μ(d_BL(law_I Ẑ*ₙ, L) > ε) → 0` for every `ε > 0`. -/
theorem tendsto_measure_dBL_movBlockBootProc_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hLt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hL : WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) =>
        movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I) L}) atTop (𝓝 0) := by
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hφ := hφc.measurable
  have hG := abs_weightedIndicator_le hφ0 hanti hmono
  have hGi : Integrable φ P :=
    ((memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hφ2).integrable one_le_two
  set EG := ∫ x, φ x ∂P
  have hε2 : 0 < ε / 2 := half_pos hε
  have hV := tendsto_measure_dBL_circBlockBootProc_of_mDep hs hm hφc hφ0 hanti hmono hφ2 hℓ hℓ2
    hLt hL (ε / 2) hε2
  have hlim : Tendsto (fun n => μ {ω | ε / 2 < dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L} +
      ENNReal.ofReal (12 * ((ℓ n : ℝ) * (Real.sqrt n)⁻¹) * EG / (ε / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (12 * ((ℓ n : ℝ) * (Real.sqrt n)⁻¹) * EG /
        (ε / 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have := (((tendsto_mul_inv_sqrt_of_sq_div hℓ2).const_mul 12).mul_const EG).div_const
        (ε / 2)
      rwa [mul_zero, zero_mul, zero_div] at this
    simpa using hV.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_two_mul_le hℓ hℓ2] with n ⟨hℓ1, h2ℓ⟩
  have hn : 0 < n := by omega
  have hN : 0 < n + 1 - ℓ n := by omega
  have hk := le_ceilDiv_mul (n := n) hℓ1
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_le_movBlockBound_le hs.map_eval (fun x => hφ0 x) hGi hℓ1 h2ℓ
      hε2)))
  have : Nonempty (Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n)) := ⟨fun _ => ⟨0, hN⟩⟩
  have : Nonempty (Fin (n / ℓ n) → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have := isProbabilityMeasure_unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) =>
    movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I
  have := isProbabilityMeasure_unifLaw fun I : Fin (n / ℓ n) → Fin n =>
    circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I
  have htri := dBL_triangle
    (unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) =>
      movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I)
    (unifLaw fun I : Fin (n / ℓ n) → Fin n => circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) L
  have hcmp := dBL_unifLaw_movBlockBootProc_circBlockBootProc_le hφ hG hℓ1 (by omega) hk ω
  simp only [mem_ofPred_eq] at hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
  have hb : dBL (unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) =>
      movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I)
      (unifLaw fun I : Fin (n / ℓ n) → Fin n => circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) <
      ε / 2 := lt_of_le_of_lt hcmp hcon.2
  linarith [hcon.1]

end Consistency

section Centring

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

/-- The weighted centring difference is bounded by the comparison bound `movBlockBound`. -/
private theorem norm_movBlockCentreProc_le {φ G : ℝ → ℝ} (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (ω : ℕ → ℝ) : ‖movBlockCentreProc φ n ℓ ω‖ ≤ movBlockBound G n ℓ ω := by
  have hn : 0 < n := by omega
  have hN : 0 < n + 1 - ℓ := by omega
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hG 0 x)
  have hs : ∀ s : Finset ℕ, 0 ≤ ∑ i ∈ s, G (ω i) := fun s =>
    Finset.sum_nonneg fun i _ => hG0 (ω i)
  have hNr : (0 : ℝ) < ((n + 1 - ℓ : ℕ) : ℝ) := by exact_mod_cast hN
  have hSl : 0 ≤ (ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i) :=
    mul_nonneg (by positivity) (hs _)
  have hE : 0 ≤ ∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i) :=
    add_nonneg (hs _) (hs _)
  have hc : (ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i) +
      (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) *
        (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i)) ≤
      3 * ((ℓ : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ) * ∑ i ∈ Finset.range n, G (ω i)) +
      (1 + (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ)) *
        (∑ i ∈ Finset.range ℓ, G (ω i) + ∑ i ∈ Finset.Ico (n + 1 - ℓ) n, G (ω i)) := by
    nlinarith
  rw [← dist_zero_right]
  refine dist_le_of_forall_abs_eval_sub_le (by unfold movBlockBound; positivity) fun t => ?_
  rw [map_zero, Pi.zero_apply, sub_zero, boundedMeasurableEval_movBlockCentreProc hφ hG hn hN,
    movBlockCentreProcFun_eq φ hn hN, abs_mul, abs_of_nonneg (by positivity)]
  unfold movBlockBound
  exact mul_le_mul_of_nonneg_left ((abs_sum_centre_sub_le (hG t) hℓ hℓn ω).trans hc)
    (by positivity)

/-- **The centring at `Ĉₙ` is asymptotically negligible**: for identically distributed
coordinates (e.g. under stationarity, `IsStationarySeq.map_eval`), for a measurable
weight `φ ≥ 0`, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ φ dP < ∞`, and
block lengths `ℓₙ → ∞` with `ℓₙ²/n → 0`, `‖φ √n (Ĉₙ − 𝔽ₙ)‖ → 0` in outer probability. -/
theorem tendsto_measure_norm_movBlockCentreProc
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t) (hanti : AntitoneOn φ (Iic 0))
    (hmono : MonotoneOn φ (Ici 0)) (hφi : Integrable φ (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < ‖movBlockCentreProc φ n (ℓ n) ω‖}) atTop (𝓝 0) := by
  have hG := abs_weightedIndicator_le hφ0 hanti hmono
  set EG := ∫ x, φ x ∂(μ.map fun ω : ℕ → ℝ => ω 0)
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (12 * ((ℓ n : ℝ) * (Real.sqrt n)⁻¹) * EG / ε))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (((tendsto_mul_inv_sqrt_of_sq_div hℓ2).const_mul 12).mul_const EG).div_const ε
    rwa [mul_zero, zero_mul, zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_two_mul_le hℓ hℓ2] with n ⟨hℓ1, h2ℓ⟩
  refine (measure_mono fun ω hω => ?_).trans
    (measure_le_movBlockBound_le hmarg hφ0 hφi hℓ1 h2ℓ hε)
  exact hω.le.trans (norm_movBlockCentreProc_le hφ hG hℓ1 (by omega) ω)

/-- **The weighted empirical process centered at `Ĉₙ`**: if `φ √n (𝔽ₙ − F) ⇝ L`, then
`φ √n (Ĉₙ − F) = φ √n (𝔽ₙ − F) + φ √n (Ĉₙ − 𝔽ₙ) ⇝ L` (hypotheses of
`tendsto_measure_norm_movBlockCentreProc`). -/
theorem weakConv_weightedEmpProc_add_movBlockCentreProc
    (hmarg : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = μ.map fun ω : ℕ → ℝ => ω 0) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t) (hanti : AntitoneOn φ (Iic 0))
    (hmono : MonotoneOn φ (Ici 0)) (hφi : Integrable φ (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => weightedEmpProc (μ.map fun ω => ω 0) φ n ω +
      movBlockCentreProc φ n (ℓ n) ω) atTop L := by
  refine hL.of_distTendstoOuterProb fun ε hε => ?_
  simp only [dist_self_add_right]
  exact tendsto_measure_norm_movBlockCentreProc hmarg hφ hφ0 hanti hmono hφi hℓ hℓ2 ε hε

end Centring

section Consequences

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

/-- **The blockwise bootstrap centered at `Ĉₙ` for `m`-dependent data, with the limit
identified**: for the law `μ` of a strictly stationary `m`-dependent sequence with marginal `P`,
`φ ≥ 0` continuous, nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` with
`∫ φ² dP < ∞`, and block lengths `ℓₙ → ∞` with `ℓₙ²/n → 0`, there is a tight law `L` on `B_m(ℝ)`
whose coordinate process is centered Gaussian with the long-run covariance kernel, such that
`φ √n (𝔽ₙ − F) ⇝ L`, `φ √n (Ĉₙ − F) ⇝ L`, and the blockwise bootstrap process
`φ √n (𝔽*ₙ − Ĉₙ)` with `kₙ = ⌈n/ℓₙ⌉` blocks is consistent for `L` in outer probability. -/
theorem exists_gaussian_weakConv_and_movBlockBootstrap_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov μ m (weightedIndicator φ s) (weightedIndicator φ t)) L ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => weightedEmpProc (μ.map fun ω => ω 0) φ n ω +
        movBlockCentreProc φ n (ℓ n) ω) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) =>
          movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I) L}) atTop (𝓝 0) := by
  have hφ := hφc.measurable
  have hG := abs_weightedIndicator_le hφ0 hanti hmono
  have hφL2 : MemLp φ 2 (μ.map fun ω : ℕ → ℝ => ω 0) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hφ2
  obtain ⟨L, hL, hcpt, hgauss, hconv⟩ := exists_weakConv_weightedEmpProc_of_mDep hs hm hφ hφ0
    (fun t => hφc.continuousWithinAt) hφ hφL2 hG
  have : IsProbabilityMeasure L := hL
  exact ⟨L, hL, hcpt, hgauss, hconv, weakConv_weightedEmpProc_add_movBlockCentreProc hs.map_eval
    hφ hφ0 hanti hmono (hφL2.integrable one_le_two) hℓ hℓ2 hconv,
    fun ε hε => tendsto_measure_dBL_movBlockBootProc_of_mDep hs hm hφc hφ0 hanti hmono hφ2 hℓ
      hℓ2 hcpt hconv ε hε⟩

/-- **The blockwise-bootstrap delta method centered at `ρ(Ĉₙ)` for `m`-dependent data**
(Beutner and Zähle (2018), Theorem 3, (10)–(11), p. 5, scheme of Section 2.2, in outer
probability for stationary `m`-dependent data; the delta method is Beutner and Zähle (2016),
Corollary 4.2 (i) and (iii), pp. 1190–1191). Under the hypotheses of
`exists_gaussian_weakConv_and_movBlockBootstrap_of_mDep` with `φ > 0` and `ℓₙ ≤ n`, for every
functional `ρ` quasi-Hadamard differentiable at `F` (linear derivative `ρ̇`) along `h ↦ h/φ`,
tangentially to `B_m(ℝ)`, on a domain containing every empirical distribution function, there is
a tight law `L` on `B_m(ℝ)` whose coordinate process is centered Gaussian with the long-run
covariance kernel, with `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and
`μ*(d_BL(law_I √n (ρ(𝔽*ₙ) − ρ(Ĉₙ)), L ∘ ρ̇⁻¹) > ε) → 0` for every `ε > 0`. BZ18 identify the
limit as `N(0, σ_F²)` with an explicit `σ_F²`; here the limit is the image `L ∘ ρ̇⁻¹` of the
Gaussian law `L` under the continuous linear `ρ̇`, and its variance is not computed. -/
theorem QuasiHadamardDiff.empiricalCDF_movBlockBootstrap_of_mDep (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ t, 0 < φ t)
    (hanti : AntitoneOn φ (Iic 0)) (hmono : MonotoneOn φ (Ici 0))
    (hφ2 : Integrable (fun x => φ x ^ 2) (μ.map fun ω => ω 0))
    {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) (hℓn : ∀ n, ℓ n ≤ n)
    {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf (μ.map fun ω => ω 0))
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov μ m (weightedIndicator φ s) (weightedIndicator φ t)) L ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (ρ (empiricalCDF n ω) - ρ (cdf (μ.map fun ω => ω 0)))) atTop (L.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n) => Real.sqrt n *
          (ρ (movBlockEmpiricalCDF n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I) -
            ρ (movBlockCentreCDF n (ℓ n) ω))) (L.map ρ')}) atTop (𝓝 0) := by
  set P := μ.map fun ω : ℕ → ℝ => ω 0 with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hφ := hφc.measurable
  have hφ0' : ∀ t, 0 ≤ φ t := fun t => (hφ0 t).le
  have hG := abs_weightedIndicator_le hφ0' hanti hmono
  have hφi : Integrable φ P :=
    ((memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hφ2).integrable one_le_two
  have hB := isPointwiseCenteredBounded_weightedIndicatorClass _ hG hφi
  obtain ⟨L, hL, hcpt, hgauss, hconv, hconvC, hboot⟩ :=
    exists_gaussian_weakConv_and_movBlockBootstrap_of_mDep hs hm hφc hφ0' hanti hmono hφ2 hℓ hℓ2
  have : IsProbabilityMeasure L := hL
  have : ∀ n, Nonempty (Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n)) := fun n =>
    ⟨fun _ => ⟨0, by have := hℓn n; omega⟩⟩
  have hcont : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  have hcpt' : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ C ⊆ univ ∧ L Cᶜ ≤ ENNReal.ofReal η :=
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hZ : ∀ n ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω) = Real.sqrt n • (empiricalCDF n ω - cdf P) :=
    fun n ω => weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω
  have hZn : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω + movBlockCentreProc φ n (ℓ n) ω) =
      Real.sqrt n • (movBlockCentreCDF n (ℓ n) ω - cdf P) := by
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    rw [map_add, hZ, weightedEmbedOf_movBlockCentreProc hφ (fun t => (hφ0 t).ne') hG hn
      (by have := hℓn n; omega), ← smul_add, sub_add_sub_cancel']
  have hZh : ∀ᶠ n in atTop, ∀ ω (I : Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n)),
      weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
        (movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I) =
      Real.sqrt n • (movBlockEmpiricalCDF n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I -
        movBlockCentreCDF n (ℓ n) ω) := by
    filter_upwards [eventually_gt_atTop 0] with n hn ω I
    exact weightedEmbedOf_movBlockBootProc hφ (fun t => (hφ0 t).ne') hG hn
      (by have := hℓn n; omega) ω I
  have key := hρ.conditionalDeltaMethod_of_continuous hcont (fun _ _ _ _ => trivial)
    tendsto_sqrt_natCast_atTop_atTop (Ω := fun _ => ℕ → ℝ) (μ := fun _ => μ)
    (W := fun n => Fin ((n + ℓ n - 1) / ℓ n) → Fin (n + 1 - ℓ n))
    (Pn := fun n ω => movBlockCentreCDF n (ℓ n) ω)
    (Ph := fun n ω I => movBlockEmpiricalCDF n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I)
    (Eventually.of_forall fun n ω => hV _ _) (Eventually.of_forall fun n ω I => hV _ _)
    (Zn := fun n ω => weightedEmpProc P φ n ω + movBlockCentreProc φ n (ℓ n) ω)
    (Zh := fun n ω I => movBlockBootProc φ n (ℓ n) ((n + ℓ n - 1) / ℓ n) ω I) hZn hZh hconvC
    hcpt' hboot
  have hdm := (hρ.quasiHadamardDirDiff.deltaMethod_sub (fun x _ => hcont.continuousAt)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => hV n ω) (Eventually.of_forall hZ) hconv hcpt').2
  exact ⟨L, hL, hcpt, hgauss, hdm, key⟩

end Consequences

section NonVacuity

private theorem integrable_of_compl_Icc_null_movBlock {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) : Integrable f P := by
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) 1 := ae_iff.2 hP
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private theorem integrable_avar_maxPair_movBlock :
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

/-- `ℓₙ = ⌊n^{1/8}⌋` satisfies `ℓₙ → ∞`, `ℓₙ²/n → 0` and `ℓₙ ≤ n`. -/
theorem eighthRootBlockLength_movBlock_props :
    Tendsto eighthRootBlockLength atTop atTop ∧
      Tendsto (fun n : ℕ => (eighthRootBlockLength n : ℝ) ^ 2 / n) atTop (𝓝 0) ∧
      ∀ n, eighthRootBlockLength n ≤ n := by
  obtain ⟨-, hℓ, -, hℓγ⟩ := eighthRootBlockLength_props
  refine ⟨hℓ, tendsto_sq_div_of_isBigO_rpow_half (by norm_num) hℓγ, fun n => ?_⟩
  refine Nat.floor_le_of_le ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    calc (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = n := Real.rpow_one _

private theorem integrable_polySq_sq_maxPair :
    Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ 2) ((maxPairLaw unitUniform).map fun ω => ω 0) := by
  have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  refine integrable_of_compl_Icc_null_movBlock maxPairLaw_map_zero_compl_Icc (by fun_prop)
    (C := 16) fun x hx => ?_
  have h4 : (1 + |x|) ^ 2 ≤ 4 := by rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (1 + |x|)]

/-- **Non-vacuity of the blockwise bootstrap centered at `Ĉₙ`, for genuinely dependent data and
an unbounded weight**: for the stationary `1`-dependent (not independent) moving maxima
`Xᵢ = max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ` on `[0, 1]`, the weight `φ(t) = (1 + |t|)²` and the
block lengths `ℓₙ = ⌊n^{1/8}⌋`, the weighted empirical process converges to a tight centered
Gaussian law with the long-run covariance kernel, so does the process centered at `Ĉₙ`, and the
blockwise bootstrap process with `⌈n/ℓₙ⌉` blocks is consistent for it. -/
example : ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
    (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
    IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (fun s t => mDepLongRunCov (maxPairLaw unitUniform) 1
        (weightedIndicator (fun x => (1 + |x|) ^ 2) s)
        (weightedIndicator (fun x => (1 + |x|) ^ 2) t)) L ∧
    WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
      (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
        (fun x => (1 + |x|) ^ 2)) atTop L ∧
    WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
      (fun n ω => weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0)
        (fun x => (1 + |x|) ^ 2) n ω +
        movBlockCentreProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n) ω) atTop L ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
      dBL (unifLaw fun I : Fin ((n + eighthRootBlockLength n - 1) / eighthRootBlockLength n) →
          Fin (n + 1 - eighthRootBlockLength n) =>
        movBlockBootProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n)
          ((n + eighthRootBlockLength n - 1) / eighthRootBlockLength n) ω I) L}) atTop
      (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, -⟩ := polySqWeight_props
  obtain ⟨hℓ, hℓ2, -⟩ := eighthRootBlockLength_movBlock_props
  exact exists_gaussian_weakConv_and_movBlockBootstrap_of_mDep (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) hφc (fun t => (hpos t).le) hanti hmono
    integrable_polySq_sq_maxPair hℓ hℓ2

/-- **The blockwise bootstrap of `AVaR_{1/2}` centered at `AVaR_{1/2}(Ĉₙ)`, for genuinely
dependent data, without cited hypotheses** (Beutner and Zähle (2018), Theorem 3, (10)–(11),
p. 5, with `α = 1/2`, in outer probability): for the stationary `1`-dependent moving maxima
`Xᵢ = max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ` on `[0, 1]` (marginal `F(t) = t²` on `[0, 1]`), the
weight `φ(t) = (1 + |t|)²` and `ℓₙ = ⌊n^{1/8}⌋`,
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ L ∘ ρ̇⁻¹` with
`ρ̇(h) = ∫ 2 · 1_{F(x) < 1/2} h(x)/φ(x) dx` and `L` tight with centered Gaussian coordinates
(long-run covariance kernel), and the blockwise bootstrap
`√n (AVaR_{1/2}(𝔽*ₙ) − AVaR_{1/2}(Ĉₙ))` is consistent for it in outer probability.
`AVaR_p = distortionOfCDF (avarDistortion p)` is the library's lower-tail form; BZ18's
upper-tail `R_α` ((1), p. 1, distortion `t ↦ max(t − α, 0)/(1 − α)`) corresponds to it through
the reflection `X ↦ −X` with `α = 1 − p` (this identification is not formalized). The variance
`σ_F²` of BZ18's normal limit is not computed. -/
theorem avar_movBlockBootstrap_maxPair_of_mDep :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (fun s t => mDepLongRunCov (maxPairLaw unitUniform) 1
          (weightedIndicator (fun x => (1 + |x|) ^ 2) s)
          (weightedIndicator (fun x => (1 + |x|) ^ 2) t)) L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2))
            (cdf ((maxPairLaw unitUniform).map fun ω => ω 0)))) atTop
        (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
          then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin ((n + eighthRootBlockLength n - 1) / eighthRootBlockLength n) →
            Fin (n + 1 - eighthRootBlockLength n) => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (movBlockEmpiricalCDF n
            (eighthRootBlockLength n)
            ((n + eighthRootBlockLength n - 1) / eighthRootBlockLength n) ω I) -
            distortionOfCDF (avarDistortion (1 / 2))
              (movBlockCentreCDF n (eighthRootBlockLength n) ω)))
          (L.map fun h => ∫ x, (if cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x < 1 / 2
            then (1 / 2 : ℝ)⁻¹ else 0) * (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))})
        atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hℓ, hℓ2, hℓn⟩ := eighthRootBlockLength_movBlock_props
  exact QuasiHadamardDiff.empiricalCDF_movBlockBootstrap_of_mDep (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) hφc hpos hanti hmono integrable_polySq_sq_maxPair hℓ hℓ2 hℓn
    (quasiHadamardDiff_distortionFunctional_eval (isBoundedEval_boundedMeasurableEval volume)
      (lipschitzWith_avarDistortion (by norm_num : (0 : ℝ) < 1 / 2)) hw
      (monotone_cdf _).measurable.aestronglyMeasurable integrable_avar_maxPair_movBlock
      ((measure_eq_zero_iff_ae_notMem.1 volume_cdf_maxPairLaw_eq_half).mono fun _ hx =>
        hasDerivAt_avarDistortion (by norm_num) hx) univ univ)
    (fun _ _ => mem_univ _)

end NonVacuity

end EmpiricalProcess
