/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaMapPi
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov
import EmpiricalProcess.Statistics.RandomEmpiricalCopulaOrthant

/-!
# The empirical copula in dimension `d` (Example 3.10.31 with Problem 3.10.17)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.4: Lemma 3.10.30 (p. 535) and Example 3.10.31 (pp. 537–538) for bivariate copulas, and
Problem 3.10.17 (p. 548), "Lemma 3.10.30 can be extended to dimension `> 2`". The extension of
the lemma is `hadamardDiff_copulaMapPi` (`Statistics/CopulaMapPi.lean`). This file adds, in any
finite dimension, the tangent-set identification, the delta method for a general estimator and
the end-to-end delta method for the empirical copula of an i.i.d. sample.

## Main declarations

* The tangent set in dimension `d`: `isClosed_copulaTangentPi`;
  `mem_copulaTangentPi_of_continuous` and `continuous_of_mem_copulaTangentPi`: for continuous
  marginals, the book's tangent set `D₀` of Lemma 3.10.30 (extended to dimension `d`) is
  `copulaTangentPi F` intersected with `{h(⊤) = 0}`; `copulaTangentPi F` is exactly the set of
  continuous `h` constant on the flats of the marginals (both inclusions).
* `copulaDerivPiUnit` and `copulaDerivPi_eq_copulaDerivPiUnit`: the simplification
  `φ'_H(k(F)) = φ'_C(k)` of the limit (p. 538) in dimension `d`, pathwise.
* `weakConv_copulaMapPi`: Example 3.10.31 in dimension `d` for a general estimator (input weak
  convergence, tightness and path property as hypotheses).
* The input for the empirical distribution function: orthants with thresholds in `ℝ̄^ι`
  (`erealOrthant`, `erealOrthantClass`, `erealOrthantFn`), a VC class
  (`isVCClass_range_erealOrthant`), pointwise separable (`isPointwiseSeparable_erealOrthantClass`)
  and `Q`-Donsker for every law (`isDonskerL2_erealOrthantClass`); the distribution function on
  `ℝ̄^ι` (`erealCdfPi`) and its marginals (`erealMargCdf`, continuous on `ℝ̄` when the marginal
  has no atoms: `continuous_erealMargCdf`); `copulaMapPi_erealCdfPi_apply`
  (`φ(ℍ_n) = ℍ_n(𝔽_{n1}⁻¹, …, 𝔽_{nd}⁻¹)` is the empirical copula of the book);
  `measure_symmDiff_erealOrthant_le` (`P(O(s) Δ O(s')) ≤ Σ_i |F_i(s_i) − F_i(s'_i)|`);
  `mem_copulaTangentPi_of_l2` (`L₂(P)`-uniformly continuous paths lie in the tangent set);
  `erealCdfPi_eq_comp_of_Iic` (the representation `H = C(F_1, …, F_d)` on `ℝ^ι` extends to
  `ℝ̄^ι`).
* `weakConv_erealCdfPi_empirical`: `√n(ℍ_n − H) ⇝ L` in `ℓ^∞(ℝ̄^ι)`, `L` the image of the
  `P`-Brownian bridge on the orthant indicators (centered Gaussian marginals with covariance
  `cov(1{X ≤ s}, 1{X ≤ t})`), tight, with almost all paths in `copulaTangentPi F`, for every law
  on `ℝ^ι` with atomless marginals.
* **`weakConv_empiricalCopulaPi`**: Example 3.10.31 in dimension `d`, end to end. Under the
  hypotheses of Problem 3.10.17 on the copula and atomless marginals, `φ(H) = C` on `(0, 1)^ι`,
  `√n(ℂ_n − C) − φ'_H(√n(ℍ_n − H)) → 0` in outer probability and
  `√n(ℂ_n − C) ⇝ L ∘ φ'_H⁻¹` in `ℓ^∞((0, 1)^ι)`.
* Non-vacuity: the uniform law on `[0, 1]^ι` with the independence copula
  (`weakConv_empiricalCopulaPi_unifCubePi`), with an instance in dimension three.

## Deviations and generality

* The book's Example 3.10.31 is bivariate and assumes the hypotheses of Lemma 3.10.30; here the
  dimension is any finite index type `ι` and the hypotheses on `C` are those of
  `hadamardDiff_copulaMapPi`: `C` continuous on `[0, 1]^ι`, with partial derivatives `Ċ_i` that
  are continuous and bounded where the `i`-th coordinate lies in `(0, 1)`. Continuity of `C` on
  the closed cube and the bound `|Ċ_i| ≤ M` are not hypotheses of the book; for the genuine
  copula (the distribution function of `(F_1(X_1), …, F_d(X_d))`, which `H = C(F)` pins on
  `(0, 1)^ι`) they hold with `M = 1`, a copula being `1`-Lipschitz in each coordinate (this
  implication is not formalized). "Continuous
  marginals" is stated as "the marginals have no atoms" (`P(X_i = t) = 0` for all `t`), which is
  equivalent. The representation `H = C(F_1, …, F_d)` is assumed on `ℝ^ι` (Sklar's theorem for
  continuous marginals, where `C` is the law of `(F_1(X_1), …, F_d(X_d))`); it is extended to
  `ℝ̄^ι` here.
* Distribution functions live on `ℝ̄^ι = ι → EReal` (the book's `ℝ̄²`), as elements of
  `ℓ^∞(ℝ̄^ι)`. The orthant class contains the empty orthant (thresholds `−∞`), whose indicator
  is the zero function; no separate treatment of the edges of `ℝ̄^ι` is needed.
* `empiricalMeasureOr`: the empirical measure with the convention `ℙ_0 = P`, so that `ℍ_n` is
  always in the domain of the copula map; the value at `n = 0` is irrelevant for weak
  convergence along `atTop`.
* Weak convergence is in the sense of Hoffmann-Jørgensen (`WeakConv`) on the canonical i.i.d.
  sample `(canonLaw P, canonSample)`.

## Not formalized

* The representation of the limit as `𝔾_C(φ̇_u)` with
  `φ̇_u(x) = 1{x ≤ u} − Σ_i Ċ_i(u) 1{x_i ≤ u_i}` and its covariance (p. 538, for `d = 2`). The
  limit is identified through the Gaussian marginals of the input limit and the explicit
  continuous linear derivative `copulaDerivPi`.
* The second route of p. 538 (reduction to `(F_1(X_1), …, F_d(X_d))` by the probability integral
  transform).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal symmDiff
section CopulaTangentPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, CompleteLinearOrder (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrderTopology (X i)]
  [∀ i, DenselyOrdered (X i)]
  {F : ∀ i, X i → ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem apply_ordQuantile_eq_pi (hFc : ∀ i, Continuous (F i)) (hF0 : ∀ i, F i ⊥ = 0)
    (hF1 : ∀ i, F i ⊤ = 1) (i : ι) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    F i (ordQuantile (F i) a) = a :=
  apply_ordQuantile_eq (hFc i) (by rw [hF0]; exact ha.1) (by rw [hF1]; exact ha.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The tangent set `copulaTangentPi F` is closed in `ℓ^∞(∏_i X_i)` (for continuous marginals
`F_i` from `⊥ ↦ 0` to `⊤ ↦ 1` with values in `[0, 1]`): a uniform limit of `k_n(F)` is `k(F)`
with `k(w) = h(F_1⁻¹(w_1), …, F_d⁻¹(w_d))` the uniform limit of the `k_n` on `[0, 1]^ι`. -/
theorem isClosed_copulaTangentPi (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) (hF0 : ∀ i, F i ⊥ = 0) (hF1 : ∀ i, F i ⊤ = 1) :
    IsClosed (copulaTangentPi F : Set (LInf (∀ i, X i))) := by
  have hFξ := apply_ordQuantile_eq_pi hFc hF0 hF1
  refine IsSeqClosed.isClosed fun h h₀ hmem hlim => ?_
  have hdep : ∀ x, h₀ x = h₀ fun i => ordQuantile (F i) (F i (x i)) := by
    intro x
    refine tendsto_nhds_unique (tendsto_apply_of_tendsto_linf hlim x) ?_
    refine (tendsto_apply_of_tendsto_linf hlim _).congr fun n => ?_
    obtain ⟨k, -, hk⟩ := hmem n
    rw [hk, hk]
    congr 1
    funext i
    exact hFξ i (hF01 i (x i))
  refine ⟨fun w => h₀ fun i => ordQuantile (F i) (w i), ?_, fun x => hdep x⟩
  refine TendstoUniformlyOn.continuousOn
    (F := fun n w => h n fun i => ordQuantile (F i) (w i)) (p := atTop) ?_
    (Eventually.of_forall fun n => ?_).frequently
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn w _
    rw [Real.dist_eq]
    exact (abs_apply_sub_le h₀ (h n) _).trans_lt (by rw [← dist_eq_norm, dist_comm]; exact hn)
  · obtain ⟨k, hk, hkh⟩ := hmem n
    refine hk.congr fun w hw => ?_
    rw [hkh]
    congr 1
    funext i
    exact hFξ i (mem_piUnitCube.1 hw i)

omit [Fintype ι] [DecidableEq ι] in
/-- **The book's tangent set is contained in `copulaTangentPi F`** (Problem 3.10.17 with the
tangent set of Lemma 3.10.30, p. 535, in dimension `d`): a bounded `h` that is continuous on
`∏_i X_i` and constant on the flats of the marginals (`h(x) = h(x')` whenever
`F_i(x_i) = F_i(x'_i)` for all `i`) is of the form `k(F_1(x_1), …, F_d(x_d))` with `k` continuous
on `[0, 1]^ι`. The book states "constant on the flats" without a formula, and its proof reduces
through the right-continuous quantiles `F₊⁻¹`; for continuous `F_i` the form used here is
equivalent to `h(x) = h(F₊⁻¹(F(x)))` coordinatewise (elementary, not stated separately). -/
theorem mem_copulaTangentPi_of_continuous (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) (hF0 : ∀ i, F i ⊥ = 0) (hF1 : ∀ i, F i ⊤ = 1)
    {h : LInf (∀ i, X i)} (hc : Continuous (⇑h : (∀ i, X i) → ℝ))
    (hflat : ∀ x x' : ∀ i, X i, (∀ i, F i (x i) = F i (x' i)) → h x = h x') :
    h ∈ copulaTangentPi F := by
  have hFξ := apply_ordQuantile_eq_pi hFc hF0 hF1
  refine ⟨fun w => h fun i => ordQuantile (F i) (w i), ?_, fun x =>
    hflat x _ fun i => (hFξ i (hF01 i (x i))).symm⟩
  have hFm : Continuous fun x : (∀ i, X i) => fun i => F i (x i) :=
    continuous_pi fun i => (hFc i).comp (continuous_apply i)
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨(fun x : (∀ i, X i) => fun i => F i (x i)) '' (⇑h ⁻¹' S),
    ((hS.preimage hc).isCompact.image hFm).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwI⟩
    exact ⟨⟨fun i => ordQuantile (F i) (w i), hw,
      funext fun i => hFξ i (mem_piUnitCube.1 hwI i)⟩, hwI⟩
  · rintro ⟨⟨p, hp, hpw⟩, hwI⟩
    refine ⟨?_, hwI⟩
    show h (fun i => ordQuantile (F i) (w i)) ∈ S
    have e : h (fun i => ordQuantile (F i) (w i)) = h p := by
      rw [← hpw]
      exact hflat _ _ fun i => hFξ i (hF01 i (p i))
    rw [e]
    exact hp

omit [Fintype ι] [DecidableEq ι] [∀ i, CompleteLinearOrder (X i)] [∀ i, OrderTopology (X i)]
  [∀ i, DenselyOrdered (X i)] in
/-- The converse of `mem_copulaTangentPi_of_continuous`: an element `k(F)` of the tangent set,
with every `F_i` continuous into `[0, 1]`, is continuous on `∏_i X_i` and constant on the flats
of the marginals. -/
theorem continuous_of_mem_copulaTangentPi (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) {h : LInf (∀ i, X i)} (hh : h ∈ copulaTangentPi F) :
    Continuous (⇑h : (∀ i, X i) → ℝ) ∧
      ∀ x x' : ∀ i, X i, (∀ i, F i (x i) = F i (x' i)) → h x = h x' := by
  obtain ⟨k, hk, hkh⟩ := hh
  refine ⟨?_, fun x x' hx => by rw [hkh, hkh]; congr 1; exact funext hx⟩
  have e : (⇑h : (∀ i, X i) → ℝ) = fun x => k fun i => F i (x i) := funext hkh
  rw [e]
  exact hk.comp_continuous (continuous_pi fun i => (hFc i).comp (continuous_apply i))
    fun x => mem_piUnitCube.2 fun i => hF01 i (x i)

/-- **The derivative at the copula** (the `d`-variate form of the simplification in
Example 3.10.31, p. 538), as a map of functions on `[0, 1]^ι`:
`φ'_C(k)(u) = k(u) − Σ_i Ċ_i(u) k(1, …, 1, u_i, 1, …, 1)` on `(0, 1)^ι`. -/
noncomputable def copulaDerivPiUnit (Cd : ι → (ι → ℝ) → ℝ) (k : (ι → ℝ) → ℝ) :
    LInf (ι → Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => k (fun j => (z j : ℝ)) -
    ∑ i, Cd i (fun j => (z j : ℝ)) * k (update (fun _ => (1 : ℝ)) i (z i : ℝ))

omit [Fintype ι] [∀ i, TopologicalSpace (X i)] [∀ i, OrderTopology (X i)]
  [∀ i, DenselyOrdered (X i)] in
private theorem apply_update_top {F : ∀ i, X i → ℝ} (hF1 : ∀ i, F i ⊤ = 1) (i : ι) (y : X i) :
    (fun j => F j (update (⊤ : ∀ i, X i) i y j)) = update (fun _ => (1 : ℝ)) i (F i y) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hF1 j]

/-- **The `d`-variate simplification of the limit** (Example 3.10.31, p. 538, in dimension
`d`), pathwise: for continuous marginals with `F_i(⊥) = 0` and `F_i(⊤) = 1`,
`φ'_H(k(F)) = φ'_C(k)`, by `F_i(F_i⁻¹(u_i)) = u_i`. Applied to `𝔾_H = 𝔾_C(F)` it gives
`φ'_H(𝔾_H) = φ'_C(𝔾_C)`. -/
theorem copulaDerivPi_eq_copulaDerivPiUnit {Cd : ι → (ι → ℝ) → ℝ}
    (hFc : ∀ i, Continuous (F i)) (hF0 : ∀ i, F i ⊥ = 0) (hF1 : ∀ i, F i ⊤ = 1)
    {h : LInf (∀ i, X i)} {k : (ι → ℝ) → ℝ} (hkh : ∀ x, h x = k fun i => F i (x i)) :
    copulaDerivPi F Cd h = copulaDerivPiUnit Cd k := by
  have hFξ := apply_ordQuantile_eq_pi hFc hF0 hF1
  unfold copulaDerivPi copulaDerivPiUnit
  congr 1
  funext z
  have e1 : (fun i => F i (ordQuantile (F i) (z i : ℝ))) = fun j => (z j : ℝ) :=
    funext fun i => hFξ i (Ioo_subset_Icc_self (z i).2)
  rw [hkh, e1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hkh, apply_update_top hF1, hFξ i (Ioo_subset_Icc_self (z i).2)]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- **Example 3.10.31 in dimension `d`** (the delta method for the `d`-variate empirical copula,
for a general estimator): under the hypotheses of Problem 3.10.17 (`hadamardDiff_copulaMapPi`),
if `r_n(ℍ_n − H) ⇝ L` in `ℓ^∞(∏_i X_i)` for some `r_n → ∞` and estimators `ℍ_n` in the domain,
with `L` tight and almost all its paths in the tangent set `copulaTangentPi F`, then
`r_n(φ(ℍ_n) − φ(H)) − φ'_H(r_n(ℍ_n − H)) → 0` in outer probability and
`r_n(φ(ℍ_n) − φ(H)) ⇝ L ∘ φ'_H⁻¹` in `ℓ^∞((0, 1)^ι)`; `φ(H) = C` on `(0, 1)^ι`
(`copulaMapPi_apply_eq_copula`). For the empirical distribution function of an i.i.d. sample
the input hypotheses are discharged in `weakConv_empiricalCopulaPi`. -/
theorem weakConv_copulaMapPi {H : LInf (∀ i, X i)}
    (hF : ∀ i x, H (update ⊤ i x) = F i x) (hFc : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc (0 : ℝ) 1) (hH : H ∈ copulaDomainPi X)
    (hHC : ∀ x, H x = C fun i => F i (x i)) (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Hn : ∀ n, Ω n → LInf (∀ i, X i)}
    (hHn : ∀ n ω, Hn n ω ∈ copulaDomainPi X) {L : Measure (LInf (∀ i, X i))}
    [IsProbabilityMeasure L] (hconv : WeakConv μ (fun n ω => r n • (Hn n ω - H)) atTop L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (∀ i, X i)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, z ∈ copulaTangentPi F) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (copulaMapPi (Hn n ω) -
      copulaMapPi H) - copulaDerivPi F Cd (r n • (Hn n ω - H))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (copulaMapPi (Hn n ω) - copulaMapPi H)) atTop
      (L.map (copulaDerivPi F Cd)) := by
  have htop : ∀ i, update (⊤ : ∀ i, X i) i ⊤ = ⊤ := fun i => update_eq_self_iff.2 rfl
  have hF0 : ∀ i, F i ⊥ = 0 := fun i => by rw [← hF]; exact hH.1 i
  have hF1 : ∀ i, F i ⊤ = 1 := fun i => by rw [← hF, htop]; exact hH.2
  exact (hadamardDiff_copulaMapPi hF hFc hF01 hH hHC hC hd hc hM).deltaMethod
    (continuous_copulaDerivPi hM) hr hHn hconv
    (exists_isCompact_subset_measure_compl_le
      (isClosed_copulaTangentPi hFc hF01 hF0 hF1) htight hpath)

end CopulaTangentPi

/-! ### The empirical copula in dimension `d`: the input process -/

section ErealOrthant

variable {ι : Type*}

/-- The lower orthant `{u ∈ ℝ^ι : u ≤ s}` with thresholds `s ∈ ℝ̄^ι` (empty if some
`s_j = −∞`). It parallels `extOrthant` (thresholds in `ℝ ∪ {∞}`), with `⊥` added so that the
zero function, the value of a distribution function at the lower edges of `ℝ̄^ι`, is a member
of the class. -/
def erealOrthant (s : ι → EReal) : Set (ι → ℝ) := {u | ∀ j, (u j : EReal) ≤ s j}

/-- The indicators of the orthants `erealOrthant s`, `s ∈ ℝ̄^ι` (including the zero function). -/
noncomputable def erealOrthantClass (ι : Type*) : Set ((ι → ℝ) → ℝ) :=
  range fun s : ι → EReal => (erealOrthant s).indicator 1

/-- `1{· ≤ s}` as a member of `erealOrthantClass ι`. -/
noncomputable def erealOrthantFn (s : ι → EReal) : erealOrthantClass ι := ⟨_, s, rfl⟩

@[simp] theorem coe_erealOrthantFn (s : ι → EReal) :
    ((erealOrthantFn s : erealOrthantClass ι) : (ι → ℝ) → ℝ) = (erealOrthant s).indicator 1 :=
  rfl

/-- The `i`-th marginal distribution function of a measure on `ℝ^ι`, on `ℝ̄`:
`F_i(t) = Q(u_i ≤ t)`. -/
noncomputable def erealMargCdf (Q : Measure (ι → ℝ)) (i : ι) (t : EReal) : ℝ :=
  Q.real {u | (u i : EReal) ≤ t}

private theorem measurableSet_coord_le (i : ι) (a : EReal) :
    MeasurableSet {u : ι → ℝ | (u i : EReal) ≤ a} :=
  measurableSet_le (measurable_coe_real_ereal.comp (measurable_pi_apply i)) measurable_const

theorem measurableSet_erealOrthant [Countable ι] (s : ι → EReal) :
    MeasurableSet (erealOrthant s) := by
  have : erealOrthant s = ⋂ j, {u : ι → ℝ | (u j : EReal) ≤ s j} := by
    ext u; simp [erealOrthant]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_coord_le j (s j)

private theorem abs_indicator_one_le_one_aux {α : Type*} (s : Set α) (u : α) :
    |s.indicator (1 : α → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]; simp
  · rw [indicator_of_notMem hu]; simp

theorem measurable_and_abs_le_one_of_mem_erealOrthantClass [Countable ι] {f : (ι → ℝ) → ℝ}
    (hf : f ∈ erealOrthantClass ι) : Measurable f ∧ ∀ u, |f u| ≤ 1 := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨measurable_one.indicator (measurableSet_erealOrthant s),
    fun u => abs_indicator_one_le_one_aux _ u⟩

theorem erealOrthant_update_top [DecidableEq ι] (i : ι) (t : EReal) :
    erealOrthant (update (⊤ : ι → EReal) i t) = {u | (u i : EReal) ≤ t} := by
  ext u
  simp only [erealOrthant, mem_ofPred_eq]
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst hj
      simpa using h
    · simp [hj]

theorem erealOrthant_top : erealOrthant (⊤ : ι → EReal) = univ := by
  ext u
  simp [erealOrthant]

theorem erealOrthant_coe (x : ι → ℝ) : erealOrthant (fun j => (x j : EReal)) = Iic x := by
  ext u
  simp [erealOrthant, Pi.le_def]

theorem erealMargCdf_mem_Icc (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] (i : ι) (t : EReal) :
    erealMargCdf Q i t ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

@[simp] theorem erealMargCdf_bot (Q : Measure (ι → ℝ)) (i : ι) : erealMargCdf Q i ⊥ = 0 := by
  simp [erealMargCdf]

@[simp] theorem erealMargCdf_top (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] (i : ι) :
    erealMargCdf Q i ⊤ = 1 := by
  simp [erealMargCdf]

/-- **Continuous marginals on `ℝ̄`**: if the `i`-th marginal of `Q` has no atoms, the marginal
distribution function `F_i` is continuous on the extended line `ℝ̄` (with `F_i(−∞) = 0`,
`F_i(∞) = 1`). -/
theorem continuous_erealMargCdf (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q] (i : ι)
    (hatom : ∀ t : ℝ, Q {u | u i = t} = 0) : Continuous (erealMargCdf Q i) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hnull : ∀ᵐ u ∂Q, (u i : EReal) ≠ y := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) (hatom y.toReal)
    simp only [ne_eq, not_not, mem_ofPred_eq] at hu ⊢
    rw [← hu, EReal.toReal_coe]
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 y)
    (measurableSet_coord_le i y) (fun t => measurableSet_coord_le i t) (hnull.mono fun u hu => ?_)
  · exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp h
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · filter_upwards [lt_mem_nhds hlt] with t ht
    exact ⟨fun _ => hlt.le, fun _ => ht.le⟩
  · filter_upwards [gt_mem_nhds hgt] with t ht
    exact ⟨fun h => absurd (h.trans_lt ht) (lt_irrefl _),
      fun h => absurd (h.trans_lt hgt) (lt_irrefl _)⟩

/-- `P(O(s) Δ O(s')) ≤ Σ_i |F_i(s_i) − F_i(s'_i)|` for orthants with thresholds in `ℝ̄^ι`. -/
theorem measure_symmDiff_erealOrthant_le [Fintype ι] (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q]
    (s s' : ι → EReal) :
    Q (erealOrthant s ∆ erealOrthant s') ≤
      ENNReal.ofReal (∑ i, |erealMargCdf Q i (s i) - erealMargCdf Q i (s' i)|) := by
  have hsub : erealOrthant s ∆ erealOrthant s' ⊆
      ⋃ i, {u : ι → ℝ | (u i : EReal) ≤ s i} ∆ {u | (u i : EReal) ≤ s' i} := by
    intro u hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [erealOrthant, mem_ofPred_eq, not_forall] at h1 h2
      obtain ⟨j, hj⟩ := h2
      exact mem_iUnion.2 ⟨j, Or.inl ⟨h1 j, hj⟩⟩
    · simp only [erealOrthant, mem_ofPred_eq, not_forall] at h1 h2
      obtain ⟨j, hj⟩ := h2
      exact mem_iUnion.2 ⟨j, Or.inr ⟨h1 j, hj⟩⟩
  have hA : ∀ i (a b : EReal), Q ({u : ι → ℝ | (u i : EReal) ≤ a} ∆ {u | (u i : EReal) ≤ b}) =
      ENNReal.ofReal |erealMargCdf Q i a - erealMargCdf Q i b| := by
    intro i a b
    simp only [erealMargCdf]
    rcases le_total a b with hab | hab
    · have hs : {u : ι → ℝ | (u i : EReal) ≤ a} ⊆ {u | (u i : EReal) ≤ b} :=
        fun u hu => le_trans hu hab
      rw [symmDiff_of_le hs, ← ofReal_measureReal (measure_ne_top _ _),
        measureReal_sdiff hs (measurableSet_coord_le i a),
        abs_of_nonpos (sub_nonpos.2 (measureReal_mono (μ := Q) hs)), neg_sub]
    · have hs : {u : ι → ℝ | (u i : EReal) ≤ b} ⊆ {u | (u i : EReal) ≤ a} :=
        fun u hu => le_trans hu hab
      rw [symmDiff_of_ge hs, ← ofReal_measureReal (measure_ne_top _ _),
        measureReal_sdiff hs (measurableSet_coord_le i b),
        abs_of_nonneg (sub_nonneg.2 (measureReal_mono (μ := Q) hs))]
  calc _ ≤ Q (⋃ i, {u : ι → ℝ | (u i : EReal) ≤ s i} ∆ {u | (u i : EReal) ≤ s' i}) :=
        measure_mono hsub
    _ ≤ ∑ i, Q ({u : ι → ℝ | (u i : EReal) ≤ s i} ∆ {u | (u i : EReal) ≤ s' i}) :=
        measure_iUnion_fintype_le Q _
    _ = _ := by
        simp_rw [hA]
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]

/-- The `L₂(Q)` distance of two orthant indicators is below `δ` as soon as
`Σ_i |F_i(s_i) − F_i(s'_i)| < δ²`. -/
theorem eLpNorm_erealOrthant_sub_lt [Fintype ι] (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q]
    {s s' : ι → EReal} {δ : ℝ} (hδ : 0 < δ)
    (h : ∑ i, |erealMargCdf Q i (s i) - erealMargCdf Q i (s' i)| < δ ^ 2) :
    eLpNorm ((erealOrthant s).indicator (1 : (ι → ℝ) → ℝ) - (erealOrthant s').indicator 1) 2 Q <
      ENNReal.ofReal δ := by
  rw [eLpNorm_indicator_sub_indicator (measurableSet_erealOrthant s)
    (measurableSet_erealOrthant s') two_ne_zero ENNReal.ofNat_ne_top Q]
  have h2 : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [h2]
  set S := ∑ i, |erealMargCdf Q i (s i) - erealMargCdf Q i (s' i)|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc _ ≤ (ENNReal.ofReal S) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (measure_symmDiff_erealOrthant_le Q s s') (by norm_num)
    _ = ENNReal.ofReal (S ^ (1 / 2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num)
    _ < ENNReal.ofReal δ := by
        refine (ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_
        rw [← Real.sqrt_eq_rpow]
        calc √S < √(δ ^ 2) := Real.sqrt_lt_sqrt hS0 h
          _ = δ := Real.sqrt_sq hδ.le

end ErealOrthant

section ErealOrthantDonsker

variable {ι : Type*} [Fintype ι]

/-- The orthants `erealOrthant s` form a VC-class: they are the preimages of the lower orthants
of `ℝ̄^ι` under the coordinatewise embedding (VC dimension at most `#ι`). -/
theorem isVCClass_range_erealOrthant :
    IsVCClass (range (erealOrthant : (ι → EReal) → Set (ι → ℝ))) := by
  have hvc : IsVCClass (range (lowerOrthant : (ι → EReal) → Set (ι → EReal))) :=
    ⟨Fintype.card ι, fun s hs => card_le_of_shatters_lowerOrthant hs⟩
  have h := hvc.preimage (fun (u : ι → ℝ) j => (u j : EReal))
  convert h using 1
  ext A
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨lowerOrthant s, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩

/-- The indicators of the orthants `erealOrthant s` form a VC-subgraph class. -/
theorem isVCSubgraph_erealOrthantClass : IsVCSubgraph (erealOrthantClass ι) :=
  (isVCSubgraph_indicatorClass isVCClass_range_erealOrthant).mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨erealOrthant s, ⟨s, rfl⟩, rfl⟩)

/-- The countable set of thresholds `{−∞, ∞} ∪ ℚ` in `ℝ̄`. -/
noncomputable def erealRatThreshold : Set EReal := {⊥, ⊤} ∪ range fun q : ℚ => ((q : ℝ) : EReal)

theorem countable_erealRatThreshold : erealRatThreshold.Countable :=
  ((countable_singleton ⊤).insert ⊥).union (countable_range _)

/-- The countable subclass of `erealOrthantClass ι` with thresholds in `({−∞, ∞} ∪ ℚ)^ι`. -/
noncomputable def erealOrthantRatClass (ι : Type*) : Set ((ι → ℝ) → ℝ) :=
  (fun s : ι → EReal => (erealOrthant s).indicator 1) '' {s | ∀ j, s j ∈ erealRatThreshold}

private theorem exists_seq_erealRatThreshold (a : EReal) : ∃ q : ℕ → EReal,
    (∀ m, q m ∈ erealRatThreshold) ∧
      ∀ t : ℝ, ∀ᶠ m in atTop, ((t : EReal) ≤ q m ↔ (t : EReal) ≤ a) := by
  induction a using EReal.rec with
  | bot => exact ⟨fun _ => ⊥, fun _ => by simp [erealRatThreshold],
      fun t => Eventually.of_forall fun m => Iff.rfl⟩
  | top => exact ⟨fun _ => ⊤, fun _ => by simp [erealRatThreshold],
      fun t => Eventually.of_forall fun m => Iff.rfl⟩
  | coe r =>
    obtain ⟨q, hq, hlim⟩ := exists_seq_rat_gt_tendsto r
    refine ⟨fun m => ((q m : ℝ) : EReal), fun m => Or.inr ⟨q m, rfl⟩, fun t => ?_⟩
    simp only [EReal.coe_le_coe_iff]
    by_cases ht : t ≤ r
    · exact Eventually.of_forall fun m => ⟨fun _ => ht, fun _ => ht.trans (hq m).le⟩
    · filter_upwards [hlim.eventually (gt_mem_nhds (not_le.1 ht))] with m hm
      exact ⟨fun h => absurd (h.trans_lt hm) (lt_irrefl _), fun h => absurd h ht⟩

private theorem exists_seq_erealOrthantRat_tendsto (s : ι → EReal) :
    ∃ g : ℕ → (ι → ℝ) → ℝ, (∀ m, g m ∈ erealOrthantRatClass ι) ∧
      ∀ u, Tendsto (fun m => g m u) atTop (𝓝 ((erealOrthant s).indicator 1 u)) := by
  choose q hqR hq using fun j => exists_seq_erealRatThreshold (s j)
  refine ⟨fun m => (erealOrthant fun j => q j m).indicator 1,
    fun m => ⟨fun j => q j m, fun j => hqR j m, rfl⟩, fun u => tendsto_const_nhds.congr' ?_⟩
  have hall : ∀ᶠ m in atTop, ∀ j, ((u j : EReal) ≤ q j m ↔ (u j : EReal) ≤ s j) :=
    eventually_all.2 fun j => hq j (u j)
  filter_upwards [hall] with m hm
  have hmem : u ∈ erealOrthant (fun j => q j m) ↔ u ∈ erealOrthant s := forall_congr' hm
  by_cases hu : u ∈ erealOrthant s
  · rw [indicator_of_mem hu, indicator_of_mem (hmem.2 hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hmem.1 h))]

/-- The orthant indicators with thresholds in `ℝ̄^ι` are pointwise separable (with empty null
sets) by the thresholds in `({−∞, ∞} ∪ ℚ)^ι`. -/
theorem isPointwiseSeparable_erealOrthantClass (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q] :
    IsPointwiseSeparable Q (erealOrthantClass ι) (erealOrthantRatClass ι) := by
  refine isPointwiseSeparable_of_forall ?_
    ((countable_pi fun _ => countable_erealRatThreshold).image _) ?_
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨s, rfl⟩
  rintro f ⟨s, rfl⟩
  obtain ⟨g, hg, hpt⟩ := exists_seq_erealOrthantRat_tendsto s
  have hgf : ∀ m, g m ∈ erealOrthantClass ι := fun m => by
    obtain ⟨q, -, hq⟩ := hg m
    exact ⟨_, hq⟩
  refine ⟨g, hg, ?_, hpt⟩
  refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => 2) (memLp_const 2)
    (fun m => (measurable_and_abs_le_one_of_mem_erealOrthantClass (hgf m)).1)
    (measurable_one.indicator (measurableSet_erealOrthant s)) (fun m u => ?_) hpt
  have h1 := (measurable_and_abs_le_one_of_mem_erealOrthantClass (hgf m)).2 u
  have h2 := abs_indicator_one_le_one_aux (erealOrthant s) u
  exact (abs_sub _ _).trans (by linarith)

/-- **The orthant indicators with thresholds in `ℝ̄^ι` are `Q`-Donsker** (`L₂(Q)` form) for every
probability measure `Q` on `ℝ^ι`: VC, pointwise separable, envelope `1` (Theorem 2.5.2 with the
`P F² < ∞` case of Theorem 2.6.8, `isDonskerL2_of_vc`). -/
theorem isDonskerL2_erealOrthantClass (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] :
    IsDonskerL2 Q (erealOrthantClass ι) :=
  isDonskerL2_of_vc isVCSubgraph_erealOrthantClass
    (fun _ hf => (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).1) measurable_const
    (fun _ hf u => (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).2 u) (memLp_const 1)
    (isPointwiseSeparable_erealOrthantClass Q)

instance : Nonempty (erealOrthantClass ι) := ⟨erealOrthantFn ⊤⟩

end ErealOrthantDonsker

section ErealCdfPi

variable {ι : Type*} [Fintype ι]

/-- The distribution function of a measure `Q` on `ℝ^ι`, on `ℝ̄^ι`:
`H(s) = Q(u ≤ s)`, as an element of `ℓ^∞(ℝ̄^ι)`. -/
noncomputable def erealCdfPi (Q : Measure (ι → ℝ)) : LInf (ι → EReal) :=
  linfOfFun fun s => Q.real (erealOrthant s)

omit [Fintype ι] in
theorem erealCdfPi_apply (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] (s : ι → EReal) :
    erealCdfPi Q s = Q.real (erealOrthant s) :=
  linfOfFun_apply (M := 1) (fun s => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) s

omit [Fintype ι] in
/-- The `i`-th marginal of `erealCdfPi Q` (in the sense of `copulaMargPi`) is `F_i`. -/
theorem erealCdfPi_update_top [DecidableEq ι] (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (i : ι) (t : EReal) : erealCdfPi Q (update ⊤ i t) = erealMargCdf Q i t := by
  rw [erealCdfPi_apply, erealOrthant_update_top]
  rfl

omit [Fintype ι] in
/-- The distribution function of a probability measure lies in the domain of the copula map. -/
theorem erealCdfPi_mem_copulaDomainPi [DecidableEq ι] (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q] : erealCdfPi Q ∈ copulaDomainPi fun _ : ι => EReal :=
  ⟨fun i => by rw [erealCdfPi_update_top, erealMargCdf_bot],
    by rw [erealCdfPi_apply, erealOrthant_top]; simp⟩

omit [Fintype ι] in
/-- **The copula map at a distribution function** (display (3.10.29), p. 534, in dimension `d`):
`φ(H_Q)(u) = Q(u' ≤ (F_1⁻¹(u_1), …, F_d⁻¹(u_d)))` with the left-continuous marginal quantiles. For
the empirical measure of a sample this is the empirical copula `ℂ_n(u) = ℍ_n(𝔽_n⁻¹(u))` of
Example 3.10.31. -/
theorem copulaMapPi_erealCdfPi_apply [DecidableEq ι] (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q] (z : ι → Ioo (0 : ℝ) 1) :
    copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi Q) z =
      Q.real (erealOrthant fun i => ordQuantile (erealMargCdf Q i) (z i)) := by
  rw [copulaMapPi_apply, erealCdfPi_apply]
  congr 3
  funext i
  congr 1
  funext t
  exact erealCdfPi_update_top Q i t

/-- The empirical measure `ℙ_n` of the first `n` coordinates of `ω`, with the convention
`ℙ_0 = P`, so that it is always a probability measure. The value at `n = 0` plays no role,
since weak convergence is along `atTop`. It generalizes `empMeasureOr`
(which needs an inner product space) to any measurable space. -/
noncomputable def empiricalMeasureOr {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (n : ℕ)
    (ω : ℕ → 𝒳) : Measure 𝒳 :=
  if 0 < n then empiricalMeasure (fun i : Fin n => ω i) else P

instance {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ)
    (ω : ℕ → 𝒳) : IsProbabilityMeasure (empiricalMeasureOr P n ω) := by
  unfold empiricalMeasureOr
  split_ifs with hn
  · exact isProbabilityMeasure_empiricalMeasure _ hn
  · infer_instance

/-- The empirical process on the orthant indicators, reindexed by `ℝ̄^ι`, is `√n(ℍ_n − H)` as an
element of `ℓ^∞(ℝ̄^ι)`. -/
theorem lInfPrecomp_erealOrthantFn_empProcLInf (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {G : (ι → ℝ) → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ erealOrthantClass ι, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ι → ℝ) :
    lInfPrecomp erealOrthantFn (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) =
      Real.sqrt n • (erealCdfPi (empiricalMeasureOr P n ω) - erealCdfPi P) := by
  refine lp.ext (funext fun s => ?_)
  have hO := measurableSet_erealOrthant s
  simp only [lInfPrecomp_apply, empProcLInf_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, coe_erealOrthantFn, erealCdfPi_apply]
  rw [empProc_eq_sqrt_mul, integral_indicator_one hO]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have e : (n : ℝ)⁻¹ * ∑ i : Fin n, (erealOrthant s).indicator (1 : (ι → ℝ) → ℝ)
      (canonSample i ω) = (empiricalMeasureOr P n ω).real (erealOrthant s) := by
    have hP : empiricalMeasureOr P n ω = empiricalMeasure (fun i : Fin n => ω i) := by
      simp [empiricalMeasureOr, hn]
    rw [hP, ← integral_indicator_one hO, integral_empiricalMeasure _
      (measurable_one.indicator hO)]
    rfl
  rw [e]

/-- **`L₂(P)`-uniformly continuous paths lie in the tangent set of the copula map**: for a law
`Q` on `ℝ^ι` with atomless marginals, if `|z(f) − z(g)| ≤ ε` whenever `‖f − g‖_{Q,2} < δ(ε)` on
the orthant indicators, then `s ↦ z(1{· ≤ s})` is `k(F_1(s_1), …, F_d(s_d))` with `k` continuous
on `[0, 1]^ι`. -/
theorem mem_copulaTangentPi_of_l2 [DecidableEq ι] (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (hatom : ∀ i (t : ℝ), Q {u | u i = t} = 0) {z : LInf (erealOrthantClass ι)}
    (hz : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : erealOrthantClass ι,
      eLpNorm ((s : (ι → ℝ) → ℝ) - (t : (ι → ℝ) → ℝ)) 2 Q < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    lInfPrecomp erealOrthantFn z ∈ copulaTangentPi (X := fun _ : ι => EReal) (erealMargCdf Q) := by
  set F := erealMargCdf Q
  have hFξ : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, F i (ordQuantile (F i) a) = a := fun i a ha =>
    apply_ordQuantile_eq (continuous_erealMargCdf Q i (hatom i))
      (by rw [erealMargCdf_bot]; exact ha.1) (by rw [erealMargCdf_top]; exact ha.2)
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s s' : ι → EReal,
      ∑ i, |F i (s i) - F i (s' i)| < η → |z (erealOrthantFn s) - z (erealOrthantFn s')| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδz⟩ := hz ε hε
    exact ⟨δ ^ 2, by positivity, fun s s' h => hδz _ _ (eLpNorm_erealOrthant_sub_lt Q hδ h)⟩
  refine ⟨fun w => z (erealOrthantFn fun i => ordQuantile (F i) (w i)), ?_, fun x => ?_⟩
  · rw [Metric.continuousOn_iff]
    intro w hw ε hε
    obtain ⟨η, hη, hηz⟩ := hclose (ε / 2) (half_pos hε)
    have hc0 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    refine ⟨η / (Fintype.card ι + 1), by positivity, fun w' hw' hd => ?_⟩
    rw [Real.dist_eq]
    refine (hηz _ _ ?_).trans_lt (half_lt_self hε)
    calc ∑ i, |F i (ordQuantile (F i) (w' i)) - F i (ordQuantile (F i) (w i))|
        = ∑ i, |w' i - w i| := Finset.sum_congr rfl fun i _ => by
          rw [hFξ i _ (mem_piUnitCube.1 hw' i), hFξ i _ (mem_piUnitCube.1 hw i)]
      _ ≤ ∑ _i : ι, dist w' w := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist w' w i
      _ = Fintype.card ι * dist w' w := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * (η / (Fintype.card ι + 1)) :=
          mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ hc0]
          nlinarith
  · show z (erealOrthantFn x) = z (erealOrthantFn fun i => ordQuantile (F i) (F i (x i)))
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨η, hη, hηz⟩ := hclose ε hε
    rw [Real.dist_eq]
    refine hηz _ _ ?_
    rw [Finset.sum_eq_zero fun i _ => by
      rw [hFξ i _ (erealMargCdf_mem_Icc Q i (x i)), sub_self, abs_zero]]
    exact hη

/-- **Sklar's representation on `ℝ̄^ι`**: if `Q(u ≤ x) = C(F_1(x_1), …, F_d(x_d))` for all
`x ∈ ℝ^ι` and `C` is continuous on `[0, 1]^ι`, then the same holds for all `x ∈ ℝ̄^ι` (by monotone
limits in the infinite coordinates). -/
theorem erealCdfPi_eq_comp_of_Iic (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    {C : (ι → ℝ) → ℝ} (hC : ContinuousOn C (piUnitCube ι))
    (hHC : ∀ x : ι → ℝ, Q.real (Iic x) = C fun i => Q.real {u | u i ≤ x i}) (x : ι → EReal) :
    erealCdfPi Q x = C fun i => erealMargCdf Q i (x i) := by
  classical
  rw [erealCdfPi_apply]
  let c : ℕ → EReal → ℝ := fun n a => if a = ⊤ then n else if a = ⊥ then -n else a.toReal
  have hev : ∀ (a : EReal) (t : ℝ), ∀ᶠ n in atTop, ((t : EReal) ≤ (c n a : EReal) ↔
      (t : EReal) ≤ a) := by
    intro a t
    induction a using EReal.rec with
    | bot =>
      obtain ⟨N, hN⟩ := exists_nat_gt (-t)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hbt : (⊥ : EReal) ≠ ⊤ := bot_ne_top
      simp only [c, hbt, ite_false, ite_true, EReal.coe_le_coe_iff, le_bot_iff,
        EReal.coe_ne_bot, iff_false, not_le]
      linarith
    | top =>
      obtain ⟨N, hN⟩ := exists_nat_ge t
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [c, ite_true, EReal.coe_le_coe_iff, le_top, iff_true]
      linarith
    | coe r => exact Eventually.of_forall fun n => by simp [c]
  have hlim : ∀ (A : ℕ → Set (ι → ℝ)) (B : Set (ι → ℝ)), (∀ n, MeasurableSet (A n)) →
      (∀ u, ∀ᶠ n in atTop, u ∈ A n ↔ u ∈ B) →
      Tendsto (fun n => Q.real (A n)) atTop (𝓝 (Q.real B)) := by
    intro A B hA h
    have hB : MeasurableSet B := measurableSet_of_tendsto_indicator atTop hA h
    exact (ENNReal.tendsto_toReal (measure_ne_top Q B)).comp
      (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop Q hA h)
  have hL : Tendsto (fun n => Q.real (erealOrthant fun i => (c n (x i) : EReal))) atTop
      (𝓝 (Q.real (erealOrthant x))) :=
    hlim _ _ (fun n => measurableSet_erealOrthant _) fun u => by
      filter_upwards [eventually_all.2 fun i => hev (x i) (u i)] with n hn
      exact forall_congr' hn
  have hF : ∀ i, Tendsto (fun n => erealMargCdf Q i (c n (x i))) atTop
      (𝓝 (erealMargCdf Q i (x i))) := fun i =>
    hlim _ _ (fun n => measurableSet_le (measurable_coe_real_ereal.comp (measurable_pi_apply i))
      measurable_const) fun u => hev (x i) (u i)
  have hR : Tendsto (fun n => C fun i => erealMargCdf Q i (c n (x i))) atTop
      (𝓝 (C fun i => erealMargCdf Q i (x i))) :=
    (hC _ (mem_piUnitCube.2 fun i => erealMargCdf_mem_Icc Q i (x i))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 hF, Eventually.of_forall fun n =>
        mem_piUnitCube.2 fun i => erealMargCdf_mem_Icc Q i _⟩)
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  rw [erealOrthant_coe, hHC]
  simp only [erealMargCdf, EReal.coe_le_coe_iff]

end ErealCdfPi

/-! ### Example 3.10.31 in dimension `d`, end to end -/

section EmpiricalCopulaPi

open ProbabilityTheory
open scoped BoundedContinuousFunction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ}
  {M : ℝ}

/-- **The empirical central limit theorem on `ℝ̄^ι` with paths in the copula tangent set** (the
input of Example 3.10.31 in dimension `d`): for i.i.d. observations with any law `P` on `ℝ^ι`
whose marginals have no atoms (the canonical sample under `canonLaw P`),
`√n(ℍ_n − H) ⇝ L = ν ∘ Ψ⁻¹` in `ℓ^∞(ℝ̄^ι)`, with `ℍ_n`, `H` the empirical and true distribution
functions on `ℝ̄^ι`, `ν` the limit of the empirical process on the orthant indicators (a tight
Borel law with centered Gaussian marginals of covariance `cov(1{X ≤ s}, 1{X ≤ t})`, i.e. the
`P`-Brownian bridge) and `Ψ = lInfPrecomp erealOrthantFn`. The limit `L` is tight, and almost
all its paths are of the form `k(F_1, …, F_d)` with `k` continuous on `[0, 1]^ι`. -/
theorem weakConv_erealCdfPi_empirical (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0) :
    ∃ L : Measure (LInf (ι → EReal)),
      (∃ ν : Measure (LInf (erealOrthantClass ι)), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → erealOrthantClass ι) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : (ι → ℝ) → ℝ)))) ∧
        L = ν.map (lInfPrecomp erealOrthantFn)) ∧
      IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (ι → EReal)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ L K) ∧
      (∀ᵐ h ∂L, h ∈ copulaTangentPi (X := fun _ : ι => EReal) (erealMargCdf P)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (erealCdfPi (empiricalMeasureOr P n ω) - erealCdfPi P))
        atTop L := by
  have hGi : Integrable (fun _ : ι → ℝ => (1 : ℝ)) P := integrable_const 1
  have hG : ∀ f ∈ erealOrthantClass ι, ∀ z, |f z| ≤ (fun _ : ι → ℝ => (1 : ℝ)) z :=
    fun _ hf z => (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).2 z
  have hFm : ∀ f ∈ erealOrthantClass ι, Measurable f :=
    fun _ hf => (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).1
  have hD := isDonskerL2_erealOrthantClass P
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := hD.exists_weakConv hFm hGi hG
  have hΨ : Continuous (lInfPrecomp (erealOrthantFn (ι := ι))) := continuous_lInfPrecomp _
  have hmap := map_canonSample P 0
  have hGi' : Integrable (fun _ : ι → ℝ => (1 : ℝ)) ((canonLaw P).map (canonSample 0)) := by
    rw [hmap]; exact hGi
  have hw' : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf
      ((canonLaw P).map (canonSample 0)) hGi' hG (fun i : Fin n => canonSample i ω)) atTop ν := by
    have heq : (fun (n : ℕ) (ω : ℕ → ι → ℝ) => empProcLInf ((canonLaw P).map (canonSample 0))
        hGi' hG (fun i : Fin n => canonSample i ω)) =
        fun (n : ℕ) ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω) := by
      funext n ω
      ext f
      simp [hmap]
    rw [heq]; exact hw
  have huc := ae_uniformContinuous_empProcLInf_limit hGi' hG (by rw [hmap]; exact hD.1)
    (by rw [hmap]; exact hD.2.2) hw'
  rw [hmap] at huc
  have hL : IsProbabilityMeasure (ν.map (lInfPrecomp erealOrthantFn)) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν
  refine ⟨ν.map (lInfPrecomp erealOrthantFn), ⟨ν, hν, hmarg, rfl⟩, hL,
    isTight_map_of_continuous htight hΨ, ?_, ?_⟩
  · refine (ae_map_iff hΨ.aemeasurable ?_).2 ?_
    · exact (isClosed_copulaTangentPi (fun i => continuous_erealMargCdf P i (hatom i))
        (fun i => erealMargCdf_mem_Icc P i) (fun i => erealMargCdf_bot P i)
        (fun i => erealMargCdf_top P i)).measurableSet
    exact huc.mono fun z hz => mem_copulaTangentPi_of_l2 P hatom hz
  · have h := hw.map hΨ
    have heq : (fun (n : ℕ) (ω : ℕ → ι → ℝ) =>
        lInfPrecomp erealOrthantFn (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))) =
        fun (n : ℕ) ω => Real.sqrt n • (erealCdfPi (empiricalMeasureOr P n ω) - erealCdfPi P) := by
      funext n ω
      exact lInfPrecomp_erealOrthantFn_empProcLInf P hGi hG n ω
    rwa [heq] at h

/-- **Example 3.10.31 in dimension `d`, end to end** (the empirical copula; vdV&W (2023),
pp. 537–538, with Problem 3.10.17, p. 548): let `X_1, X_2, …` be i.i.d. on `ℝ^ι` with law `P`
whose marginals `F_i` have no atoms, and let `H(x) = P(X ≤ x) = C(F_1(x_1), …, F_d(x_d))` for
`x ∈ ℝ^ι` with `C` and its partial derivatives `Ċ_i` satisfying the hypotheses of
Problem 3.10.17 (`hadamardDiff_copulaMapPi`; continuity of `C` on the closed cube and
`|Ċ_i| ≤ M` are not book hypotheses, but hold with `M = 1` for the genuine copula, which
`hHC` pins on `(0, 1)^ι`; not formalized). With `ℍ_n` the empirical distribution function on
`ℝ̄^ι` and `ℂ_n = φ(ℍ_n) = ℍ_n(𝔽_{n1}⁻¹, …, 𝔽_{nd}⁻¹)` the empirical copula
(`copulaMapPi_erealCdfPi_apply`), `φ(H) = C` on `(0, 1)^ι`,
`√n(ℂ_n − C) − φ'_H(√n(ℍ_n − H)) → 0` in outer probability and `√n(ℂ_n − C) ⇝ L ∘ φ'_H⁻¹` in
`ℓ^∞((0, 1)^ι)`, where `L` is the limit of `√n(ℍ_n − H)` of `weakConv_erealCdfPi_empirical`
(the image of the `P`-Brownian bridge on the orthant indicators). The limit
`φ'_H(𝔾_H)` equals `φ'_C(k)` pathwise when `𝔾_H = k(F)` (`copulaDerivPi_eq_copulaDerivPiUnit`). -/
theorem weakConv_empiricalCopulaPi (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0)
    (hHC : ∀ x : ι → ℝ, P.real (Iic x) = C fun i => P.real {u | u i ≤ x i})
    (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M) :
    (∀ z : ι → Ioo (0 : ℝ) 1,
      copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi P) z = C fun i => (z i : ℝ)) ∧
    ∃ L : Measure (LInf (ι → EReal)),
      (∃ ν : Measure (LInf (erealOrthantClass ι)), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → erealOrthantClass ι) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : (ι → ℝ) → ℝ)))) ∧
        L = ν.map (lInfPrecomp erealOrthantFn)) ∧
      IsProbabilityMeasure L ∧
      (∀ᵐ h ∂L, h ∈ copulaTangentPi (X := fun _ : ι => EReal) (erealMargCdf P)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (erealCdfPi (empiricalMeasureOr P n ω) - erealCdfPi P))
        atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε < ‖Real.sqrt n •
        (copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasureOr P n ω)) -
          copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi P)) -
        copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf P) Cd
          (Real.sqrt n • (erealCdfPi (empiricalMeasureOr P n ω) - erealCdfPi P))‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasureOr P n ω)) -
            copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi P))) atTop
        (L.map (copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf P) Cd)) := by
  have hFc : ∀ i, Continuous (erealMargCdf P i) := fun i => continuous_erealMargCdf P i (hatom i)
  have hHC' : ∀ x : ι → EReal, erealCdfPi P x = C fun i => erealMargCdf P i (x i) :=
    erealCdfPi_eq_comp_of_Iic P hC hHC
  obtain ⟨L, hνL, hL, htight, hpath, hconv⟩ := weakConv_erealCdfPi_empirical P hatom
  refine ⟨copulaMapPi_apply_eq_copula (erealCdfPi_update_top P) hFc
    (erealCdfPi_mem_copulaDomainPi P) hHC', L, hνL, hL, hpath, hconv, ?_⟩
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact weakConv_copulaMapPi (erealCdfPi_update_top P) hFc (erealMargCdf_mem_Icc P)
    (erealCdfPi_mem_copulaDomainPi P) hHC' hC hd hc hM hr
    (fun n ω => erealCdfPi_mem_copulaDomainPi _) hconv htight hpath

end EmpiricalCopulaPi

/-! ### Non-vacuity: the uniform law on `[0, 1]^ι` with the independence copula -/

section EmpiricalCopulaPiExample

open ProbabilityTheory
open scoped BoundedContinuousFunction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform law on the cube `[0, 1]^ι`. -/
noncomputable abbrev unifCubePi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => unifUnitIcc

omit [Fintype ι] in
private theorem unifCubePi_preimage_eval [Fintype ι] (i : ι) {S : Set ℝ} (hS : MeasurableSet S) :
    unifCubePi ι ((fun u : ι → ℝ => u i) ⁻¹' S) = unifUnitIcc S := by
  have h := Measure.pi_map_eval (μ := fun _ : ι => unifUnitIcc) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  rw [← Measure.map_apply (measurable_pi_apply i) hS]
  exact congrArg (fun m : Measure ℝ => m S) h

/-- The marginals of the uniform law on the cube have no atoms. -/
theorem unifCubePi_coord_eq (i : ι) (t : ℝ) : unifCubePi ι {u | u i = t} = 0 := by
  have : {u : ι → ℝ | u i = t} = (fun u : ι → ℝ => u i) ⁻¹' {t} := rfl
  rw [this, unifCubePi_preimage_eval i (measurableSet_singleton t),
    Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- The uniform law on the cube has the independence copula: `H(x) = ∏_i F_i(x_i)`. -/
theorem unifCubePi_Iic (x : ι → ℝ) :
    (unifCubePi ι).real (Iic x) = ∏ i, (unifCubePi ι).real {u | u i ≤ x i} := by
  simp only [measureReal_def]
  rw [← Set.pi_univ_Iic, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : {u : ι → ℝ | u i ≤ x i} = (fun u : ι → ℝ => u i) ⁻¹' Iic (x i) := rfl
  rw [this, unifCubePi_preimage_eval i measurableSet_Iic]

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_prod_erase_le_one [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    (hw : w ∈ piUnitCube ι) (i : ι) : |∏ j ∈ Finset.univ \ {i}, w j| ≤ 1 := by
  have hw' := mem_piUnitCube.1 hw
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hw' j).1)]
  exact Finset.prod_le_one₀ (fun j _ => (hw' j).1) fun j _ => (hw' j).2

private theorem hasDerivAt_prod_update (i : ι) (w : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∏ j, update w i s j) (∏ j ∈ Finset.univ \ {i}, update w i s j) s := by
  have e1 : (fun s => ∏ j, update w i s j) = fun s => s * ∏ j ∈ Finset.univ \ {i}, w j := by
    funext s; exact Finset.prod_update_of_mem (Finset.mem_univ i) w s
  have e2 : ∏ j ∈ Finset.univ \ {i}, update w i s j = ∏ j ∈ Finset.univ \ {i}, w j :=
    Finset.prod_update_of_notMem (by simp) w s
  rw [e1, e2]
  simpa using (hasDerivAt_id s).mul_const (∏ j ∈ Finset.univ \ {i}, w j)

/-- **Non-vacuity of `weakConv_empiricalCopulaPi`**: the uniform law on `[0, 1]^ι` (marginals
without atoms), with the independence copula `C(w) = ∏_i w_i` and `Ċ_i(w) = ∏_{j ≠ i} w_j`. The
limit of `√n(ℂ_n − C)` is the image of the uniform Brownian bridge on the orthants. For
`d = 2` the book identifies it as a "completely tucked" Brownian sheet with covariance
`(s ∧ u − su)(t ∧ v − tv)` (p. 538); that identification and its covariance are not
formalized. -/
theorem weakConv_empiricalCopulaPi_unifCubePi :
    (∀ z : ι → Ioo (0 : ℝ) 1, copulaMapPi (X := fun _ : ι => EReal)
      (erealCdfPi (unifCubePi ι)) z = ∏ i, (z i : ℝ)) ∧
    ∃ L : Measure (LInf (ι → EReal)),
      (∃ ν : Measure (LInf (erealOrthantClass ι)), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → erealOrthantClass ι) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw (unifCubePi ι)) canonSample
              fun j => (φ j : (ι → ℝ) → ℝ)))) ∧
        L = ν.map (lInfPrecomp erealOrthantFn)) ∧
      IsProbabilityMeasure L ∧
      (∀ᵐ h ∂L, h ∈ copulaTangentPi (X := fun _ : ι => EReal) (erealMargCdf (unifCubePi ι))) ∧
      WeakConv (fun _ : ℕ => canonLaw (unifCubePi ι))
        (fun n ω => Real.sqrt n • (erealCdfPi (empiricalMeasureOr (unifCubePi ι) n ω) -
          erealCdfPi (unifCubePi ι))) atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw (unifCubePi ι) {ω | ε < ‖Real.sqrt n •
        (copulaMapPi (X := fun _ : ι => EReal)
            (erealCdfPi (empiricalMeasureOr (unifCubePi ι) n ω)) -
          copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (unifCubePi ι))) -
        copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf (unifCubePi ι))
          (fun i w => ∏ j ∈ Finset.univ \ {i}, w j)
          (Real.sqrt n • (erealCdfPi (empiricalMeasureOr (unifCubePi ι) n ω) -
            erealCdfPi (unifCubePi ι)))‖}) atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw (unifCubePi ι))
        (fun n ω => Real.sqrt n •
          (copulaMapPi (X := fun _ : ι => EReal)
              (erealCdfPi (empiricalMeasureOr (unifCubePi ι) n ω)) -
            copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (unifCubePi ι)))) atTop
        (L.map (copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf (unifCubePi ι))
          fun i w => ∏ j ∈ Finset.univ \ {i}, w j)) :=
  weakConv_empiricalCopulaPi (C := fun w => ∏ j, w j) (M := 1) (unifCubePi ι)
    unifCubePi_coord_eq unifCubePi_Iic
    (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn
    (fun i w _ s _ => hasDerivAt_prod_update i w s)
    (fun _ => (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn)
    (fun i w hw _ => abs_prod_erase_le_one w hw i)

/-- The end-to-end theorem in dimension three: for the uniform law on `[0, 1]³`,
`√n(ℂ_n − C) ⇝ L ∘ φ'_H⁻¹` with `L` the image of the limit `ν` of the empirical process on the
orthant indicators (Gaussian marginals with the indicator covariances). -/
example : ∃ L : Measure (LInf (Fin 3 → EReal)),
    (∃ ν : Measure (LInf (erealOrthantClass (Fin 3))), IsProbabilityMeasure ν ∧
      (∀ k (φ : Fin k → erealOrthantClass (Fin 3)) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (empiricalCovMatrix (canonLaw (unifCubePi (Fin 3))) canonSample
            fun j => (φ j : (Fin 3 → ℝ) → ℝ)))) ∧
      L = ν.map (lInfPrecomp erealOrthantFn)) ∧
    WeakConv (fun _ : ℕ => canonLaw (unifCubePi (Fin 3)))
      (fun n ω => Real.sqrt n •
        (copulaMapPi (X := fun _ : Fin 3 => EReal)
            (erealCdfPi (empiricalMeasureOr (unifCubePi (Fin 3)) n ω)) -
          copulaMapPi (X := fun _ : Fin 3 => EReal) (erealCdfPi (unifCubePi (Fin 3))))) atTop
      (L.map (copulaDerivPi (X := fun _ : Fin 3 => EReal) (erealMargCdf (unifCubePi (Fin 3)))
        fun i w => ∏ j ∈ Finset.univ \ {i}, w j)) := by
  obtain ⟨-, L, hν, -, -, -, -, h⟩ := weakConv_empiricalCopulaPi_unifCubePi (ι := Fin 3)
  exact ⟨L, hν, h⟩

end EmpiricalCopulaPiExample

end EmpiricalProcess
