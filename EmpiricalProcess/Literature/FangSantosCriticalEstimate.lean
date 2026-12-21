/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosCritical
import EmpiricalProcess.Literature.FangSantosLocal
import EmpiricalProcess.Literature.FangSantosDerivEstimator
import EmpiricalProcess.Literature.FangSantosQuantileThreshold

/-!
# Fang and Santos (2019): estimating the critical value `c⋆`

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 3.4.2 (p. 396, critical values when `φ'` is not convex), Example 2.2
(cont.) of Section 3.4.3 (p. 397, the critical value `c⋆` for the test of (37)), Assumption 4
(p. 389, display (23)), Theorem 3.2 (p. 390), the pre-test (26) (p. 391) and the derivative
estimator (28) (p. 392); Supplementary Appendix, §S.4.2: (28) and Lemma S.4.4 (p. 30),
displays (S.144)–(S.147) (pp. 30–31), and the sentence "A consistent estimator for `c⋆` may be
obtained by appropriately modifying `φ̂'_n`".

## Setting

For a scalar `φ`, the test of `H₀ : φ(θ(P)) ≥ c₀` rejects when `r_n(φ(θ̂_n) − c₀)` is below a
critical value. Without convexity of `φ'`, the paper bounds the local limit
`φ'(G₀ + θ') − φ'(θ')` from below by a functional `W_A(G₀)` depending on an unknown set `A`
(display (S.146)) and requires `P(W_A(G₀) < c⋆) ≤ α` for every `A`. The paper does not say how
`c⋆` is estimated beyond the sentence quoted above. This file makes that sentence precise: for a
finite family of candidate functionals `W_v`, `v ∈ V`, each `W_v` is estimated by a modification
`Ŵ_{n,v}` of the derivative estimator, its law by the bootstrap `Ŵ_{n,v}(r_n(θ̂*_n − θ̂_n))` (as in
Theorem 3.2), and `c⋆` by the smallest of the bootstrap `α`-quantiles,
`ĉ_n = min_{v ∈ V} q̂_{n,v}`.

## Main results

* `tendsto_measure_abs_inf'_genInv_sub` — **consistency of `ĉ_n`**: if the conditional laws are
  consistent (bounded Lipschitz distance, outer probability) and each limit law has a unique
  `α`-quantile `q_v`, then `ĉ_n → c⋆ = min_{v ∈ V} q_v` in outer probability.
* `HadamardDirDiff.limsup_lowerRejection_local_le_of_tendsto` — the local size bound of
  `HadamardDirDiff.limsup_lowerRejection_local_le` with a random critical value that is
  asymptotically at most `c`: `limsup P*(r_n(φ(θ̂_n) − c₀) < ĉ_n) ≤ P(W(G₀) ≤ c)`.
* `HadamardDirDiff.limsup_lowerRejection_local_le_inf'_genInv` — **the assembled general
  result**: Theorem 3.2 for each `Ŵ_{·,v}`, consistency of `ĉ_n`, and local size
  `limsup P*(reject) ≤ P(W_{v₀}(G₀) ≤ c⋆)` for the `v₀` whose `W_{v₀}` bounds the increment.
  `measure_Iic_le_ofReal_of_forall_sub_lt` turns this into `≤ α`.
* Example 2.2: `intervalRegLowerDerivEst` — the estimator `Ŵ_{n,v}` of the functional `W_v` of
  (S.146) with `A_v = {z : b₀'z = 0, v'z > 0}` (the pre-test of (28) decides the regime of
  `b₀'Z_i`); `derivEstConsistent_intervalRegLowerDerivEst` — it satisfies Assumption 4 under
  the conditions of `derivEstConsistent_intervalRegDerivEst` (pairwise i.i.d. sample,
  `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`, `r_n(b̂_n − b₀) = O_P(1)`, `κ_n → ∞`, `κ_n/r_n → 0`);
  `continuous_intervalRegLowerDeriv`; and
  `intervalRegression_limsup_lowerRejection_local_le_inf'_genInv` — the test of (37) with the
  estimated critical value controls local size.
* Non-vacuity: `intervalRegression_limsup_lowerRejection_inf'_genInv_example` — a one-point
  design with a kink (`P(b₀'Z = 0) = 1`, non-linear derivative (15)), two genuinely different
  functionals `W_v` (`V = {−1, 1}`), the estimators `Ŵ_{n,v}` with a data-dependent `b̂_n`, and
  every hypothesis discharged; the estimated critical value `ĉ_n` is random (it equals
  `c⋆ + b̂_n`) and the test has asymptotic size at most `Φ(a)` for `−1 < a < 1`. The example is
  degenerate in other respects, listed in its docstring.
* `intervalRegression_limsup_lowerRejection_local_le_inf'_genInv_le_ofReal` — the Example 2.2
  result with size `α`, when no `q_v` equal to `c⋆` is an atom of the law of `W_v(G₀)`.

## Relation to the paper

* **Finitely many sets.** The paper's `c⋆` takes the supremum over all `A ⊆ {z : z'b₀ = 0}`.
  Here the family is finite (hypothesis `hrep` in the Example 2.2 theorem: every half-space
  functional `W_u` coincides with some `W_v`, `v ∈ V`); the paper notes (Supplementary Appendix
  p. 31) that in most applications only sets of atoms of `Z` matter; when `Z` has finitely many
  atoms on `{z : b₀'z = 0}`, finitely many sets suffice. An infinite family (for instance all
  directions `v`) is treated in `Literature/FangSantosCriticalInfinite.lean`: local size needs
  only pointwise consistency in `v`, and consistency of the infimum needs uniformity in `v`.
* **Only half-space sets.** As in `intervalRegression_limsup_lowerRejection_local_le`, the
  sets `A_v` (which include the set `{b₀'z = 0, Δ'z > 0}` used by the paper's argument) suffice.
  Since fewer sets are used, `min_{v ∈ V} q_v` is at least the critical value given by the
  paper's requirement over all `A ⊆ {z : z'b₀ = 0}`: the test is less conservative than the
  paper's, and still valid, because the set in (S.146) is itself a half-space set.
* **`≤` versus `<`.** The size bound is `P(W_{v₀}(G₀) ≤ c⋆)`; the paper's `P(· < c⋆) ≤ α` gives
  `≤ α` only at continuity points (see `Literature/FangSantosCritical.lean`). Since
  `P(W_v(G₀) < q_v) ≤ α` holds always, the bound is `≤ α` whenever `c⋆ < q_{v₀}` or `q_{v₀}` is
  not an atom; since `v₀` is unknown, the corollary assumes no atom at `q_v` for every `v ∈ V`
  with `q_v = c⋆`.
* **Quantile convention.** `q̂_{n,v}` is the generalized inverse `inf {x : F̂(x) ≥ α}`; consistency
  needs each limit cdf strictly increasing through `α` at `q_v` (no continuity there).
* **Hypotheses kept.** As in the rest of the library: Assumption 5 under local laws, the
  bootstrap consistency `hboot` for `L` (Assumption 3 (ii)) and the compact-support conditions
  are hypotheses of the general theorems; Assumption 4 for `Ŵ_{n,v}` is a hypothesis of the
  assembled Example 2.2 theorem (stated for arbitrary local laws) and is derived from the sample
  model under a fixed law in `derivEstConsistent_intervalRegLowerDerivEst`.

## Not formalized

* An infinite family of sets `A`, in part. Local size with an infinite family is in
  `Literature/FangSantosCriticalInfinite.lean`. For Example 2.2, consistency of the infimum
  critical value needs uniform-in-`v` bootstrap consistency and a uniform quantile margin, which
  are assumed there, not derived; and no Example 2.2 instance with infinitely many distinct
  functionals `W_v` is given.
* A fully discharged Example 2.2 instance with the estimated `c⋆` under genuine local
  alternatives (`λ ≠ 0`) or with the Efron bootstrap; the non-vacuity example uses a fixed law,
  an exact bootstrap, and a design in which the pre-test never errs.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal NNReal

section CriticalTools

/-- `Iic c` is the decreasing intersection of `Iic (c + 1/(m+1))`, so for a finite measure
`M(Iic (c + 1/(m+1))) → M(Iic c)` (right continuity of the distribution function). -/
private theorem tendsto_measure_Iic_add_inv (M : Measure ℝ) [IsFiniteMeasure M] (c : ℝ) :
    Tendsto (fun m : ℕ => M (Iic (c + 1 / ((m : ℝ) + 1)))) atTop (𝓝 (M (Iic c))) := by
  have hanti : Antitone fun m : ℕ => Iic (c + 1 / ((m : ℝ) + 1)) := by
    intro m k hmk x hx
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmk
    exact le_trans (show x ≤ c + 1 / ((k : ℝ) + 1) from hx) (by linarith)
  have hI : (⋂ m : ℕ, Iic (c + 1 / ((m : ℝ) + 1))) = Iic c := by
    ext x
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := hx m
      linarith
    · intro hx m
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have := tendsto_measure_iInter_atTop (μ := M)
    (fun m => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hI] at this

/-- If the distribution function of a probability measure `M` on `ℝ` stays below `p` to the
left of `q` (`M((−∞, q − ε]) < p` for every `ε > 0`), then `M((−∞, c]) ≤ p` for every `c < q`,
and also for `c = q` when `q` is not an atom of `M`. -/
theorem measure_Iic_le_ofReal_of_forall_sub_lt {M : Measure ℝ} [IsProbabilityMeasure M]
    {p q c : ℝ} (hq : ∀ ε : ℝ, 0 < ε → M.real (Iic (q - ε)) < p)
    (hc : c < q ∨ (c = q ∧ M {q} = 0)) : M (Iic c) ≤ ENNReal.ofReal p := by
  have hIio : M (Iio q) ≤ ENNReal.ofReal p := by
    have hU : (⋃ m : ℕ, Iic (q - 1 / ((m : ℝ) + 1))) = Iio q := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨m, hm⟩
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
      · intro hx
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨m, by linarith⟩
    have hmono : Monotone fun m : ℕ => Iic (q - 1 / ((m : ℝ) + 1)) := by
      intro m k hmk x hx
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmk
      exact le_trans (show x ≤ q - 1 / ((m : ℝ) + 1) from hx) (by linarith)
    have hlim := tendsto_measure_iUnion_atTop (μ := M) hmono
    rw [hU] at hlim
    refine le_of_tendsto' hlim fun m => ?_
    show M (Iic (q - 1 / ((m : ℝ) + 1))) ≤ _
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hq _ Nat.one_div_pos_of_nat).le
  rcases hc with hc | ⟨rfl, h0⟩
  · exact (measure_mono (Iic_subset_Iio.2 hc)).trans hIio
  · rw [← Iio_union_right]
    calc M (Iio c ∪ {c}) ≤ M (Iio c) + M {c} := measure_union_le _ _
      _ = M (Iio c) := by rw [h0, add_zero]
      _ ≤ _ := hIio

/-- `|min_V a − min_V b| > ε` forces `|a_v − b_v| > ε` for some `v ∈ V`. -/
private theorem exists_lt_abs_sub_of_lt_abs_inf'_sub {ι : Type*} {V : Finset ι} (hV : V.Nonempty)
    {a b : ι → ℝ} {ε : ℝ} (h : ε < |V.inf' hV a - V.inf' hV b|) :
    ∃ v ∈ V, ε < |a v - b v| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨va, hva, hav⟩ := V.exists_mem_eq_inf' hV a
  obtain ⟨vb, hvb, hbv⟩ := V.exists_mem_eq_inf' hV b
  have h1 : V.inf' hV a ≤ V.inf' hV b + ε := by
    rw [hbv]
    have := (abs_le.1 (hcon vb hvb)).2
    linarith [V.inf'_le a hvb]
  have h2 : V.inf' hV b ≤ V.inf' hV a + ε := by
    rw [hav]
    have := (abs_le.1 (hcon va hva)).1
    linarith [V.inf'_le b hva]
  have : |V.inf' hV a - V.inf' hV b| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Consistency of the estimated critical value `ĉ_n = min_{v ∈ V} q̂_{n,v}`**: for a finite
nonempty index set `V`, conditional laws `ν_{v,n}(ω)` consistent for `M_v` in the bounded
Lipschitz distance (outer probability), and quantile conditions `F_v(q_v − ε) < p < F_v(q_v + ε)`
(`F_v` the cdf of `M_v`, so `q_v` is the unique `p`-quantile of `M_v`), the minimum over `V` of
the `p`-quantiles of `ν_{v,n}(ω)` converges in outer probability to `c⋆ = min_{v ∈ V} q_v`.
This is the estimator of the critical value `c⋆` of Fang and Santos (2019), p. 397, when the
sets `A` range over finitely many representatives (Supplementary Appendix p. 31). -/
theorem tendsto_measure_abs_inf'_genInv_sub {ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    {ν : ι → ∀ n, Ω n → Measure ℝ}
    (hν : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, IsProbabilityMeasure (ν v n ω)) {M : ι → Measure ℝ}
    [∀ v, IsProbabilityMeasure (M v)] {p : ℝ} {q : ι → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε →
      (M v).real (Iic (q v - ε)) < p ∧ p < (M v).real (Iic (q v + ε)))
    (hboot : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL (ν v n ω) (M v)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |V.inf' hV (fun v =>
      genInv (fun x => (ν v n ω).real (Iic x)) p) - V.inf' hV q|}) atTop (𝓝 0) := by
  intro ε hε
  have hv : ∀ v ∈ V, Tendsto (fun n => μ n {ω |
      ε < |genInv (fun x => (ν v n ω).real (Iic x)) p - q v|}) atTop (𝓝 0) := fun v hv =>
    tendsto_measure_abs_genInv_sub (hν v hv) (hq v hv) (hboot v hv) ε hε
  have hsum : Tendsto (fun n => ∑ v ∈ V, μ n {ω |
      ε < |genInv (fun x => (ν v n ω).real (Iic x)) p - q v|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ v ∈ V, (0 : ℝ≥0∞) by simp]
    exact tendsto_finsetSum _ hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le V _)
  obtain ⟨v, hvV, hlt⟩ := exists_lt_abs_sub_of_lt_abs_inf'_sub hV hω
  exact mem_iUnion₂.2 ⟨v, hvV, hlt⟩

end CriticalTools

section LowerTestEstimated

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Local size of a lower-tailed test with an estimated critical value** (Fang and Santos
(2019), Section 3.4.2, p. 396, and Example 2.2 (cont.), p. 397; Supplementary Appendix,
pp. 30–31, (S.145)–(S.146), where the critical value is deterministic). Under the hypotheses of
`HadamardDirDiff.limsup_lowerRejection_local_le` (local laws `μ_n`, Assumption 5, the null
`φ(θ_n) ≥ c₀`, a measurable `W ≤ φ'(· + θ') − φ'(θ')` `L`-a.e.), a random critical value `ĉ_n`
that is asymptotically at most `c` in outer probability (`P*(ĉ_n > c + ε) → 0` for every
`ε > 0`; in particular any `ĉ_n → c`) gives
`limsup P*(r_n(φ(θ̂_n) − c₀) < ĉ_n) ≤ L{W ≤ c}`. No continuity of the law of `W(G₀)` at `c`,
and no measurability of `ĉ_n`, is needed. -/
theorem HadamardDirDiff.limsup_lowerRejection_local_le_of_tendsto
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ φ (θs n)) {W : D → ℝ} (hWm : Measurable W)
    (hW : ∀ᵐ h ∂L, W h ≤ φ' (h + θ') - φ' θ') {ch : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | c + ε < ch n ω}) atTop (𝓝 0)) :
    limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < ch n ω}) atTop ≤ L {h | W h ≤ c} := by
  have := WeakConv.isProbabilityMeasure hconv
  have key : ∀ m : ℕ, limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < ch n ω}) atTop ≤
      (L.map W) (Iic (c + 1 / ((m : ℝ) + 1))) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := Nat.one_div_pos_of_nat
    have hb := hφ.limsup_lowerRejection_local_le hφ' hr hθs hθ' hlim hθh hconv hcpt hnull hW
      (c + ε)
    rw [Measure.map_apply hWm measurableSet_Iic]
    refine le_trans ?_ hb
    rw [← ENNReal.limsup_add_of_right_tendsto_zero (hc ε hε)
      (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < c + ε})]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    change _ < ch n ω at hω
    by_cases h2 : c + ε < ch n ω
    · exact Or.inr h2
    · exact Or.inl (show _ < c + ε from hω.trans_le (not_lt.1 h2))
  rw [show L {h | W h ≤ c} = (L.map W) (Iic c) from
    (Measure.map_apply hWm measurableSet_Iic).symm]
  exact ge_of_tendsto' (tendsto_measure_Iic_add_inv (L.map W) c) key

end LowerTestEstimated

section LowerTestBootstrap

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **The estimated critical value `ĉ_n` of a lower-tailed test without convexity, with local
size control** (Fang and Santos (2019), Section 3.4.2, p. 396; Example 2.2 (cont.), p. 397;
Supplementary Appendix pp. 30–31: "a consistent estimator for `c⋆` may be obtained by
appropriately modifying `φ̂'_n`"). Setting: a finite nonempty family `V` of continuous
functionals `W_v : D → ℝ` (the lower bounds of (S.146), one for each candidate set `A`), and
estimators `Ŵ_{n,v}(ω, ·)` of `W_v` satisfying Assumption 4 (`DerivEstConsistent`). With the
bootstrap draws `G*_n(ω, w)` (the paper's `r_n(θ̂*_n − θ̂_n)`), let `q̂_{n,v}(ω)` be the
`α`-quantile of the conditional law of `Ŵ_{n,v}(G*_n)` given the data, and
`ĉ_n = min_{v ∈ V} q̂_{n,v}`. If the law of each `W_v(G₀)` has a unique `α`-quantile `q_v`
(cdf strictly increasing through `α` at `q_v`), and some `W_{v₀}`, `v₀ ∈ V`, bounds the
increment `φ'(· + θ') − φ'(θ')` from below, then the test of `H₀ : φ(θ) ≥ c₀` rejecting when
`r_n(φ(θ̂_n) − c₀) < ĉ_n` satisfies `limsup P*(reject) ≤ P(W_{v₀}(G₀) ≤ c⋆)`,
`c⋆ = min_{v ∈ V} q_v`.

Hypotheses: those of `HadamardDirDiff.limsup_lowerRejection_local_le` (Assumptions 1 and 5
under local laws `μ_n`, the null `φ(θ_n) ≥ c₀`); `L` concentrated on compacts inside the
tangent set `D₁` of the estimators (Assumption 2 (ii)); bootstrap consistency for `L`
(Assumption 3 (ii), with measurability in the weights); Assumption 4 for each `Ŵ_{·,v}`.
`ĉ_n → c⋆` in outer probability (`tendsto_measure_abs_inf'_genInv_sub`); only its upper half is
used. Since `P(W_v(G₀) < q_v) ≤ α` always, the bound is at most `α` when `c⋆ < q_{v₀}` or
`q_{v₀}` is not an atom (`measure_Iic_le_ofReal_of_forall_sub_lt`). -/
theorem HadamardDirDiff.limsup_lowerRejection_local_le_inf'_genInv
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ φ (θs n))
    {ι : Type*} (V : Finset ι) (hV : V.Nonempty) {Wf : ι → D → ℝ}
    (hWc : ∀ v ∈ V, Continuous (Wf v)) {D₁ : Set D}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → Wt n → D}
    {Wh : ι → ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (Wf v) D₁) {α : ℝ} {q : ι → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → (L.map (Wf v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (Wf v)).real (Iic (q v + ε)))
    {v₀ : ι} (hv₀ : v₀ ∈ V) (hW : ∀ᵐ h ∂L, Wf v₀ h ≤ φ' (h + θ') - φ' θ') :
    limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < V.inf' hV (fun v =>
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α)}) atTop ≤
      L {h | Wf v₀ h ≤ V.inf' hV q} := by
  have := WeakConv.isProbabilityMeasure hconv
  have hb : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < dBL ((ξ n).map fun w => Wh v n ω (Gs n ω w)) (L.map (Wf v))}) atTop (𝓝 0) :=
    fun v hv => tendsto_measure_dBL_derivBootstrap_weights (hWc v hv) hGm (hWhm v hv) hcptL
      hboot (hA4 v hv)
  have hν : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω,
      IsProbabilityMeasure ((ξ n).map fun w => Wh v n ω (Gs n ω w)) := fun _ _ =>
    Eventually.of_forall fun _ _ => inferInstance
  have hc := tendsto_measure_abs_inf'_genInv_sub (μ := μ) V hV
    (ν := fun v n ω => (ξ n).map fun w => Wh v n ω (Gs n ω w)) (M := fun v => L.map (Wf v))
    hν hq hb
  refine hφ.limsup_lowerRejection_local_le_of_tendsto hφ' hr hθs hθ' hlim hθh hconv hcpt hnull
    (hWc v₀ hv₀).measurable hW fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end LowerTestBootstrap

section IntervalRegressionEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The selector `1{T > κ} + 1{|T| ≤ κ} s` of the regime of the indicator in (S.146), decided
by the pre-test of (26)/(28) at the studentized statistic `T`; `s` is the value in the middle
regime (`s = 1{v'z > 0}` for `A_v`). -/
noncomputable def pretestLowerRegimeSel (κ T s : ℝ) : ℝ :=
  (if κ < T then 1 else 0) + (if |T| ≤ κ then 1 else 0) * s

/-- The population selector `1{c > 0} + 1{c = 0} s` of (S.146), `c = b₀'z`. -/
noncomputable def lowerRegimeSel (c s : ℝ) : ℝ :=
  (if 0 < c then 1 else 0) + (if c = 0 then 1 else 0) * s

theorem pretestLowerRegimeSel_eq (κ T s : ℝ) :
    pretestLowerRegimeSel κ T s = s * pretestDeriv κ T 1 - (1 - s) * pretestDeriv κ T (-1) := by
  unfold pretestLowerRegimeSel pretestDeriv
  by_cases h1 : κ < T
  · have : ¬ |T| ≤ κ := fun h => absurd ((le_abs_self T).trans h) (not_le.2 h1)
    simp only [h1, this, ite_true, ite_false]
    ring
  · by_cases h2 : T < -κ
    · have : ¬ |T| ≤ κ := fun h => by linarith [neg_abs_le T]
      simp only [h1, h2, this, ite_true, ite_false]
      ring
    · have : |T| ≤ κ := abs_le.2 ⟨by linarith, by linarith⟩
      simp only [h1, h2, this, ite_true, ite_false]
      norm_num

theorem lowerRegimeSel_eq (c s : ℝ) :
    lowerRegimeSel c s = s * maxZeroDeriv c 1 - (1 - s) * maxZeroDeriv c (-1) := by
  unfold lowerRegimeSel maxZeroDeriv
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp [hc.ne, not_lt.2 hc.le]
  · norm_num
  · simp [hc, hc.ne']

theorem abs_lowerRegimeSel_le_one (c : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |lowerRegimeSel c s| ≤ 1 := by
  unfold lowerRegimeSel
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp [hc.ne, not_lt.2 hc.le]
  · simp only [lt_irrefl, ite_false, ite_true, zero_add, one_mul]
    exact abs_le.2 ⟨by linarith, hs1⟩
  · simp [hc, hc.ne']

/-- **Misclassification by the pre-test, for the selector of (S.146)**, pointwise: with
`T = r(c + e)/s'`, `c = b₀'z`, `e = (b̂ − b₀)'z`, `s' = ‖z‖ > 0`, `r > 0`, `0 ≤ M < κ` and
`|r e| ≤ M s'`, the pre-test selector differs from the population selector only when
`0 < |c| ≤ ((κ + M)/r) s'`, and then by at most `2`; `σ ∈ [0, 1]` is the middle value. -/
theorem abs_pretestLowerRegimeSel_sub_lowerRegimeSel_le {κ M r s c e σ : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hMκ : M < κ) (hs : 0 < s) (he : |r * e| ≤ M * s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    |pretestLowerRegimeSel κ (r * (c + e) / s) σ - lowerRegimeSel c σ| ≤
      2 * (if 0 < |c| ∧ |c| ≤ (κ + M) / r * s then 1 else 0) := by
  have h1 := abs_pretestDeriv_sub_maxZeroDeriv_le (x := 1) (c := c) hr hM hMκ hs.le he
    (fun h => absurd h hs.ne')
  have h2 := abs_pretestDeriv_sub_maxZeroDeriv_le (x := -1) (c := c) hr hM hMκ hs.le he
    (fun h => absurd h hs.ne')
  rw [abs_one] at h1
  rw [abs_neg, abs_one] at h2
  rw [pretestLowerRegimeSel_eq, lowerRegimeSel_eq]
  set B := (if 0 < |c| ∧ |c| ≤ (κ + M) / r * s then (1 : ℝ) else 0)
  set a := pretestDeriv κ (r * (c + e) / s) 1 - maxZeroDeriv c 1
  set b := pretestDeriv κ (r * (c + e) / s) (-1) - maxZeroDeriv c (-1)
  have ha := abs_le.1 (show |a| ≤ 2 * B by simpa using h1)
  have hb := abs_le.1 (show |b| ≤ 2 * B by simpa using h2)
  have e1 : σ * pretestDeriv κ (r * (c + e) / s) 1 - (1 - σ) *
      pretestDeriv κ (r * (c + e) / s) (-1) - (σ * maxZeroDeriv c 1 -
        (1 - σ) * maxZeroDeriv c (-1)) = σ * a - (1 - σ) * b := by
    simp only [a, b]; ring
  rw [e1, abs_le]
  have hσ1' : 0 ≤ 1 - σ := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha.1 hσ0, mul_le_mul_of_nonneg_left ha.2 hσ0,
    mul_le_mul_of_nonneg_left hb.1 hσ1', mul_le_mul_of_nonneg_left hb.2 hσ1']

/-- The integrand of the lower-bound functional `W_v` of (S.146):
`h'z (y_l + (y_u − y_l)(1{b₀'z > 0} + 1{b₀'z = 0} 1{v'z > 0}))` at `x`. -/
noncomputable def intervalRegLowerIntegrand {𝒳 : Type*} (zf : 𝒳 → F) (ylf yuf : 𝒳 → ℝ)
    (b₀ v h : F) (x : 𝒳) : ℝ :=
  inner ℝ h (zf x) * (ylf x + (yuf x - ylf x) *
    lowerRegimeSel (inner ℝ b₀ (zf x)) (if 0 < inner ℝ v (zf x) then 1 else 0))

/-- **The estimator of the lower-bound functional `W_v` of (S.146)**, obtained by "appropriately
modifying" the derivative estimator (28) (Fang and Santos (2019), Supplementary Appendix p. 31):
`Ŵ_{n,v}(h) = h_ψ(b̂) + n⁻¹ ∑_{i<n} h_b'Z_i (Y_{l,i} + (Y_{u,i} − Y_{l,i})
(1{T_i > κ} + 1{|T_i| ≤ κ} 1{v'Z_i > 0}))`, with `T_i = r b̂'Z_i/‖Z_i‖` the studentized index of
(28): the regime `b₀'Z_i > 0` (resp. `= 0`) is decided by the pre-test, as in (28). -/
noncomputable def intervalRegLowerDerivEst (Z : ℕ → F) (Yl Yu : ℕ → ℝ) (B : Set F) (n : ℕ)
    (κ r : ℝ) (b v : F) (h : F × LInf B) : ℝ :=
  linfEval ℝ B b h.2 + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, inner ℝ h.1 (Z i) * (Yl i +
    (Yu i - Yl i) * pretestLowerRegimeSel κ (r * inner ℝ b (Z i) / ‖Z i‖)
      (if 0 < inner ℝ v (Z i) then 1 else 0))

/-- `W_v` of (S.146) (`intervalRegLowerDeriv`) is the expectation of
`intervalRegLowerIntegrand`. -/
theorem intervalRegLowerDeriv_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → F)
    (Yl Yu : Ω → ℝ) (B : Set F) (b₀ v : F) (h : F × LInf B) :
    intervalRegLowerDeriv P Z Yl Yu B b₀ v h =
      linfEval ℝ B b₀ h.2 + ∫ ω, intervalRegLowerIntegrand Z Yl Yu b₀ v h.1 ω ∂P := rfl

theorem abs_intervalRegLowerIntegrand_sub_le {𝒳 : Type*} (zf : 𝒳 → F) (ylf yuf : 𝒳 → ℝ)
    (b₀ v h k : F) (x : 𝒳) :
    |intervalRegLowerIntegrand zf ylf yuf b₀ v h x - intervalRegLowerIntegrand zf ylf yuf b₀ v k x|
      ≤ ‖h - k‖ * intervalRegEnvelope zf ylf yuf x := by
  unfold intervalRegLowerIntegrand intervalRegEnvelope
  rw [← sub_mul, ← inner_sub_left, abs_mul]
  have hs := abs_lowerRegimeSel_le_one (inner ℝ b₀ (zf x))
    (s := if 0 < inner ℝ v (zf x) then 1 else 0) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)
  have h1 : |ylf x + (yuf x - ylf x) * lowerRegimeSel (inner ℝ b₀ (zf x))
      (if 0 < inner ℝ v (zf x) then 1 else 0)| ≤ |ylf x| + |yuf x - ylf x| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  calc _ ≤ (‖h - k‖ * ‖zf x‖) * (|ylf x| + |yuf x - ylf x|) :=
        mul_le_mul (abs_real_inner_le_norm _ _) h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem abs_intervalRegLowerIntegrand_le {𝒳 : Type*} (zf : 𝒳 → F) (ylf yuf : 𝒳 → ℝ)
    (b₀ v h : F) (x : 𝒳) :
    |intervalRegLowerIntegrand zf ylf yuf b₀ v h x| ≤ ‖h‖ * intervalRegEnvelope zf ylf yuf x := by
  have := abs_intervalRegLowerIntegrand_sub_le zf ylf yuf b₀ v h 0 x
  simpa [intervalRegLowerIntegrand] using this

/-- **The estimation error of the selector part of `Ŵ_{n,v}`**: on the event `r‖b̂ − b₀‖ ≤ M`,
with `0 ≤ M < κ`, the sample part of `Ŵ_{n,v}` differs from the sample average of the integrand
of `W_v` by at most `2‖h_b‖ n⁻¹ ∑ ‖Z_i‖ |Y_{u,i} − Y_{l,i}| 1{0 < |b₀'Z_i| ≤ δ‖Z_i‖}`,
`δ = (κ + M)/r` (compare `abs_intervalRegDerivEst_sub_avg_le` for (28)). -/
theorem abs_intervalRegLowerDerivEst_sub_avg_le (Z : ℕ → F) (Yl Yu : ℕ → ℝ) {B : Set F}
    (n : ℕ) {κ r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hMκ : M < κ) {b b₀ : F}
    (hb : r * ‖b - b₀‖ ≤ M) (v : F) (h : F × LInf B) :
    |(intervalRegLowerDerivEst Z Yl Yu B n κ r b v h - linfEval ℝ B b h.2) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegLowerIntegrand Z Yl Yu b₀ v h.1 i| ≤
      2 * ‖h.1‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        intervalRegMisclassWeight b₀ ((κ + M) / r) (Z i) (Yu i - Yl i)) := by
  unfold intervalRegLowerDerivEst
  rw [add_sub_cancel_left]
  refine (abs_avg_sub_avg_le n _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 n.cast_nonneg)
  unfold intervalRegLowerIntegrand intervalRegMisclassWeight
  set σ : ℝ := if 0 < inner ℝ v (Z i) then 1 else 0
  have hσ0 : 0 ≤ σ := by simp only [σ]; split_ifs <;> norm_num
  have hσ1 : σ ≤ 1 := by simp only [σ]; split_ifs <;> norm_num
  set ind := (if 0 < |inner ℝ b₀ (Z i)| ∧ |inner ℝ b₀ (Z i)| ≤ (κ + M) / r * ‖Z i‖
    then (1 : ℝ) else 0)
  have hind : 0 ≤ ind := by simp only [ind]; split_ifs <;> norm_num
  rcases (norm_nonneg (Z i)).eq_or_lt with h0 | hpos
  · have hz : Z i = 0 := norm_eq_zero.1 h0.symm
    simp only [hz, inner_zero_right, zero_mul, sub_self, abs_zero]
    positivity
  have hbZ : inner ℝ b (Z i) = inner ℝ b₀ (Z i) + inner ℝ (b - b₀) (Z i) := by
    rw [inner_sub_left]; ring
  have he : |r * inner ℝ (b - b₀) (Z i)| ≤ M * ‖Z i‖ := by
    rw [abs_mul, abs_of_pos hr]
    calc r * |inner ℝ (b - b₀) (Z i)| ≤ r * (‖b - b₀‖ * ‖Z i‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr.le
      _ = (r * ‖b - b₀‖) * ‖Z i‖ := by ring
      _ ≤ M * ‖Z i‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have key := abs_pretestLowerRegimeSel_sub_lowerRegimeSel_le (c := inner ℝ b₀ (Z i)) hr hM hMκ
    hpos he hσ0 hσ1
  rw [← hbZ] at key
  have hdiff : inner ℝ h.1 (Z i) * (Yl i + (Yu i - Yl i) *
      pretestLowerRegimeSel κ (r * inner ℝ b (Z i) / ‖Z i‖) σ) -
      inner ℝ h.1 (Z i) * (Yl i + (Yu i - Yl i) * lowerRegimeSel (inner ℝ b₀ (Z i)) σ) =
      inner ℝ h.1 (Z i) * (Yu i - Yl i) *
        (pretestLowerRegimeSel κ (r * inner ℝ b (Z i) / ‖Z i‖) σ -
          lowerRegimeSel (inner ℝ b₀ (Z i)) σ) := by
    ring
  rw [hdiff, abs_mul, abs_mul]
  have hx := abs_real_inner_le_norm h.1 (Z i)
  calc |inner ℝ h.1 (Z i)| * |Yu i - Yl i| *
        |pretestLowerRegimeSel κ (r * inner ℝ b (Z i) / ‖Z i‖) σ -
          lowerRegimeSel (inner ℝ b₀ (Z i)) σ|
      ≤ (‖h.1‖ * ‖Z i‖) * |Yu i - Yl i| * (2 * ind) := by gcongr
    _ = 2 * ‖h.1‖ * (‖Z i‖ * |Yu i - Yl i| * ind) := by ring

end IntervalRegressionEstimate

section IntervalRegressionEstimateConsistency

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Measurability

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ}

theorem measurable_intervalRegLowerIntegrand (hzf : Measurable zf) (hylf : Measurable ylf)
    (hyuf : Measurable yuf) (b₀ v h : F) :
    Measurable (intervalRegLowerIntegrand zf ylf yuf b₀ v h) := by
  unfold intervalRegLowerIntegrand lowerRegimeSel
  exact hzf.const_inner.mul (hylf.add ((hyuf.sub hylf).mul
    ((measurable_ite_pos_real.comp hzf.const_inner).add
      ((measurable_ite_eq_zero_real.comp hzf.const_inner).mul
        (measurable_ite_pos_real.comp hzf.const_inner)))))

end Measurability

section Continuity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

/-- The lower-bound functional `W_v` of (S.146) is continuous (indeed Lipschitz, with constant
`max(1, E[‖Z‖(|Y_l| + |Y_u − Y_l|)])`). -/
theorem continuous_intervalRegLowerDeriv (hZ : AEStronglyMeasurable Z P)
    (hYl : AEStronglyMeasurable Yl P) (hYu : AEStronglyMeasurable Yu P)
    (hw : Integrable (intervalRegEnvelope Z Yl Yu) P) (B : Set F) (b₀ v : F) :
    Continuous (intervalRegLowerDeriv P Z Yl Yu B b₀ v) := by
  have hi : ∀ u : F, Integrable (fun ω => intervalRegLowerIntegrand Z Yl Yu b₀ v u ω) P :=
    fun u => integrable_intervalRegLowerDeriv_integrand hZ hYl hYu hw b₀ v u
  set K : ℝ≥0 := ⟨∫ ω, intervalRegEnvelope Z Yl Yu ω ∂P,
    integral_nonneg fun ω => intervalRegEnvelope_nonneg ω⟩
  have hJ : LipschitzWith K fun u : F => ∫ ω, intervalRegLowerIntegrand Z Yl Yu b₀ v u ω ∂P := by
    refine LipschitzWith.of_dist_le_mul fun u k => ?_
    rw [Real.dist_eq, ← integral_sub (hi u) (hi k), dist_eq_norm]
    calc |∫ ω, (intervalRegLowerIntegrand Z Yl Yu b₀ v u ω -
          intervalRegLowerIntegrand Z Yl Yu b₀ v k ω) ∂P|
        ≤ ∫ ω, ‖u - k‖ * intervalRegEnvelope Z Yl Yu ω ∂P := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hw.const_mul _) (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact abs_intervalRegLowerIntegrand_sub_le _ _ _ _ _ _ _ _)
      _ = K * ‖u - k‖ := by rw [integral_const_mul, mul_comm]; rfl
  have e : intervalRegLowerDeriv P Z Yl Yu B b₀ v = fun h : F × LInf B =>
      linfEval ℝ B b₀ h.2 + ∫ ω, intervalRegLowerIntegrand Z Yl Yu b₀ v h.1 ω ∂P := by
    funext h; exact intervalRegLowerDeriv_eq P Z Yl Yu B b₀ v h
  rw [e]
  exact ((linfEval ℝ B b₀).continuous.comp continuous_snd).add (hJ.continuous.comp continuous_fst)

end Continuity

/-- **The estimator `Ŵ_{n,v}` of the lower-bound functional of (S.146) satisfies Assumption 4**
(Fang and Santos (2019), Supplementary Appendix p. 31, "a consistent estimator for `c⋆` may be
obtained by appropriately modifying `φ̂'_n`"; Assumption 4, display (23), p. 389). For every
direction `v`, `intervalRegLowerDerivEst` (the pre-test (26) at the studentized index
`T_i = r_n b̂_n'Z_i/‖Z_i‖` decides the regime of `b₀'Z_i`) is consistent for `W_v`
(`intervalRegLowerDeriv`) in the sense of `DerivEstConsistent`, tangentially to
`F × {h_ψ continuous at b₀}`.

Hypotheses as in `derivEstConsistent_intervalRegDerivEst` (the companion result for (28)): a
pairwise independent, identically distributed sample `X_i` with values in a measurable space,
measurable `Z = z(X)`, `Y_l = y_l(X)`, `Y_u = y_u(X)` with `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`,
`b₀` interior to `B`, any estimator `b̂_n` with `r_n(b̂_n − b₀) = O_P(1)` (outer probability),
thresholds `κ_n → ∞` with `κ_n/r_n → 0`. `Y_l ≤ Y_u` is not used. -/
theorem derivEstConsistent_intervalRegLowerDerivEst {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ} (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} {b₀ : F} (hb₀ : b₀ ∈ interior B) {r κ : ℕ → ℝ} {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) (v : F) :
    DerivEstConsistent (fun _ : ℕ => P)
      (fun n ω h => intervalRegLowerDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
        (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) v h)
      (intervalRegLowerDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀ v)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) := by
  intro K hK hKD ε hε η hη
  have hrinf := tendsto_atTop_of_tendsto_div hκ hr hκr
  have hZ0 : Measurable fun ω => zf (X 0 ω) := hzf.comp (hX 0)
  have hYl0 : Measurable fun ω => ylf (X 0 ω) := hylf.comp (hX 0)
  have hYu0 : Measurable fun ω => yuf (X 0 ω) := hyuf.comp (hX 0)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R := max R0 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hKc : ∀ k ∈ K, ContinuousWithinAt (fun b => linfEval ℝ B b k.2) B b₀ := fun k hk =>
    (Submodule.mem_prod.1 (hKD hk)).2
  have hev := eventually_forall_abs_linfEval_sub_lt hK hKc (by positivity : 0 < ε / 4)
  rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hb₀)] at hev
  obtain ⟨ρ, hρ, hρK⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min 1 (ε / 8) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ8 : δ ≤ ε / 8 := min_le_right _ _
  refine ⟨δ, hδ0, ?_⟩
  -- (1) `b̂_n` is close to `b₀`
  obtain ⟨M1, hM1⟩ := hO (η / 4) (by positivity)
  have E1 : ∀ᶠ n in atTop, P {ω | ρ ≤ ‖bh n ω - b₀‖} ≤ ENNReal.ofReal (η / 4) := by
    filter_upwards [hM1, hrinf.eventually_gt_atTop (max (M1 / ρ) 0)] with n hn hrn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    change ρ ≤ _ at hω
    show M1 < r n * ‖bh n ω - b₀‖
    have h1 : M1 / ρ < r n := (le_max_left _ _).trans_lt hrn
    have h0 : 0 < r n := (le_max_right _ _).trans_lt hrn
    rw [div_lt_iff₀ hρ] at h1
    nlinarith
  -- (2) `r_n(b̂_n − b₀) = O_P(1)`
  obtain ⟨M0, hM0⟩ := hO (η / 4) (by positivity)
  set M := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have E2 : ∀ᶠ n in atTop, P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal (η / 4) :=
    hM0.mono fun n hn =>
      le_trans (measure_mono (by
        intro ω h
        simp only [Set.mem_ofPred_eq] at h ⊢
        exact (le_max_left M0 0).trans_lt h)) hn
  -- (3) the misclassification weights are small
  set t := ε / (8 * R) with htdef
  have ht : 0 < t := by positivity
  have hδn : Tendsto (fun n => (κ n + M) / r n) atTop (𝓝 0) := by
    have := hκr.add ((tendsto_const_nhds (x := M)).div_atTop hrinf)
    rw [add_zero] at this
    exact this.congr fun n => (add_div _ _ _).symm
  have hEw := tendsto_integral_intervalRegMisclassWeight hZ0 hYl0 hYu0 hw b₀ hδn
  have E3 : ∀ᶠ n : ℕ in atTop, P {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      intervalRegMisclassWeight b₀ ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω))} ≤
        ENNReal.ofReal (η / 4) := by
    have hlim := hEw.div_const t
    rw [zero_div] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 (η / 4) (by positivity)] with n hn
    have hwm : Measurable fun x =>
        intervalRegMisclassWeight b₀ ((κ n + M) / r n) (zf x) (yuf x - ylf x) :=
      measurable_intervalRegMisclassWeight hzf hylf hyuf b₀ _
    refine (measure_lt_avg_le hid hwm (fun x => intervalRegMisclassWeight_nonneg _ _ _ _)
      (Integrable.mono' hw (hwm.comp (hX 0)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)) n ht).trans (ENNReal.ofReal_le_ofReal hn.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalRegMisclassWeight_nonneg _ _ _ _)]
    simp only [intervalRegMisclassWeight, intervalRegEnvelope]
    have h0 : 0 ≤ ‖zf (X 0 ω)‖ * |yuf (X 0 ω) - ylf (X 0 ω)| := by positivity
    have h1 : 0 ≤ ‖zf (X 0 ω)‖ * |ylf (X 0 ω)| := by positivity
    split_ifs <;> nlinarith
  -- (4) uniform law of large numbers for the integrand of `W_v`
  have E4 := eventually_measure_exists_lt_abs_avg_sub_le hX hind hid
    (g := fun u x => intervalRegLowerIntegrand zf ylf yuf b₀ v u x)
    (fun u => measurable_intervalRegLowerIntegrand hzf hylf hyuf b₀ v u)
    (fun u => integrable_intervalRegLowerDeriv_integrand hZ0.aestronglyMeasurable
      hYl0.aestronglyMeasurable hYu0.aestronglyMeasurable hw b₀ v u)
    (measurable_intervalRegEnvelope hzf hylf hyuf) (fun x => intervalRegEnvelope_nonneg x) hw
    (fun u k x => abs_intervalRegLowerIntegrand_sub_le zf ylf yuf b₀ v u k x) R
    (by positivity : 0 < ε / 4) (by positivity : 0 < η / 4)
  filter_upwards [E1, E2, E3, E4, hκ.eventually_gt_atTop M, hr] with n h1 h2 h3 h4 hκn hrn
  calc P {ω | ∃ h ∈ thickening δ K, ε < dist (intervalRegLowerDerivEst (fun i => zf (X i ω))
        (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) v h)
        (intervalRegLowerDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
          (fun ω => yuf (X 0 ω)) B b₀ v h)}
      ≤ P ({ω | ρ ≤ ‖bh n ω - b₀‖} ∪ {ω | M < r n * ‖bh n ω - b₀‖} ∪
          {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
            ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω))} ∪
          {ω | ∃ u ∈ closedBall (0 : F) R, ε / 4 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            intervalRegLowerIntegrand zf ylf yuf b₀ v u (X i ω) -
              ∫ ω, intervalRegLowerIntegrand zf ylf yuf b₀ v u (X 0 ω) ∂P|}) := by
        refine measure_mono fun ω ⟨h, hh, hlt⟩ => ?_
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt, not_exists, not_and]
          at hnot
        obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
        obtain ⟨k, hk, hhk⟩ := mem_thickening_iff.1 hh
        have hhk' : ‖h - k‖ < δ := by rw [← dist_eq_norm]; exact hhk
        have hh1 : ‖h.1‖ ≤ R := by
          have := norm_sub_norm_le h k
          have := norm_fst_le h
          have := hR0 k hk
          have : R0 ≤ max R0 0 := le_max_left _ _
          linarith
        have hh2 : ‖h.2 - k.2‖ < δ :=
          lt_of_le_of_lt (by rw [← Prod.snd_sub]; exact norm_snd_le _) hhk'
        -- the `h_ψ` part
        have hT1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B b₀ h.2| ≤ ε / 2 := by
          have hk2 := hρK (by rw [dist_eq_norm]; exact n1) k hk
          have a1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B (bh n ω) k.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt hh2
          have a2 : |linfEval ℝ B b₀ k.2 - linfEval ℝ B b₀ h.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt (by rwa [norm_sub_rev])
          rw [abs_lt] at a1 a2 hk2
          rw [abs_le]; constructor <;> linarith
        -- the pre-test part
        have hT2 := abs_intervalRegLowerDerivEst_sub_avg_le (fun i => zf (X i ω))
          (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) (B := B) n hrn hM hκn n2 v h
        have hT2' : |(intervalRegLowerDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) v h - linfEval ℝ B (bh n ω) h.2) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              intervalRegLowerIntegrand zf ylf yuf b₀ v h.1 (X i ω)| ≤ ε / 4 := by
          refine hT2.trans ?_
          have hw0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
              ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)) :=
            mul_nonneg (inv_nonneg.2 n.cast_nonneg)
              (Finset.sum_nonneg fun i _ => intervalRegMisclassWeight_nonneg _ _ _ _)
          calc 2 * ‖h.1‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
                ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)))
              ≤ 2 * R * t := by gcongr
            _ = ε / 4 := by rw [htdef]; field_simp; ring
        -- the law of large numbers part
        have hT3 := n4 h.1 (mem_closedBall_zero_iff.2 hh1)
        have hfin : |intervalRegLowerDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) v h -
            intervalRegLowerDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ v h| ≤ ε := by
          have e : intervalRegLowerDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ v h = linfEval ℝ B b₀ h.2 +
                ∫ ω, intervalRegLowerIntegrand zf ylf yuf b₀ v h.1 (X 0 ω) ∂P := rfl
          rw [e]
          rw [abs_le] at hT1 hT2' hT3 ⊢
          constructor <;> linarith
        rw [Real.dist_eq] at hlt
        linarith
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
          ENNReal.ofReal (η / 4) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end IntervalRegressionEstimateConsistency

section IntervalRegressionCriticalEstimated

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The estimator `Ŵ_{n,v}` is continuous in the direction `h` (it is affine in `h`). -/
theorem continuous_intervalRegLowerDerivEst (Z : ℕ → F) (Yl Yu : ℕ → ℝ) (B : Set F) (n : ℕ)
    (κ r : ℝ) (b v : F) : Continuous (intervalRegLowerDerivEst Z Yl Yu B n κ r b v) := by
  unfold intervalRegLowerDerivEst
  exact ((linfEval ℝ B b).continuous.comp continuous_snd).add (continuous_const.mul
    (continuous_finsetSum (Finset.range n) fun i _ => (continuous_fst.inner (continuous_const (y := Z i))).mul
      continuous_const))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}
  (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu hw

/-- **Example 2.2 (cont.), the test of (37) with an estimated critical value** (Fang and Santos
(2019), p. 397; Supplementary Appendix pp. 30–31, (S.144)–(S.146) and "a consistent estimator
for `c⋆` may be obtained by appropriately modifying `φ̂'_n`"). For the interval outcome
regression, `φ(b, ψ) = ψ(b)`, test `H₀ : φ(θ(P)) ≥ c₀` by rejecting when
`r_n(φ(θ̂_n) − c₀) < ĉ_n`, where `ĉ_n = min_{v ∈ V} q̂_{n,v}` and `q̂_{n,v}` is the conditional
`α`-quantile of `Ŵ_{n,v}(G*_n)` given the data. Here `V` is a finite set of directions such that
every half-space functional `W_u` of (S.146), `A_u = {z : b₀'z = 0, u'z > 0}`, coincides with
some `W_v`, `v ∈ V` (`hrep`; in the paper's remark that only atoms of `Z` matter, finitely many
sets `A` suffice); `Ŵ_{·,v}` are estimators of `W_v` satisfying Assumption 4 (for the sample
model, `derivEstConsistent_intervalRegLowerDerivEst` supplies this for
`intervalRegLowerDerivEst`). If the law of each `W_v(G₀)` has a unique `α`-quantile `q_v` and
`P(W_v(G₀) ≤ min_{u ∈ V} q_u) ≤ β` for every `v ∈ V`, then the asymptotic local size is at most
`β`. One can take `β = α` when no `q_v` with `v ∈ V` and `q_v = min_{u ∈ V} q_u` is an atom of
the law of `W_v(G₀)` (`intervalRegression_limsup_lowerRejection_local_le_inf'_genInv_le_ofReal`).

Hypotheses on the data and the local parameters are those of
`intervalRegression_limsup_lowerRejection_local_le` (local laws `μ_n`, Assumption 5, `Y_l ≤ Y_u`
a.s., the null `φ(θ_n) ≥ c₀`), plus the bootstrap hypotheses of Theorem 3.2 (`hcptL`, `hGm`,
`hWhm`, `hboot`). -/
theorem intervalRegression_limsup_lowerRejection_local_le_inf'_genInv
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2)
    (V : Finset F) (hV : V.Nonempty)
    (hrep : ∀ u : F, ∃ v ∈ V,
      intervalRegLowerDeriv P Z Yl Yu B b₀ v = intervalRegLowerDeriv P Z Yl Yu B b₀ u)
    {D₁ : Set (F × LInf B)}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ωn n → Wt n → F × LInf B}
    {Wh : F → ∀ n, Ωn n → F × LInf B → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (intervalRegLowerDeriv P Z Yl Yu B b₀ v) D₁)
    {α : ℝ} {q : F → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v + ε)))
    {β : ℝ≥0∞}
    (hsize : ∀ v ∈ V, L {h | intervalRegLowerDeriv P Z Yl Yu B b₀ v h ≤ V.inf' hV q} ≤ β) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) <
      V.inf' hV (fun v =>
        genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α)}) atTop ≤
      β := by
  obtain ⟨v₀, hv₀, he⟩ := hrep θ'.1
  have hdd := hadamardDirDiff_intervalRegression hZ hYl hYu hw hB hb₀
  have hmem : θ' ∈ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
      Set (F × LInf B)) := ⟨Submodule.mem_top, hθ'⟩
  refine le_trans ?_ (hsize v₀ hv₀)
  exact HadamardDirDiff.limsup_lowerRejection_local_le_inf'_genInv
    (φ' := intervalRegFullDeriv P Z Yl Yu B b₀) hdd
    (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hr hθs hmem hlim hθh hconv hcpt hnull
    V hV (fun v _ => continuous_intervalRegLowerDeriv hZ hYl hYu hw B b₀ v) hcptL hGm hWhm
    hboot hA4 hq hv₀ (ae_of_all _ fun h => by
      rw [he]; exact intervalRegLowerDeriv_le_sub hZ hYl hYu hw hle b₀ h θ')


/-- **The test of (37) with an estimated critical value has local size `α`** (Fang and Santos
(2019), p. 397; Supplementary Appendix pp. 30–31): under the hypotheses of
`intervalRegression_limsup_lowerRejection_local_le_inf'_genInv`, if for every `v ∈ V` with
`q_v = c⋆ = min_{u ∈ V} q_u` the point `q_v` is not an atom of the law of `W_v(G₀)`, then
`limsup P*(r_n(φ(θ̂_n) − c₀) < ĉ_n) ≤ α`. (For `q_v > c⋆` no condition is needed, since
`P(W_v(G₀) < q_v) ≤ α` always.) -/
theorem intervalRegression_limsup_lowerRejection_local_le_inf'_genInv_le_ofReal
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2)
    (V : Finset F) (hV : V.Nonempty)
    (hrep : ∀ u : F, ∃ v ∈ V,
      intervalRegLowerDeriv P Z Yl Yu B b₀ v = intervalRegLowerDeriv P Z Yl Yu B b₀ u)
    {D₁ : Set (F × LInf B)}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ωn n → Wt n → F × LInf B}
    {Wh : F → ∀ n, Ωn n → F × LInf B → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (intervalRegLowerDeriv P Z Yl Yu B b₀ v) D₁)
    {α : ℝ} {q : F → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v + ε)))
    (hatom : ∀ v ∈ V, q v = V.inf' hV q →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)) {q v} = 0) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) <
      V.inf' hV (fun v =>
        genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α)}) atTop ≤
      ENNReal.ofReal α := by
  have := WeakConv.isProbabilityMeasure hconv
  refine intervalRegression_limsup_lowerRejection_local_le_inf'_genInv hZ hYl hYu hw hle hB hb₀
    hr hθs hθ' hlim hθh hconv hcpt hnull V hV hrep hcptL hGm hWhm hboot hA4 hq fun v hv => ?_
  have hm := (continuous_intervalRegLowerDeriv hZ hYl hYu hw B b₀ v).measurable
  refine le_of_eq_of_le (Measure.map_apply hm (measurableSet_Iic (a := V.inf' hV q))).symm ?_
  refine measure_Iic_le_ofReal_of_forall_sub_lt (fun ε hε => (hq v hv ε hε).1) ?_
  rcases (V.inf'_le q hv).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hatom v hv h.symm⟩
end IntervalRegressionCriticalEstimated

section EstimatedExample

/-- For `y < 1`, `max{−1, min{x, 1}} ≤ y` forces `x ≤ y`. -/
private theorem setOf_max_neg_one_min_le_subset_Iic {y : ℝ} (hy : y < 1) :
    {x : ℝ | max (-1) (min x 1) ≤ y} ⊆ Iic y := by
  intro x hx
  by_contra hxy
  have h1 : y < x := lt_of_not_ge hxy
  have : y < min x 1 := lt_min h1 hy
  exact absurd hx (not_le.2 (lt_of_lt_of_le this (le_max_right _ _)))

/-- For `−1 ≤ y`, `x ≤ y` implies `max{−1, min{x, 1}} ≤ y`. -/
private theorem Iic_subset_setOf_max_neg_one_min_le {y : ℝ} (hy : -1 ≤ y) :
    Iic y ⊆ {x : ℝ | max (-1) (min x 1) ≤ y} :=
  fun x (hx : x ≤ y) => max_le hy ((min_le_left x 1).trans hx)

/-- The law of `s · max{−1, min{N, 1}}`, `N ∼ N(0, 1)`, `s > 0`, has the unique `Φ(a)`-quantile
`a s` for `−1 < a < 1`. -/
private theorem measureReal_map_clamp_mul_Iic {a s : ℝ} (ha1 : -1 < a) (ha2 : a < 1)
    (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic (a * s - ε)) <
        (gaussianReal 0 1).real (Iic a) ∧
      (gaussianReal 0 1).real (Iic a) <
        ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic (a * s + ε)) := by
  have hm : Measurable fun x : ℝ => max (-1) (min x 1) * s :=
    ((measurable_const.max (measurable_id.min measurable_const)).mul_const s)
  have e : ∀ t, ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic t) =
      (gaussianReal 0 1).real ((fun x => max (-1) (min x 1) * s) ⁻¹' Iic t) := fun t => by
    rw [measureReal_def, Measure.map_apply hm measurableSet_Iic]; rfl
  rw [e, e]
  have hεs : 0 < ε / s := div_pos hε hs
  constructor
  · refine lt_of_le_of_lt (measureReal_mono ?_) (measureReal_gaussianReal_Iic_lt
      (show a - ε / s < a by linarith))
    refine fun x (hx : max (-1) (min x 1) * s ≤ a * s - ε) =>
      setOf_max_neg_one_min_le_subset_Iic (by linarith) ?_
    show max (-1) (min x 1) ≤ a - ε / s
    have h := (le_div_iff₀ hs).2 hx
    rwa [sub_div, mul_div_assoc, div_self hs.ne', mul_one] at h
  · set m := min (a + ε / s) ((a + 1) / 2)
    have ham : a < m := lt_min (by linarith) (by linarith)
    refine lt_of_lt_of_le (measureReal_gaussianReal_Iic_lt ham) (measureReal_mono ?_)
    intro x hx
    have h1 : max (-1) (min x 1) ≤ m := Iic_subset_setOf_max_neg_one_min_le (by linarith) hx
    have h2 : m ≤ a + ε / s := min_le_left _ _
    show max (-1) (min x 1) * s ≤ a * s + ε
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hs.le
    rwa [add_mul, div_mul_cancel₀ _ hs.ne'] at this

/-- `W_v` of (S.146) in the design `Z = 1`, `Y_l = 1`, `Y_u = 2`, `b₀ = 0` with any probability
`P`: `W_v(h) = h_ψ(0) + h_b(1 + 1{v > 0})`. -/
theorem intervalRegLowerDeriv_const_design {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℝ) (h : ℝ × LInf (Icc (-1 : ℝ) 1)) :
    intervalRegLowerDeriv P (fun _ : Ω => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0
      v h = linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + h.1 * (1 + if 0 < v then 1 else 0) := by
  unfold intervalRegLowerDeriv
  rw [integral_const, probReal_univ, one_smul]
  simp only [inner_zero_left, lt_irrefl, ite_false, ite_true, zero_add, one_mul]
  congr 1
  have e : ∀ x : ℝ, inner ℝ x (1 : ℝ) = x := fun x => by simp
  rw [e, e]
  norm_num

variable [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))]

/-- **Non-vacuity of `intervalRegression_limsup_lowerRejection_local_le_inf'_genInv`, with the
estimators `Ŵ_{n,v}` and every hypothesis discharged.** Design: `Z = 1`, `Y_l = 1`, `Y_u = 2`,
`b₀ = 0`, `B = [−1, 1]` (so `P(b₀'Z = 0) = 1` and the derivative (15),
`h ↦ h_ψ(0) + h_b + max{h_b, 0}`, is not linear); data `x ∼ N(0, 1)`, `r_n = (n + 1)²`,
`θ̂_n = θ₀ + r_n⁻¹ (c(x), g)` with `c(x) = max{−1, min{x, 1}}` and `g(b) = b` on `B` (continuous
at `b₀`), `θ_n = θ₀` (`θ' = 0`), `c₀ = 0`. The limit law `L` is that of `(c(w), g)`,
`w ∼ N(0, 1)`, and the bootstrap draws are `G*_n(w) = (c(w), g)`. Two directions `V = {−1, 1}`
represent all sets `A_u` (`W_u = h_ψ(0) + h_b` for `u ≤ 0`, `h_ψ(0) + 2h_b` for `u > 0`). The
estimators are `Ŵ_{n,v} = intervalRegLowerDerivEst` with `b̂_n = θ̂_{n,b} = c(x)/r_n`,
`κ_n = n + 1`; Assumption 4 for them is `derivEstConsistent_intervalRegLowerDerivEst`. For
`−1 < a < 1` and `α = Φ(a)`, the test that rejects `H₀ : φ(θ) ≥ 0` when `r_nφ(θ̂_n) < ĉ_n`,
`ĉ_n = min_{v ∈ V} q̂_{n,v}`, has asymptotic size at most `Φ(a)`.

What is non-degenerate: the derivative (15) is nonlinear, the two functionals `W_v` differ, the
test statistic and the limit law are non-degenerate, and `ĉ_n` is random: `Ŵ_{n,v}(G*_n(w)) =
b̂_n + c(w)(1 + 1{v > 0})` for `n ≥ 1`, so `q̂_{n,v} = q_v + b̂_n` and `ĉ_n = c⋆ + b̂_n`,
`c⋆ = min{a, 2a}` (a computation not used in the proof). What is degenerate: the bootstrap is
exact (`G*_n` has law `L`), `Z ≡ 1` makes the sample average of `Ŵ_{n,v}` exact, and
`|T_i| = |c(x)| ≤ 1 < κ_n`, so the pre-test always selects the regime `b₀'Z = 0`, which is the
true one; consistency of `ĉ_n` is therefore exercised only through the term `h_ψ(b̂_n)`. -/
theorem intervalRegression_limsup_lowerRejection_inf'_genInv_example {a : ℝ} (ha1 : -1 < a)
    (ha2 : a < 1) :
    let g : LInf (Icc (-1 : ℝ) 1) := linfOfFun fun t => (t : ℝ)
    let θ₀ : ℝ × LInf (Icc (-1 : ℝ) 1) := ((0 : ℝ), intervalRegCritLInf (gaussianReal 0 1)
      (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1) 1)
      (Metric.isBounded_Icc _ _) (integrable_const _))
    let X : ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun x =>
      fstLineMap _ (max (-1) (min x 1)) + ((0 : ℝ), g)
    let θh : ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun n x => θ₀ + (((n : ℝ) + 1) ^ 2)⁻¹ • X x
    let Wh : ℝ → ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) → ℝ := fun v n x h =>
      intervalRegLowerDerivEst (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) n
        ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2) (θh n x).1 v h
    limsup (fun n : ℕ => gaussianReal 0 1 {x | ((n : ℝ) + 1) ^ 2 *
      (linfEval ℝ (Icc (-1 : ℝ) 1) (θh n x).1 (θh n x).2 - 0) <
        ({-1, 1} : Finset ℝ).inf' (Finset.insert_nonempty _ _) (fun v =>
          genInv (fun y => ((gaussianReal 0 1).map fun w => Wh v n x (X w)).real (Iic y))
            ((gaussianReal 0 1).real (Iic a)))}) atTop ≤
      gaussianReal 0 1 (Iic a) := by
  intro g θ₀ X θh Wh
  have hg : ∀ t : Icc (-1 : ℝ) 1, g t = t := linfOfFun_apply (M := 1) fun t =>
    abs_le.2 ⟨t.2.1, t.2.2⟩
  have hg0 : linfEval ℝ (Icc (-1 : ℝ) 1) 0 g = 0 := by
    rw [linfEval_apply_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1), hg]
  have hgmem : g ∈ evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) 0 := by
    rw [ZEstimator.mem_evalContSubmodule_linfEval_iff (by norm_num)]
    have : ⇑g = Subtype.val := funext hg
    rw [this]
    exact continuous_subtypeVal.continuousAt
  have hXc : Continuous X :=
    ((fstLineMap _).continuous.comp (continuous_const.max (continuous_id.min
      continuous_const))).add continuous_const
  have hclamp : ∀ x : ℝ, max (-1) (min x 1) ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × LInf (Icc (-1 : ℝ) 1)),
      K = (fun t => fstLineMap (Icc (-1 : ℝ) 1) t + ((0 : ℝ), g)) '' Icc (-1) 1 := ⟨_, rfl⟩
  have hXK : ∀ x, X x ∈ K := fun x => hKdef ▸ ⟨_, hclamp x, rfl⟩
  have hK : IsCompact K :=
    hKdef ▸ isCompact_Icc.image ((fstLineMap _).continuous.add continuous_const)
  have hKD : K ⊆ ((⊤ : Submodule ℝ ℝ).prod
      (evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) 0) :
        Set (ℝ × LInf (Icc (-1 : ℝ) 1))) := by
    rw [hKdef]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.add_mem _
      (SetLike.coe_subset_coe.2 (fstLineSubmodule_le 0) (mem_fstLineSubmodule.2 ⟨x, rfl⟩))
      (Submodule.mem_prod.2 ⟨Submodule.mem_top, hgmem⟩)
  have hLK : (gaussianReal 0 1).map X Kᶜ = 0 := by
    rw [Measure.map_apply hXc.measurable hK.isClosed.measurableSet.compl,
      preimage_compl, preimage_eq_univ_iff.2 (range_subset_iff.2 hXK), compl_univ,
      measure_empty]
  have hr2 : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) ^ 2 • (θh n x - θ₀)) atTop ((gaussianReal 0 1).map X) := by
    have : (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) ^ 2 • (θh n x - θ₀)) = fun _ => X := by
      funext n x
      simp only [θh]
      rw [add_sub_cancel_left, smul_inv_smul₀ (hr2 n).ne']
    rw [this]
    exact weakConv_const_map hXc.measurable
  -- the functionals `W_v` along `X`
  have hWX : ∀ v x, intervalRegLowerDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ))
      (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v (X x) =
        max (-1) (min x 1) * (1 + if 0 < v then 1 else 0) := by
    intro v x
    rw [intervalRegLowerDeriv_const_design]
    simp [X, fstLineMap_apply, hg0]
  have hWc : ∀ v, Continuous (intervalRegLowerDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ))
      (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v) := fun v =>
    continuous_intervalRegLowerDeriv aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (integrable_const _) (Icc (-1 : ℝ) 1) 0 v
  have hlaw : ∀ v, ((gaussianReal 0 1).map X).map (intervalRegLowerDeriv (gaussianReal 0 1)
      (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v) =
        (gaussianReal 0 1).map fun x => max (-1) (min x 1) *
          (1 + if 0 < v then (1 : ℝ) else 0) := by
    intro v
    rw [Measure.map_map (hWc v).measurable hXc.measurable]
    congr 1
    funext x
    exact hWX v x
  have hs : ∀ v : ℝ, (0 : ℝ) < 1 + if 0 < v then 1 else 0 := fun v => by
    split_ifs <;> norm_num
  have h := intervalRegression_limsup_lowerRejection_local_le_inf'_genInv
    (P := gaussianReal 0 1) (Z := fun _ : ℝ => (1 : ℝ)) (Yl := fun _ => 1) (Yu := fun _ => 2)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (integrable_const _) (Eventually.of_forall fun _ => by norm_num)
    (Metric.isBounded_Icc _ _) (b₀ := 0) (by norm_num) (μ := fun _ : ℕ => gaussianReal 0 1)
    (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2)
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (θs := fun _ => θ₀) (Eventually.of_forall fun _ => by simp [θ₀]) (θ' := 0) (zero_mem _)
    (by simp only [θ₀, sub_self, smul_zero]; exact tendsto_const_nhds) (θh := θh)
    (fun n x => ?_) hconv
    (fun η hη => ⟨_, hK, hKD, ?_⟩) (c₀ := 0) (Eventually.of_forall fun _ => ?_)
    ({-1, 1} : Finset ℝ) (Finset.insert_nonempty _ _) (fun u => ?_)
    (fun η hη => ⟨_, hK, hKD, ?_⟩) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ => X)
    (Wh := Wh) (Eventually.of_forall fun _ _ => hXc.aemeasurable)
    (fun v _ => Eventually.of_forall fun n x =>
      ((continuous_intervalRegLowerDerivEst _ _ _ _ _ _ _ _ _).comp hXc).aemeasurable)
    (fun ε hε => ?_) (fun v _ => ?_) (α := (gaussianReal 0 1).real (Iic a))
    (q := fun v => a * (1 + if 0 < v then 1 else 0)) (fun v _ ε hε => ?_)
    (β := gaussianReal 0 1 (Iic a)) (fun v _ => ?_)
  · exact h
  · -- `θ̂_n ∈ B × ℓ^∞(B)`
    have hle : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [n.cast_nonneg' (α := ℝ)])
    have h0 : 0 ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
    obtain ⟨h1, h2⟩ := hclamp x
    simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul, zero_add,
      add_zero]
    constructor <;> nlinarith
  · have e : (fun h : ℝ × LInf (Icc (-1 : ℝ) 1) => h + 0) = id := funext fun h => add_zero h
    rw [e, Measure.map_id, hLK]
    exact zero_le
  · show (0 : ℝ) ≤ linfEval ℝ (Icc (-1 : ℝ) 1) θ₀.1 θ₀.2
    rw [linfEval_intervalRegCritLInf (Metric.isBounded_Icc _ _) (integrable_const _)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    simp [intervalRegCrit, intervalRegIntegrand]
  · -- two directions represent every `W_u`
    by_cases hu : 0 < u
    · refine ⟨1, by simp, funext fun h => ?_⟩
      rw [intervalRegLowerDeriv_const_design, intervalRegLowerDeriv_const_design]
      simp [hu]
    · refine ⟨-1, by simp, funext fun h => ?_⟩
      rw [intervalRegLowerDeriv_const_design, intervalRegLowerDeriv_const_design]
      simp [hu, show ¬ (0 : ℝ) < -1 by norm_num]
  · rw [hLK]; exact zero_le
  · -- the bootstrap is exact
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun x hx => ?_)
    have hx' : ε < dBL ((gaussianReal 0 1).map X) ((gaussianReal 0 1).map X) := hx
    rw [(dBL_eq_zero_iff _ _).2 rfl] at hx'
    linarith
  · -- Assumption 4 for `Ŵ_{n,v}`
    refine derivEstConsistent_intervalRegLowerDerivEst (P := gaussianReal 0 1)
      (zf := fun _ : Unit => (1 : ℝ)) (ylf := fun _ => 1) (yuf := fun _ => 2)
      (X := fun _ (_ : ℝ) => ()) measurable_const measurable_const measurable_const
      (fun _ => measurable_const) (fun _ _ _ => indepFun_const_left () _)
      (fun _ => IdentDistrib.refl aemeasurable_const) (integrable_const _)
      (B := Icc (-1 : ℝ) 1) (b₀ := 0) (by rw [interior_Icc]; constructor <;> norm_num)
      (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2) (κ := fun n : ℕ => (n : ℝ) + 1)
      (bh := fun n x => (θh n x).1) (fun η hη => ⟨1, Eventually.of_forall fun n => ?_⟩)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      (Eventually.of_forall hr2) ?_ v
    · refine le_of_eq_of_le ?_ zero_le
      refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun x hx => ?_)
      have hx' : 1 < ((n : ℝ) + 1) ^ 2 * ‖(θh n x).1 - 0‖ := hx
      simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul,
        zero_add, add_zero, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 (hr2 n)), ← mul_assoc, mul_inv_cancel₀ (hr2 n).ne', one_mul]
        at hx'
      exact absurd (abs_le.2 ⟨(hclamp x).1, (hclamp x).2⟩) (not_le.2 hx')
    · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  · -- the quantile condition
    rw [hlaw]
    exact measureReal_map_clamp_mul_Iic ha1 ha2 (hs v) hε
  · -- the size bound
    rename_i hv
    have hcl : IsClosed {h : ℝ × LInf (Icc (-1 : ℝ) 1) | intervalRegLowerDeriv (gaussianReal 0 1)
        (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v h ≤
          ({-1, 1} : Finset ℝ).inf' (Finset.insert_nonempty _ _)
            (fun v => a * (1 + if 0 < v then 1 else 0))} :=
      isClosed_le (hWc v) continuous_const
    rw [Measure.map_apply hXc.measurable hcl.measurableSet]
    refine measure_mono fun x hx => ?_
    simp only [mem_preimage, mem_ofPred_eq, hWX] at hx
    have hle := ({-1, 1} : Finset ℝ).inf'_le (fun v => a * (1 + if 0 < v then (1 : ℝ) else 0)) hv
    have h1 : max (-1) (min x 1) ≤ a := by
      have := hx.trans hle
      exact le_of_mul_le_mul_right (by linarith) (hs v)
    exact setOf_max_neg_one_min_le_subset_Iic (by linarith) h1

end EstimatedExample

end EmpiricalProcess
