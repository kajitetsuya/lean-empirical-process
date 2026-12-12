/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosLocal
import EmpiricalProcess.Statistics.Contiguity
import EmpiricalProcess.Statistics.ContiguousAlternatives

/-!
# Fang and Santos (2019): local analysis through contiguity

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 3.4 "Local analysis" (Assumption 5, p. 393; Lemma 3.1, p. 394;
Theorem 3.3, pp. 394–395; Corollary 3.2, p. 396) and Supplementary Appendix, Section S.1
(Assumption S.1 (iv), the contiguity of the local laws; (S.10)). The theorems of
`Literature/FangSantosLocal.lean` take the local-alternative weak convergence
`r_n(θ̂_n − θ_n) ⇝ G₀` (Assumption 5 (ii)) and the bootstrap and derivative-estimator
assumptions (Assumptions 3 (ii) and 4) as hypotheses **under the local laws**. Given the joint
weak convergence of `(r_n(θ̂_n − θ₀), dQₙ/dPₙ)` under the null laws, this file derives
Assumption 5 (ii) (from contiguity and the regularity identity `hreg` for Le Cam's law; in the
centred Gaussian case contiguity and regularity both follow from the covariance condition
`hcov`), a tight form of (S.10), and Assumptions 3 (ii) and 4 under the local laws, and restates
Lemma 3.1, Theorem 3.3 and Corollary 3.2 with hypotheses under the null laws only. The tools are
contiguity and Le Cam's lemmas (van der Vaart and Wellner (2023), §3.11: Theorem 3.11.2,
Example 3.11.6, Theorem 3.11.7, and the centred case of Example 3.11.8). Contiguity and the joint
weak convergence are derived from the quadratic-mean-differentiable path (29) in
`EmpiricalProcess.Literature.FangSantosQMD`, given the joint weak convergence of the statistic
and the score sum.

## The model

Null laws `Pₙ` and local laws `Qₙ` of the data live on arbitrary measurable spaces `Ωₙ` (no
i.i.d. structure). The joint behaviour of the statistic and the alternatives under the null is
the weak convergence, under `Pₙ`, of `(r_n(θ̂_n − θ₀), dQₙ/dPₙ)` to a law `M` on `D × ℝ`, where
`dQₙ/dPₙ` is the library's `likelihoodRatio` (Radon–Nikodym density of the absolutely continuous
part). In the locally asymptotically normal case this is `(G₀, exp(Λ − σ²/2))` with `(G₀, Λ)`
jointly centred Gaussian, written `N.map (logNormalTilt σ²)`.

## Main declarations

* Transfer of hypotheses from `Pₙ` to `Qₙ ◁ Pₙ`: `Contiguous.weakConv_local` (Assumption 5 (ii)
  from Le Cam's third lemma, with limit `L ∘ (· − θ')⁻¹`, `L(B) = E 1_B(X) V`),
  `Contiguous.weakConv_local_of_leCamLaw_eq` (regular case: limit equal to the null limit),
  `Contiguous.derivEstConsistent` (Assumption 4), `Contiguous.forall_tendsto_measure`
  (Assumption 3 (ii) and any statement in outer probability),
  `leCamLaw_exists_isCompact_compl_le` (a tight form of the paper's (S.10): the local limit is
  concentrated on compacts inside `D₀`), and the auxiliary `Contiguous.exists_eventually_lt_atTop`.
* The Gaussian case: `contiguous_of_weakConv_logNormalTilt` (Le Cam's first lemma for a
  log-normal limit), `leCamLaw_map_logNormalTilt_eq` (the centred case (`μ = 0`) of
  Example 3.11.8, pp. 552–553, with the book's `ℝᵏ` replaced by a separable Banach space:
  Le Cam's law is the law of `G₀ + K`, `b(K) = Cov(b(G₀), Λ)`), and
  `weakConv_local_of_isGaussian` (contiguity, regularity and Assumption 5 (ii) together).
* Fang and Santos (2019) with hypotheses under the null:
  `HadamardDirDiff.weakConv_local_of_contiguous` (Lemma 3.1, without regularity),
  `HadamardDirDiff.rejection_local_of_contiguous` (Theorem 3.3),
  `HadamardDirDiff.tendsto_rejection_local_of_contiguous` (Theorem 3.3 (i)),
  `HadamardDirDiff.limsup_rejection_local_le_of_contiguous` (Corollary 3.2), and
  `HadamardDirDiff.limsup_rejection_local_le_of_isGaussian` (Corollary 3.2 for a Gaussian joint
  limit, contiguity and regularity derived). The variants `..._of_contiguous_of_map_fst_eq`
  assume that the null limit of `r_n(θ̂_n − θ₀)` is `L` itself (`M.map Prod.fst = L`), the case
  in which the bootstrap hypothesis under `Pₙ` is the paper's null Assumption 3 (ii).
* Non-vacuity: the Gaussian location experiment (`gaussShift t = N(t, 1)` against
  `N(0, 1)`, statistic `ω`, joint limit `gaussPair t`, the law of `(Z, tZ)`), with
  `weakConv_gaussShift`, `contiguous_gaussShift`, `leCamLaw_gaussPair`, and an `example` for each
  main theorem, for `φ(θ) = max{θ, 0}` in the Fang–Santos theorems.

## Deviations and scope

* The paper's local laws come from a quadratic-mean differentiable path (display (29)) and an
  asymptotically linear estimator; the joint weak convergence `hM` of the statistic and the
  likelihood ratio under the null is taken here as the hypothesis, for an arbitrary sequence of
  experiments. `EmpiricalProcess.Literature.FangSantosQMD` derives `hM` and contiguity from (29)
  and the joint weak convergence of the statistic and the score sum `𝔾ₙ g` under the null; that
  joint central limit theorem in `D × ℝ` remains a hypothesis for a general estimator.
* In the general (non-Gaussian) theorems contiguity `Qₙ ◁ Pₙ` is a hypothesis; regularity is the
  hypothesis `hreg` (Le Cam's law is the null limit `L` shifted by `θ'`). In the Gaussian theorems
  both are derived; regularity then rests on the covariance condition `hcov`,
  `Cov(b(G₀), Λ) = b(θ')` for `b ∈ D*`.
* A tight form of the paper's (S.10) (the local limit `G₀ + θ'` is concentrated on compacts
  inside `D₀`) is derived from the corresponding property of the null limit (`hcpt0`). The route
  of `Literature/FangSantosLocal.lean` without contiguity obtains it instead from
  `D₀ + θ' ⊆ D₀` (`exists_isCompact_map_add_compl_le`) or assumes it (`hcptθ`); the paper itself
  does not assume `D₀ + θ' ⊆ D₀`.
* In the theorems with a general `L`, `hboot` asks bootstrap consistency under `Pₙ` for the
  local limit `L`; this is the paper's null Assumption 3 (ii) only when `M.map Prod.fst = L`
  (the `_of_map_fst_eq` variants and the Gaussian theorems).
* The Gaussian results need `D` separable and complete (Mathlib's `Measure.ext_of_charFunDual`);
  the general results need only a normed space with its Borel σ-algebra.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal

section Transfer

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

/-- A uniform form of contiguity for sequences and arbitrary (not necessarily measurable or
monotone) sets: if `Qₙ ◁ Pₙ` and, for each `k`, `Pₙ(A_{k,n}) ≤ εₖ` for all large `n`, with
`εₖ → 0`, then for every `δ > 0` some `k` has `Qₙ(A_{k,n}) < δ` for all large `n`. -/
theorem Contiguous.exists_eventually_lt_atTop (h : Contiguous Q P atTop)
    (A : ℕ → ∀ n, Set (Ω n)) (ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (hP : ∀ k, ∀ᶠ n in atTop, P n (A k n) ≤ ε k) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ k, ∀ᶠ n in atTop, Q n (A k n) < δ := by
  classical
  by_contra hcon
  push Not at hcon
  have hfr : ∀ k, ∃ᶠ n in atTop, δ ≤ Q n (A k n) ∧ P n (A k n) ≤ ε k :=
    fun k => (hcon k).and_eventually (hP k)
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfr
  set B : ∀ n, Set (Ω n) := fun n => if hn : ∃ k, φ k = n then A hn.choose n else ∅ with hB
  have hBφ : ∀ k, B (φ k) = A k (φ k) := by
    intro k
    have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
    simp only [hB, hex, dite_true]
    rw [hφ.injective hex.choose_spec]
  have hPB : Tendsto (fun n => P n (B n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hε).2 η hη)
    filter_upwards [eventually_ge_atTop (φ K)] with n hn
    by_cases hex : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := hex
      rw [hBφ]
      exact (hφP k).2.trans (hK k (hφ.le_iff_le.1 hn)).le
    · simp [hB, hex]
  have hQB := (h.tendsto_measure le_rfl B hPB).comp hφ.tendsto_atTop
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hQB).2 δ hδ).exists
  simp only [Function.comp, hBφ] at hk
  exact absurd (hφP k).1 (not_le.2 hk)

/-- **Assumption 4 under contiguous alternatives**: if `Qₙ ◁ Pₙ`, consistency of the derivative
estimator (Assumption 4 of Fang and Santos (2019), `DerivEstConsistent`) under `Pₙ` implies it
under `Qₙ`. -/
theorem Contiguous.derivEstConsistent {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
    (h : Contiguous Q P atTop) {φh : ∀ n, Ω n → D → E} {φ' : D → E} {D₀ : Set D}
    (hA4 : DerivEstConsistent P φh φ' D₀) : DerivEstConsistent Q φh φ' D₀ := by
  intro K hK hKD ε hε η hη
  have := fun k : ℕ => hA4 K hK hKD ε hε (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose δ hδ hδev using this
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k, hk⟩ := h.exists_eventually_lt_atTop
    (fun k n => {ω | ∃ x ∈ thickening (δ k) K, ε < dist (φh n ω x) (φ' x)}) _ hlim hδev
    (ENNReal.ofReal_pos.2 hη)
  exact ⟨δ k, hδ k, hk.mono fun n hn => hn.le⟩

/-- **Outer-probability statements under contiguous alternatives**: if `Qₙ ◁ Pₙ` and, for every
`ε > 0`, `P*ₙ(Sε,ₙ) → 0`, then `Q*ₙ(Sε,ₙ) → 0`. This transfers Assumption 3 (ii) of Fang and
Santos (2019) (bootstrap consistency in outer probability) from `Pₙ` to `Qₙ`. -/
theorem Contiguous.forall_tendsto_measure (h : Contiguous Q P atTop)
    {S : ℝ → ∀ n, Set (Ω n)} (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n (S ε n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n (S ε n)) atTop (𝓝 0) :=
  fun ε hε => h.tendsto_measure le_rfl _ (hS ε hε)

end Transfer

section LeCamTight

variable {D : Type*} [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- Le Cam's limit law inherits concentration on compacts inside a set: if the first marginal of
`M` (the null limit law of the statistic) gives `Kᶜ` measure at most `η` for compacts `K ⊆ D₀`,
then so does `L(B) = E 1_B(X) V`. This is a tight form of the step (S.10) of Fang and Santos
(2019), "the local limit lies in `D₀`". Contiguity enters only through the Le Cam law being
finite (in Le Cam's third lemma it is a probability measure); the argument is the absolute
continuity of `L` with respect to the first marginal of `M`. -/
theorem leCamLaw_exists_isCompact_compl_le (M : Measure (D × ℝ))
    [IsFiniteMeasure (leCamLaw M)] {D₀ : Set D}
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      M.map Prod.fst Kᶜ ≤ ENNReal.ofReal η) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ leCamLaw M Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  have hfin : ∫⁻ p, ENNReal.ofReal p.2 ∂M ≠ ∞ := by
    have := leCamLaw_apply M MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at this
    rw [← this]; exact measure_ne_top _ _
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨η', hη', hη'δ⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' < δ := by
    rcases lt_or_ge δ 1 with h1 | h1
    · obtain ⟨a, ha1, ha2⟩ := exists_between hδ
      refine ⟨a.toReal, ENNReal.toReal_pos ha1.ne' (ne_top_of_lt (ha2.trans h1)), ?_⟩
      rwa [ENNReal.ofReal_toReal (ne_top_of_lt (ha2.trans h1))]
    · exact ⟨1 / 2, by norm_num, lt_of_lt_of_le (by norm_num) h1⟩
  obtain ⟨K, hK, hKD, hMK⟩ := hcpt η' hη'
  refine ⟨K, hK, hKD, ?_⟩
  have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  rw [Measure.map_apply measurable_fst hKm] at hMK
  rw [leCamLaw_apply M hKm]
  exact (hδε _ (hMK.trans_lt hη'δ)).le

end LeCamTight

section LocalWeakConv

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

/-- **Assumption 5 (ii) of Fang and Santos (2019) from contiguity** (Le Cam's third lemma,
van der Vaart and Wellner (2023), Theorem 3.11.7). Let `Pₙ` be the null laws of the data and
`Qₙ ◁ Pₙ` the local laws, `θ̂_n` the estimator, `θ_n` the local parameters with
`r_n(θ_n − θ₀) → θ'`. If under `Pₙ` the pair `(r_n(θ̂_n − θ₀), dQₙ/dPₙ)` converges weakly to `M`
in `D × ℝ`, then `L(B) = E 1_B(X) V`, `(X, V) ∼ M`, is a probability measure and, under `Qₙ`,
`r_n(θ̂_n − θ_n) ⇝ L ∘ (· − θ')⁻¹`. -/
theorem Contiguous.weakConv_local (hQP : Contiguous Q P atTop) {r : ℕ → ℝ} {θ₀ θ' : D}
    {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M) :
    IsProbabilityMeasure (leCamLaw M) ∧
      WeakConv Q (fun n ω => r n • (θh n ω - θs n)) atTop
        ((leCamLaw M).map fun h => h - θ') := by
  obtain ⟨hprob, h1⟩ := hQP.leCam_third hM
  refine ⟨hprob, ?_⟩
  have h2 := weakConv_add_const h1 (Y := fun n _ => -(r n • (θs n - θ₀))) (c := -θ')
    (tendsto_measure_dist_const_lt Q hlim.neg)
  have e1 : (fun n (ω : Ω n) => r n • (θh n ω - θ₀) + -(r n • (θs n - θ₀))) =
      fun n ω => r n • (θh n ω - θs n) := by
    funext n ω; rw [← smul_neg, ← smul_add, neg_sub, sub_add_sub_cancel]
  have e2 : (fun x : D => x + -θ') = fun x => x - θ' := funext fun x => (sub_eq_add_neg _ _).symm
  rwa [e1, e2] at h2

/-- **Assumption 5 (ii) of Fang and Santos (2019) for regular estimators under contiguous
alternatives.** As `Contiguous.weakConv_local`, if moreover Le Cam's law is the shift of a law
`L` by `θ'` (regularity: `L(B) = E 1_B(X) V` equals the law of `G₀ + θ'`, `G₀ ∼ L`), then
`r_n(θ̂_n − θ_n) ⇝ L` under `Qₙ`. -/
theorem Contiguous.weakConv_local_of_leCamLaw_eq (hQP : Contiguous Q P atTop) {r : ℕ → ℝ}
    {θ₀ θ' : D} {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    {L : Measure D} (hreg : leCamLaw M = L.map fun h => h + θ') :
    WeakConv Q (fun n ω => r n • (θh n ω - θs n)) atTop L := by
  have h := (hQP.weakConv_local hlim hM).2
  rwa [hreg, Measure.map_map (measurable_sub_const θ') (measurable_add_const θ'),
    show ((fun h : D => h - θ') ∘ fun h => h + θ') = id from
      funext fun h => add_sub_cancel_right h θ',
    Measure.map_id] at h

end LocalWeakConv

section GaussianShift

/-- The map `(x, v) ↦ (x, exp(v − s/2))`. If the statistic and the centred log-likelihood ratio
converge jointly to `(X, Λ)`, `Λ ∼ N(0, s)`, with `log dQ/dP = Λ − s/2` in the limit, the image of
the law of `(X, Λ)` is the joint limit law of the statistic and the likelihood ratio. -/
noncomputable def logNormalTilt {D : Type*} (s : ℝ) (p : D × ℝ) : D × ℝ :=
  (p.1, Real.exp (p.2 - s / 2))

/-- `logNormalTilt s` is continuous. -/
theorem continuous_logNormalTilt {D : Type*} [TopologicalSpace D] (s : ℝ) :
    Continuous (logNormalTilt (D := D) s) :=
  continuous_fst.prodMk (Real.continuous_exp.comp (continuous_snd.sub continuous_const))

/-- **Le Cam's first lemma, log-normal case** (van der Vaart and Wellner (2023), Theorem 3.11.2,
(i) ⇔ (iii), and the computation of Example 3.11.6, with `P` and `Q` interchanged): if under
`Pₙ` the pair `(Xₙ, dQₙ/dPₙ)` converges weakly to the image of a law `N` on `D × ℝ` under
`(x, v) ↦ (x, exp(v − σ²/2))`, where the second marginal of `N` is `N(0, σ²)`, then `Qₙ ◁ Pₙ`. -/
theorem contiguous_of_weakConv_logNormalTilt {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] {X : ∀ n, Ω n → D} {N : Measure (D × ℝ)}
    [IsProbabilityMeasure N] {v : ℝ≥0} (hsnd : N.map Prod.snd = gaussianReal 0 v)
    (hM : WeakConv P (fun n ω => (X n ω, likelihoodRatio (Q n) (P n) ω)) atTop
      (N.map (logNormalTilt (v : ℝ)))) :
    Contiguous Q P atTop := by
  refine (contiguous_iff_lintegral_eq_one (P := P) (Q := Q) (l := atTop)).2 ?_
  intro l' hl' _ ν _ hconv
  have h1 := hM.map (g := Prod.snd) continuous_snd
  have h2 : ν = (N.map (logNormalTilt (v : ℝ))).map Prod.snd :=
    WeakConv.unique hconv fun f => (h1 f).mono_left hl'
  have h3 : (N.map (logNormalTilt (D := D) (v : ℝ))).map Prod.snd =
      (gaussianReal (-(v : ℝ) / 2) v).map Real.exp := by
    rw [Measure.map_map measurable_snd (continuous_logNormalTilt _).measurable,
      show Prod.snd ∘ logNormalTilt (D := D) (v : ℝ) =
        Real.exp ∘ (fun t => t - (v : ℝ) / 2) ∘ Prod.snd from rfl,
      ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) measurable_snd, hsnd, gaussianReal_map_sub_const]
    congr 2
    ring
  rw [h2, h3, lintegral_ofReal_map_exp_gaussianReal, show -(v : ℝ) / 2 + v / 2 = 0 by ring]
  simp

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

open Complex in
/-- **The Gaussian shift in a separable Banach space** (the centred case (`μ = 0`) of
van der Vaart and Wellner (2023), Example 3.11.8, pp. 552–553, where the first coordinate is in
`ℝᵏ`; here it is in a separable Banach space). Let `N` be a centred Gaussian law on
`D × ℝ` (Mathlib's `IsGaussian`), `(X, Λ) ∼ N`, `σ² = Var Λ`, and let `K ∈ D` represent the
covariance with `Λ`: `Cov(b(X), Λ) = b(K)` for every `b ∈ D*`. Then Le Cam's law
`L(B) = E 1_B(X) exp(Λ − σ²/2)` is the law of `X + K`.

The proof compares characteristic functionals (Mathlib's `Measure.ext_of_charFunDual`, which
needs `D` separable and complete), computing `E e^{i b(X)} e^{Λ}` by analytic continuation
(`integral_cexp_mul_I_mul_cexp_of_char`). -/
theorem leCamLaw_map_logNormalTilt_eq [SecondCountableTopology D] [CompleteSpace D]
    (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) {K : D}
    (hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = b K) :
    leCamLaw (N.map (logNormalTilt Var[Prod.snd; N])) =
      (N.map Prod.fst).map fun h => h + K := by
  set s := Var[Prod.snd; N] with hs
  have hs0 : 0 ≤ s := variance_nonneg _ _
  have hlaw : ∀ ℓ : StrongDual ℝ (D × ℝ), N.map ℓ = gaussianReal 0 (Var[ℓ; N]).toNNReal := by
    intro ℓ
    rw [IsGaussian.map_eq_gaussianReal ℓ]
    congr 1
    exact hcent ℓ
  have hsnd : N.map Prod.snd = gaussianReal 0 s.toNNReal :=
    hlaw (ContinuousLinearMap.snd ℝ D ℝ)
  have hint : ∀ t : ℝ, Integrable (fun p : D × ℝ => Real.exp (t * p.2)) N := by
    intro t
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := s.toNNReal) t
    rw [← hsnd] at this
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).1 this
  have hchar : ∀ b : StrongDual ℝ D, ∀ u : ℝ,
      ∫ p, cexp ((b p.1 + u * p.2 : ℝ) * I) ∂N =
        cexp (-((Var[fun p : D × ℝ => b p.1; N] + 2 * u * b K + u ^ 2 * s : ℝ) : ℂ) / 2) := by
    intro b u
    set ℓ : StrongDual ℝ (D × ℝ) :=
      b.comp (ContinuousLinearMap.fst ℝ D ℝ) + u • ContinuousLinearMap.snd ℝ D ℝ with hℓdef
    have hℓ : ∀ p : D × ℝ, ℓ p = b p.1 + u * p.2 := fun p => by simp [ℓ]
    have hX : MemLp (fun p : D × ℝ => b p.1) 2 N :=
      IsGaussian.memLp_dual N (b.comp (ContinuousLinearMap.fst ℝ D ℝ)) 2 (by simp)
    have hY : MemLp (fun p : D × ℝ => u * p.2) 2 N :=
      (IsGaussian.memLp_dual N (ContinuousLinearMap.snd ℝ D ℝ) 2 (by simp)).const_mul u
    have hvar : Var[ℓ; N] = Var[fun p : D × ℝ => b p.1; N] + 2 * u * b K + u ^ 2 * s := by
      rw [show (ℓ : D × ℝ → ℝ) = fun p => b p.1 + u * p.2 from funext hℓ,
        variance_fun_add hX hY, covariance_const_mul_right, hcov b, variance_const_mul]
      ring
    calc ∫ p, cexp ((b p.1 + u * p.2 : ℝ) * I) ∂N = ∫ x, cexp (x * I) ∂(N.map ℓ) := by
          rw [integral_map ℓ.continuous.measurable.aemeasurable (by fun_prop)]
          simp only [hℓ]
      _ = charFun (N.map ℓ) 1 := by rw [charFun_apply_real]; simp
      _ = _ := by
          rw [hlaw ℓ, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _), hvar]
          push_cast
          ring_nf
  have htm : Measurable (logNormalTilt (D := D) s) := (continuous_logNormalTilt s).measurable
  have hfin : IsFiniteMeasure (leCamLaw (N.map (logNormalTilt s))) := by
    refine ⟨?_⟩
    rw [leCamLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
      lintegral_map (f := fun p : D × ℝ => ENNReal.ofReal p.2) (by fun_prop) htm]
    have : Integrable (fun p : D × ℝ => Real.exp (p.2 - s / 2)) N := by
      refine ((hint 1).const_mul (Real.exp (-(s / 2)))).congr (ae_of_all _ fun p => ?_)
      simp only [one_mul, ← Real.exp_add]
      ring_nf
    exact this.lintegral_lt_top
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  have h1 := integral_cexp_mul_I_mul_cexp_of_char (μ := N) (X := fun p => b p.1)
    (V := Prod.snd) (by fun_prop) measurable_snd hint (hchar b)
  have h0 := hchar b 0
  simp only [zero_mul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  have hR : charFunDual (N.map Prod.fst) b = cexp (-(Var[fun p : D × ℝ => b p.1; N] : ℂ) / 2) := by
    rw [charFunDual_apply, integral_map measurable_fst.aemeasurable (by fun_prop), h0]
  rw [charFunDual_map_add_const, hR, charFunDual_apply, leCamLaw,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_map htm.aemeasurable (by fun_prop)]
  have e : ∫ p, (ENNReal.ofReal (logNormalTilt s p).2).toReal •
      cexp (b (logNormalTilt s p).1 * I) ∂N =
      (∫ p, cexp (b p.1 * I) * cexp (p.2 : ℂ) ∂N) * cexp (-(s : ℂ) / 2) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [logNormalTilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

end GaussianShift

section GaussianLocal

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

/-- A centred Gaussian law: every continuous linear functional `ℓ` has law `N(0, Var ℓ)`. -/
theorem map_eq_gaussianReal_of_integral_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (N : Measure F) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ F, ∫ p, ℓ p ∂N = 0) (ℓ : StrongDual ℝ F) :
    N.map ℓ = gaussianReal 0 (Var[ℓ; N]).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal ℓ]
  congr 1
  exact hcent ℓ

/-- **Contiguity and Assumption 5 (ii) of Fang and Santos (2019) from a Gaussian joint limit**
(the local asymptotic normality route of Section 3.4, in the form of Le Cam's first and third
lemmas, van der Vaart and Wellner (2023), Theorems 3.11.2 and 3.11.7 and Examples 3.11.6
and 3.11.8). Let `D` be a separable Banach space. Suppose that under the null laws `Pₙ`,
`(r_n(θ̂_n − θ₀), dQₙ/dPₙ) ⇝ (G₀, exp(Λ − σ²/2))` with `(G₀, Λ) ∼ N` a centred Gaussian law on
`D × ℝ`, `σ² = Var Λ`, and that `Cov(b(G₀), Λ) = b(θ')` for every `b ∈ D*`, where
`r_n(θ_n − θ₀) → θ'`. Then `Qₙ ◁ Pₙ` and, under the local laws `Qₙ`,
`r_n(θ̂_n − θ_n) ⇝ G₀`: the estimator is regular, and Assumption 5 (ii) holds with the null limit
law `L = law(G₀)`.

The covariance condition identifies the drift of the local parameter with the shift that the
alternatives induce on `G₀` (for asymptotically linear estimators along a quadratic-mean
differentiable path it is the pathwise derivative of the parameter). -/
theorem weakConv_local_of_isGaussian [SecondCountableTopology D] [CompleteSpace D] {r : ℕ → ℝ}
    {θ₀ θ' : D} {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop
      (N.map (logNormalTilt Var[Prod.snd; N]))) :
    Contiguous Q P atTop ∧
      WeakConv Q (fun n ω => r n • (θh n ω - θs n)) atTop (N.map Prod.fst) := by
  have hsnd : N.map Prod.snd = gaussianReal 0 (Var[Prod.snd; N]).toNNReal :=
    map_eq_gaussianReal_of_integral_eq_zero N hcent (ContinuousLinearMap.snd ℝ D ℝ)
  have hM' : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop
      (N.map (logNormalTilt ((Var[Prod.snd; N]).toNNReal : ℝ))) := by
    rwa [Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hQP := contiguous_of_weakConv_logNormalTilt hsnd hM'
  exact ⟨hQP, hQP.weakConv_local_of_leCamLaw_eq hlim hM
    (leCamLaw_map_logNormalTilt_eq N hcent hcov)⟩

end GaussianLocal

section LocalTheorems

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

/-- **Lemma 3.1 of Fang and Santos (2019) under contiguous alternatives** (p. 394; Lemma S.1.1,
Supplementary Appendix p. 2), with Assumption 5 (ii) derived from Le Cam's third lemma. Let
`Qₙ ◁ Pₙ`, `θ_n ∈ D_φ` with `r_n(θ_n − θ₀) → θ' ∈ D₀`, and suppose that under `Pₙ`,
`(r_n(θ̂_n − θ₀), dQₙ/dPₙ) ⇝ M` in `D × ℝ`, with the first marginal of `M` concentrated on compacts
inside `D₀` (Assumption 5 (iii) under the null). Then, under `Qₙ`,
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(Z) − φ'(θ')` with `Z ∼ L`, `L(B) = E 1_B(X) V` and `(X, V) ∼ M`.

No regularity of `θ̂_n` is assumed: `Z` plays the role of the paper's `G₀ + θ'`, and its
concentration on compacts inside `D₀` (the paper's (S.10)) is derived from contiguity
(`leCamLaw_exists_isCompact_compl_le`). -/
theorem HadamardDirDiff.weakConv_local_of_contiguous (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      M.map Prod.fst Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv Q (fun n ω => r n • (φ (θh n ω) - φ (θs n))) atTop
      ((leCamLaw M).map fun h => φ' h - φ' θ') := by
  obtain ⟨hprob, hconv⟩ := hQP.weakConv_local hlim hM
  have hback : ((leCamLaw M).map fun h => h - θ').map (fun h => h + θ') = leCamLaw M := by
    rw [Measure.map_map (measurable_add_const θ') (measurable_sub_const θ'),
      show ((fun h : D => h + θ') ∘ fun h => h - θ') = id from
        funext fun h => sub_add_cancel h θ', Measure.map_id]
  have h := hφ.weakConv_local hφ' hr hθs hθ' hlim hθh hconv
    (by rw [hback]; exact leCamLaw_exists_isCompact_compl_le M hcpt0)
  have hm : Measurable fun h => φ' (h + θ') - φ' θ' :=
    (hφ'.measurable.comp (measurable_add_const θ')).sub_const _
  rwa [Measure.map_map hm (measurable_sub_const θ'),
    show ((fun h => φ' (h + θ') - φ' θ') ∘ fun h : D => h - θ') = fun h => φ' h - φ' θ' from
      funext fun h => by simp only [Function.comp, sub_add_cancel]] at h

end LocalTheorems

section RejectionTheorems

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Theorem 3.3 of Fang and Santos (2019) under contiguous alternatives** (pp. 394–395,
display (32); Theorem S.1.1, Supplementary Appendix p. 3), with every hypothesis on the local
laws `Qₙ` derived from hypotheses on the null laws `Pₙ`:

* Assumption 5 (ii) (`r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` under `Qₙ`) from `Qₙ ◁ Pₙ`, the joint weak
  convergence `(r_n(θ̂_n − θ₀), dQₙ/dPₙ) ⇝ M` under `Pₙ` and regularity
  (`L(B) = E 1_B(X) V` is the law of `G₀ + θ'`, `hreg`), through Le Cam's third lemma
  (`Contiguous.weakConv_local_of_leCamLaw_eq`);
* the paper's (S.10) (the law of `G₀ + θ'` is concentrated on compacts inside `D₀`) from the
  same property of the null limit law of `r_n(θ̂_n − θ₀)` (`hcpt0`,
  `leCamLaw_exists_isCompact_compl_le`);
* Assumption 3 (ii) and Assumption 4 under `Qₙ` from the same assumptions under `Pₙ`
  (`Contiguous.forall_tendsto_measure`, `Contiguous.derivEstConsistent`).

The conclusion is that of `HadamardDirDiff.rejection_local` under `Qₙ`. The bootstrap hypothesis
`hboot` asks consistency under `Pₙ` for the local limit `L`; it is the paper's null Assumption
3 (ii) only when the null limit `M.map Prod.fst` equals `L`
(`HadamardDirDiff.rejection_local_of_contiguous_of_map_fst_eq`). -/
theorem HadamardDirDiff.rejection_local_of_contiguous (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      M.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {L : Measure D} (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε))) :
    (L.map fun h => φ' (h + θ')) (Ioi c) ≤ liminf (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ∧
    limsup (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ (L.map fun h => φ' (h + θ')) (Ici c) := by
  have hprob := (hQP.weakConv_local hlim hM).1
  exact hφ.rejection_local hφ' hφ0 hr hlim hθh (hQP.weakConv_local_of_leCamLaw_eq hlim hM hreg)
    hcpt (by rw [← hreg]; exact leCamLaw_exists_isCompact_compl_le M hcpt0) hGm hφm
    (hQP.forall_tendsto_measure (S := fun ε n => {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) hboot)
    (hQP.derivEstConsistent hA4) hq

/-- **Theorem 3.3 (i) of Fang and Santos (2019) under contiguous alternatives** (p. 395; Remark
3.6, display (35), p. 396): under the hypotheses of
`HadamardDirDiff.rejection_local_of_contiguous`, if `c` is a continuity point of the cdf of
`φ'(G₀ + θ')`, the local rejection probability converges to `P(φ'(G₀ + θ') > c)`. As there,
`hboot` is the paper's null Assumption 3 (ii) only when `M.map Prod.fst = L`
(`HadamardDirDiff.tendsto_rejection_local_of_contiguous_of_map_fst_eq`). -/
theorem HadamardDirDiff.tendsto_rejection_local_of_contiguous
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      M.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {L : Measure D} (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map fun h => φ' (h + θ')) {c} = 0) :
    Tendsto (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop (𝓝 ((L.map fun h => φ' (h + θ')) (Ioi c))) := by
  have hprob := (hQP.weakConv_local hlim hM).1
  exact hφ.tendsto_rejection_local hφ' hφ0 hr hlim hθh
    (hQP.weakConv_local_of_leCamLaw_eq hlim hM hreg)
    hcpt (by rw [← hreg]; exact leCamLaw_exists_isCompact_compl_le M hcpt0) hGm hφm
    (hQP.forall_tendsto_measure (S := fun ε n => {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) hboot)
    (hQP.derivEstConsistent hA4) hq hcont

/-- **Corollary 3.2 of Fang and Santos (2019) under contiguous alternatives** (p. 396;
Corollary S.1.1, Supplementary Appendix p. 3): local size control for a convex, homogeneous
derivative, with the hypotheses on the local laws derived from the null laws as in
`HadamardDirDiff.rejection_local_of_contiguous`. As there, `hboot` is the paper's null
Assumption 3 (ii) only when `M.map Prod.fst = L`
(`HadamardDirDiff.limsup_rejection_local_le_of_contiguous_of_map_fst_eq`). -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_contiguous
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      M.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {L : Measure D} (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ ENNReal.ofReal α := by
  have hprob := (hQP.weakConv_local hlim hM).1
  exact hφ.limsup_rejection_local_le hφ' hφ0 hr hθs hnull hθ' hlim hθh
    (hQP.weakConv_local_of_leCamLaw_eq hlim hM hreg)
    hcpt (by rw [← hreg]; exact leCamLaw_exists_isCompact_compl_le M hcpt0) hGm hφm
    (hQP.forall_tendsto_measure (S := fun ε n => {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) hboot)
    (hQP.derivEstConsistent hA4) hq hcont hcvx hhom

/-- **Corollary 3.2 of Fang and Santos (2019) for a Gaussian (locally asymptotically normal)
joint limit** (p. 396; the setting of Section 3.4 with `G₀` Gaussian). Let `D` be a separable
Banach space and suppose that under the null laws `Pₙ`,
`(r_n(θ̂_n − θ₀), dQₙ/dPₙ) ⇝ (G₀, exp(Λ − σ²/2))`, `(G₀, Λ) ∼ N` centred Gaussian on `D × ℝ`,
`σ² = Var Λ`, with `Cov(b(G₀), Λ) = b(θ')` for `b ∈ D*` (`hcov`), where `r_n(θ_n − θ₀) → θ'`.
Then contiguity, Assumption 5 (ii) under `Qₙ` and regularity are derived
(`weakConv_local_of_isGaussian`), and the bootstrap and derivative-estimator assumptions are
needed only under `Pₙ`. With `L = law(G₀)` concentrated on compacts inside `D₀`, a convex
homogeneous derivative, the null `φ(θ_n) ≤ 0` and the cdf of `φ'(G₀)` continuous and increasing
at its `1 − α` quantile `c`, `limsup Q*(r_n φ(θ̂_n) > ĉ_n) ≤ α`. -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_isGaussian [SecondCountableTopology D]
    [CompleteSpace D] (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0)
    (hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = b θ')
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop
      (N.map (logNormalTilt Var[Prod.snd; N])))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      N.map Prod.fst Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) (N.map Prod.fst)}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → ((N.map Prod.fst).map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < ((N.map Prod.fst).map φ').real (Iic (c + ε)))
    (hcont : ((N.map Prod.fst).map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ ENNReal.ofReal α := by
  have htm := (continuous_logNormalTilt (D := D) Var[Prod.snd; N]).measurable
  have hfst : (N.map (logNormalTilt (D := D) Var[Prod.snd; N])).map Prod.fst = N.map Prod.fst := by
    rw [Measure.map_map measurable_fst htm]; rfl
  exact hφ.limsup_rejection_local_le_of_contiguous hφ' hφ0 hr hθs hnull hθ' hlim hθh
    (weakConv_local_of_isGaussian hlim N hcent hcov hM).1 hM (by rwa [hfst])
    (leCamLaw_map_logNormalTilt_eq N hcent hcov) hcpt hGm hφm hboot hA4 hq hcont hcvx hhom

/-- **Theorem 3.3 of Fang and Santos (2019) under contiguous alternatives, null limit `L`**: as
`HadamardDirDiff.rejection_local_of_contiguous`, when the null limit of `r_n(θ̂_n − θ₀)` is `L`
(`hML : M.map Prod.fst = L`). Then `hboot` is the paper's Assumption 3 (ii) under the null, and
the compactness hypothesis on `M.map Prod.fst` is that on `L`. -/
theorem HadamardDirDiff.rejection_local_of_contiguous_of_map_fst_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    {L : Measure D} (hML : M.map Prod.fst = L) (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε))) :
    (L.map fun h => φ' (h + θ')) (Ioi c) ≤ liminf (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ∧
    limsup (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ (L.map fun h => φ' (h + θ')) (Ici c) :=
  hφ.rejection_local_of_contiguous hφ' hφ0 hr hlim hθh hQP hM (hML ▸ hcpt) hreg hcpt hGm hφm
    hboot hA4 hq

/-- **Theorem 3.3 (i) of Fang and Santos (2019) under contiguous alternatives, null limit `L`**:
as `HadamardDirDiff.tendsto_rejection_local_of_contiguous`, with `hML : M.map Prod.fst = L` in
place of the compactness hypothesis on `M.map Prod.fst`. -/
theorem HadamardDirDiff.tendsto_rejection_local_of_contiguous_of_map_fst_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    {L : Measure D} (hML : M.map Prod.fst = L) (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map fun h => φ' (h + θ')) {c} = 0) :
    Tendsto (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop (𝓝 ((L.map fun h => φ' (h + θ')) (Ioi c))) :=
  hφ.tendsto_rejection_local_of_contiguous hφ' hφ0 hr hlim hθh hQP hM (hML ▸ hcpt) hreg hcpt
    hGm hφm hboot hA4 hq hcont

/-- **Corollary 3.2 of Fang and Santos (2019) under contiguous alternatives, null limit `L`**:
as `HadamardDirDiff.limsup_rejection_local_le_of_contiguous`, with `hML : M.map Prod.fst = L` in
place of the compactness hypothesis on `M.map Prod.fst`. -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_contiguous_of_map_fst_eq
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) (hQP : Contiguous Q P atTop)
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hM : WeakConv P (fun n ω => (r n • (θh n ω - θ₀), likelihoodRatio (Q n) (P n) ω)) atTop M)
    {L : Measure D} (hML : M.map Prod.fst = L) (hreg : leCamLaw M = L.map fun h => h + θ')
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent P φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => Q n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ ENNReal.ofReal α :=
  hφ.limsup_rejection_local_le_of_contiguous hφ' hφ0 hr hθs hnull hθ' hlim hθh hQP hM
    (hML ▸ hcpt) hreg hcpt hGm hφm hboot hA4 hq hcont hcvx hhom

end RejectionTheorems

section Examples

/-- The density `x ↦ exp(t x − t²/2)` of `N(t, 1)` with respect to `N(0, 1)`. -/
noncomputable def gaussShiftDensity (t x : ℝ) : ℝ := Real.exp (t * x - t ^ 2 / 2)

/-- The law `N(t, 1)`, written as `N(0, 1)` with density `gaussShiftDensity t`. -/
noncomputable def gaussShift (t : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (gaussShiftDensity t x)

/-- The density `gaussShiftDensity t` is measurable. -/
theorem measurable_gaussShiftDensity (t : ℝ) : Measurable (gaussShiftDensity t) := by
  unfold gaussShiftDensity; fun_prop

/-- `∫ exp(tx − t²/2) dN(0, 1)(x) = 1`, from the moment generating function of `N(0, 1)`. -/
theorem lintegral_gaussShiftDensity (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (gaussShiftDensity t x) ∂gaussianReal 0 1 = 1 := by
  have hint : Integrable (gaussShiftDensity t) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).const_mul
      (Real.exp (-(t ^ 2 / 2)))).congr (ae_of_all _ fun x => ?_)
    simp only [gaussShiftDensity, ← Real.exp_add]
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id] at hmgf
  have : ∫ x, gaussShiftDensity t x ∂gaussianReal 0 1 =
      Real.exp (-(t ^ 2 / 2)) * ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussShiftDensity, ← Real.exp_add]
    ring_nf
  rw [this, hmgf, ← Real.exp_add]
  simp

instance (t : ℝ) : IsProbabilityMeasure (gaussShift t) :=
  ⟨by rw [gaussShift, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_gaussShiftDensity t⟩

/-- The likelihood ratio `dN(t, 1)/dN(0, 1)` is `x ↦ exp(tx − t²/2)`, `N(0, 1)`-a.e. -/
theorem likelihoodRatio_gaussShift_ae (t : ℝ) :
    likelihoodRatio (gaussShift t) (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      gaussShiftDensity t := by
  filter_upwards [Measure.rnDeriv_withDensity (gaussianReal 0 1)
    (measurable_gaussShiftDensity t).ennreal_ofReal] with x hx
  rw [likelihoodRatio, gaussShift, hx]
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The map `x ↦ (x, t x)`. -/
noncomputable def gaussPairMap (t : ℝ) : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (t • ContinuousLinearMap.id ℝ ℝ)

/-- `gaussPairMap t x = (x, tx)`. -/
theorem gaussPairMap_apply (t x : ℝ) : gaussPairMap t x = (x, t * x) := by
  simp [gaussPairMap]

/-- The law of `(Z, tZ)`, `Z ∼ N(0, 1)`: the joint limit of the score statistic and the
log-likelihood ratio in the Gaussian location experiment. -/
noncomputable def gaussPair (t : ℝ) : Measure (ℝ × ℝ) := (gaussianReal 0 1).map (gaussPairMap t)

instance (t : ℝ) : IsGaussian (gaussPair t) := by unfold gaussPair; infer_instance

/-- `gaussPair t` is centred: every continuous linear functional has mean zero. -/
theorem integral_gaussPair (t : ℝ) (ℓ : StrongDual ℝ (ℝ × ℝ)) : ∫ p, ℓ p ∂gaussPair t = 0 := by
  rw [gaussPair, integral_map (gaussPairMap t).continuous.measurable.aemeasurable
    ℓ.continuous.aestronglyMeasurable]
  have := (ℓ.comp (gaussPairMap t)).integral_comp_comm
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  simp only [ContinuousLinearMap.comp_apply, id] at this
  rw [this, integral_id_gaussianReal, map_zero, map_zero]

/-- The first marginal of `gaussPair t` is `N(0, 1)`. -/
theorem map_fst_gaussPair (t : ℝ) : (gaussPair t).map Prod.fst = gaussianReal 0 1 := by
  rw [gaussPair, Measure.map_map measurable_fst (gaussPairMap t).continuous.measurable]
  have : Prod.fst ∘ gaussPairMap t = id := funext fun x => by simp [gaussPairMap_apply]
  rw [this, Measure.map_id]

/-- The second coordinate of `gaussPair t` has variance `t²`. -/
theorem variance_snd_gaussPair (t : ℝ) : Var[Prod.snd; gaussPair t] = t ^ 2 := by
  rw [gaussPair, variance_map measurable_snd.aemeasurable
    (gaussPairMap t).continuous.measurable.aemeasurable]
  have : Prod.snd ∘ gaussPairMap t = fun x => t * id x :=
    funext fun x => by simp [gaussPairMap_apply]
  rw [this, variance_const_mul, variance_id_gaussianReal]
  simp

/-- `Cov(b(Z), tZ) = b(t)` for `Z ∼ N(0, 1)` and `b ∈ ℝ*`. -/
theorem covariance_gaussPair (t : ℝ) (b : StrongDual ℝ ℝ) :
    cov[fun p => b p.1, Prod.snd; gaussPair t] = b t := by
  rw [gaussPair, covariance_map (by fun_prop) (by fun_prop)
    (gaussPairMap t).continuous.measurable.aemeasurable]
  have h1 : (fun p : ℝ × ℝ => b p.1) ∘ gaussPairMap t = fun x => b 1 * id x :=
    funext fun x => by
      simp only [Function.comp, gaussPairMap_apply, id]
      have h := b.map_smul x (1 : ℝ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h
      rw [h, mul_comm]
  have h2 : Prod.snd ∘ gaussPairMap t = fun x => t * id x :=
    funext fun x => by simp [gaussPairMap_apply]
  rw [h1, h2, covariance_const_mul_left, covariance_const_mul_right,
    covariance_self aemeasurable_id, variance_id_gaussianReal]
  rw [show t = t • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  simp only [NNReal.coe_one, mul_one]
  ring

/-- **The Gaussian location experiment** (`ω ∼ N(0, 1)` under the null, `ω ∼ N(t, 1)` under the
alternative, the same for every `n`): with the statistic `ω`, the pair
`(ω, dN(t, 1)/dN(0, 1)(ω))` has, under `N(0, 1)`, the law of `(Z, exp(tZ − t²/2))`,
`Z ∼ N(0, 1)`. -/
theorem weakConv_gaussShift (t : ℝ) {Y : ℕ → ℝ → ℝ} (hY : ∀ n ω, Y n ω = ω) :
    WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussianReal 0 1)
      (fun n ω => (Y n ω, likelihoodRatio (gaussShift t) (gaussianReal 0 1) ω)) atTop
      ((gaussPair t).map (logNormalTilt Var[Prod.snd; gaussPair t])) := by
  rw [variance_snd_gaussPair]
  intro f
  have hm : Measurable fun ω : ℝ =>
      f (ω, likelihoodRatio (gaussShift t) (gaussianReal 0 1) ω) :=
    f.continuous.measurable.comp (measurable_id.prodMk (measurable_likelihoodRatio _ _))
  have htm := (continuous_logNormalTilt (D := ℝ) (t ^ 2)).measurable
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [hY]
  rw [outerExp_eq_integral (isBoundedMap_comp f _) hm, integral_map htm.aemeasurable
    f.continuous.aestronglyMeasurable, gaussPair, integral_map
    (gaussPairMap t).continuous.measurable.aemeasurable
    (by exact (f.continuous.comp (continuous_logNormalTilt _)).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [likelihoodRatio_gaussShift_ae t] with ω hω
  rw [hω]
  simp only [logNormalTilt, gaussPairMap_apply, gaussShiftDensity]

/-- Contiguity of the Gaussian location alternatives, from `contiguous_of_weakConv_logNormalTilt`
(non-vacuity of Le Cam's first lemma in the log-normal case). -/
theorem contiguous_gaussShift (t : ℝ) :
    Contiguous (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t) (fun _ => gaussianReal 0 1)
      atTop := by
  have hsnd : (gaussPair t).map Prod.snd = gaussianReal 0 (Var[Prod.snd; gaussPair t]).toNNReal :=
    map_eq_gaussianReal_of_integral_eq_zero _ (integral_gaussPair t)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h := weakConv_gaussShift t (Y := fun _ ω => ω) fun _ _ => rfl
  rw [← Real.coe_toNNReal _ (variance_nonneg Prod.snd (gaussPair t))] at h
  exact contiguous_of_weakConv_logNormalTilt hsnd h

/-- Non-vacuity of `leCamLaw_map_logNormalTilt_eq`: for `(Z, tZ)`, `Z ∼ N(0, 1)`, Le Cam's law
is `N(t, 1)`, the law of `Z + t`. -/
theorem leCamLaw_gaussPair (t : ℝ) :
    leCamLaw ((gaussPair t).map (logNormalTilt Var[Prod.snd; gaussPair t])) =
      (gaussianReal 0 1).map fun h => h + t := by
  rw [← map_fst_gaussPair t]
  exact leCamLaw_map_logNormalTilt_eq _ (integral_gaussPair t) (covariance_gaussPair t)

/-- The first marginal of the joint limit of the Gaussian location experiment is `N(0, 1)`. -/
theorem map_fst_map_logNormalTilt_gaussPair (t : ℝ) :
    ((gaussPair t).map (logNormalTilt Var[Prod.snd; gaussPair t])).map Prod.fst =
      gaussianReal 0 1 := by
  rw [Measure.map_map measurable_fst (continuous_logNormalTilt _).measurable]
  exact map_fst_gaussPair t

/-- `(n + 1)(t/(n + 1) − 0) → t`. -/
theorem tendsto_succ_smul_div_succ (t : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (t / ((n : ℝ) + 1) - 0)) atTop (𝓝 t) :=
  tendsto_const_nhds.congr fun n => by rw [sub_zero, smul_eq_mul]; field_simp

/-- `(n + 1)(ω/(n + 1) − 0) = ω`. -/
theorem succ_smul_div_succ (n : ℕ) (ω : ℝ) : ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - 0) = ω := by
  rw [sub_zero, smul_eq_mul]; field_simp

/-- `n + 1 → ∞`. -/
theorem tendsto_natCast_add_one_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- `N(0, 1)` is concentrated on compacts (Assumption 5 (iii) with `D₀ = ℝ`). -/
theorem gaussianReal_exists_isCompact_compl_le (η : ℝ) (hη : 0 < η) :
    ∃ K, IsCompact K ∧ K ⊆ (univ : Set ℝ) ∧ gaussianReal 0 1 Kᶜ ≤ ENNReal.ofReal η :=
  (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun _ hK => ⟨hK.1, subset_univ _, hK.2⟩

/-- Non-vacuity of `Contiguous.weakConv_local` in the Gaussian location experiment: under
`N(t, 1)`, with `θ̂_n = ω/(n + 1)`, `θ_n = t/(n + 1)`, `r_n = n + 1`. -/
example (t : ℝ) :
    WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
      (fun n ω => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - t / ((n : ℝ) + 1))) atTop
      ((leCamLaw ((gaussPair t).map (logNormalTilt Var[Prod.snd; gaussPair t]))).map
        fun h => h - t) :=
  ((contiguous_gaussShift t).weakConv_local (θ₀ := (0 : ℝ)) (tendsto_succ_smul_div_succ t)
    (weakConv_gaussShift t succ_smul_div_succ)).2

/-- Non-vacuity of `Contiguous.weakConv_local_of_leCamLaw_eq`: `(ω − t) ⇝ N(0, 1)` under
`N(t, 1)`, derived from the null `N(0, 1)` through Le Cam's third lemma. -/
example (t : ℝ) :
    WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
      (fun n ω => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - t / ((n : ℝ) + 1))) atTop
      (gaussianReal 0 1) :=
  (contiguous_gaussShift t).weakConv_local_of_leCamLaw_eq (θ₀ := (0 : ℝ))
    (tendsto_succ_smul_div_succ t) (weakConv_gaussShift t succ_smul_div_succ)
    (leCamLaw_gaussPair t)

/-- Non-vacuity of `weakConv_local_of_isGaussian`: the Gaussian location experiment, with
contiguity and the local weak limit both derived. -/
example (t : ℝ) :
    Contiguous (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t) (fun _ => gaussianReal 0 1)
        atTop ∧
      WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
        (fun n ω => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - t / ((n : ℝ) + 1))) atTop
        (gaussianReal 0 1) := by
  have h := weakConv_local_of_isGaussian (θ₀ := (0 : ℝ)) (tendsto_succ_smul_div_succ t) _
    (integral_gaussPair t) (covariance_gaussPair t) (weakConv_gaussShift t succ_smul_div_succ)
  rw [map_fst_gaussPair] at h
  exact h

/-- Non-vacuity of `HadamardDirDiff.weakConv_local_of_contiguous` (Lemma 3.1 of Fang and Santos
(2019) under contiguous alternatives) for `φ(θ) = max{θ, 0}` at `θ₀ = 0` in the Gaussian
location experiment. -/
example (t : ℝ) :
    WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
      (fun n ω => ((n : ℝ) + 1) • (max (ω / ((n : ℝ) + 1)) 0 - max (t / ((n : ℝ) + 1)) 0))
      atTop ((leCamLaw ((gaussPair t).map (logNormalTilt Var[Prod.snd; gaussPair t]))).map
        fun h => max h 0 - max t 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.weakConv_local_of_contiguous (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) tendsto_natCast_add_one_atTop
    (Eventually.of_forall fun _ => trivial) trivial (tendsto_succ_smul_div_succ t)
    (fun _ _ => trivial) (contiguous_gaussShift t) (weakConv_gaussShift t succ_smul_div_succ)
    (by rw [map_fst_map_logNormalTilt_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)

/-- `P(max{G₀ + t, 0} = c) = 0` for `G₀ ∼ N(0, 1)` and `c > 0`. -/
theorem map_max_add_zero_gaussianReal_singleton {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + t) 0) {c} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have : (fun h : ℝ => max (h + t) 0) ⁻¹' {c} = {c - t} := by
    ext h
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hh
      rcases le_total (h + t) 0 with h' | h'
      · rw [max_eq_right h'] at hh; linarith
      · rw [max_eq_left h'] at hh; linarith
    · rintro rfl; rw [max_eq_left (by linarith)]; ring
  rw [this]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- Non-vacuity of `HadamardDirDiff.rejection_local_of_contiguous` (Theorem 3.3 of Fang and
Santos (2019) under contiguous alternatives): the test `(n + 1) max{θ̂_n, 0} > ĉ_n` in the Gaussian
location experiment, with the bootstrap and derivative-estimator hypotheses stated under the null
`N(0, 1)` only; the lower bound for the rejection probability under `N(t, 1)`. -/
example {c α : ℝ} (hc : 0 < c) (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) (t : ℝ) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + t) 0) (Ioi c) ≤ liminf (fun n : ℕ =>
      gaussShift t {ω : ℝ |
        genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
          ((n : ℝ) + 1) * max (ω / ((n : ℝ) + 1)) 0}) atTop := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hrej := hφ.rejection_local_of_contiguous (Ω := fun _ : ℕ => ℝ)
    (P := fun _ => gaussianReal 0 1) (Q := fun _ => gaussShift t)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp)
    tendsto_natCast_add_one_atTop (tendsto_succ_smul_div_succ t) (fun _ _ => trivial)
    (contiguous_gaussShift t) (weakConv_gaussShift t succ_smul_div_succ)
    (by rw [map_fst_map_logNormalTilt_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (leCamLaw_gaussPair t) gaussianReal_exists_isCompact_compl_le
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self _ _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα)
  exact hrej.1

/-- Non-vacuity of `HadamardDirDiff.tendsto_rejection_local_of_contiguous` (Theorem 3.3 (i) of
Fang and Santos (2019) under contiguous alternatives): in the setting of the previous example, the
rejection probability under `N(t, 1)` converges to the local power `P(max{G₀ + t, 0} > c)`,
`G₀ ∼ N(0, 1)`. -/
example {c α : ℝ} (hc : 0 < c) (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) (t : ℝ) :
    Tendsto (fun n : ℕ => gaussShift t {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (ω / ((n : ℝ) + 1)) 0}) atTop
      (𝓝 (((gaussianReal 0 1).map fun h : ℝ => max (h + t) 0) (Ioi c))) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.tendsto_rejection_local_of_contiguous (Ω := fun _ : ℕ => ℝ)
    (P := fun _ => gaussianReal 0 1) (Q := fun _ => gaussShift t)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp)
    tendsto_natCast_add_one_atTop (tendsto_succ_smul_div_succ t) (fun _ _ => trivial)
    (contiguous_gaussShift t) (weakConv_gaussShift t succ_smul_div_succ)
    (by rw [map_fst_map_logNormalTilt_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (leCamLaw_gaussPair t) gaussianReal_exists_isCompact_compl_le
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self _ _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα) (map_max_add_zero_gaussianReal_singleton hc t)

/-- Non-vacuity of `HadamardDirDiff.limsup_rejection_local_le_of_contiguous` (Corollary 3.2 of
Fang and Santos (2019) under contiguous alternatives): local size control of the test
`(n + 1) max{θ̂_n, 0} > ĉ_n` along the null alternatives `N(t, 1)`, `t ≤ 0`, with every
hypothesis stated under `N(0, 1)`. -/
example {c α : ℝ} (hc : 0 < c) (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) {t : ℝ}
    (ht : t ≤ 0) :
    limsup (fun n : ℕ => gaussShift t {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (ω / ((n : ℝ) + 1)) 0}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, max (t / ((n : ℝ) + 1)) 0 ≤ 0 :=
    Eventually.of_forall fun n => max_le (div_nonpos_of_nonpos_of_nonneg ht (by positivity))
      le_rfl
  have h1 := hφ.limsup_rejection_local_le_of_contiguous (Ω := fun _ : ℕ => ℝ)
    (P := fun _ => gaussianReal 0 1) (Q := fun _ => gaussShift t)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp)
    tendsto_natCast_add_one_atTop (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_succ_smul_div_succ t) (fun _ _ => trivial)
    (contiguous_gaussShift t) (weakConv_gaussShift t succ_smul_div_succ)
    (by rw [map_fst_map_logNormalTilt_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (leCamLaw_gaussPair t) gaussianReal_exists_isCompact_compl_le
    (W := fun _ => ℝ) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self _ _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα) (map_max_zero_gaussianReal_singleton hc)
    hcvx hhom
  exact h1

/-- Non-vacuity of `HadamardDirDiff.limsup_rejection_local_le_of_isGaussian` (Corollary 3.2 of
Fang and Santos (2019) for a Gaussian joint limit): as the previous example, with contiguity and
regularity derived from the Gaussian joint limit. -/
example {c α : ℝ} (hc : 0 < c) (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) {t : ℝ}
    (ht : t ≤ 0) :
    limsup (fun n : ℕ => gaussShift t {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (ω / ((n : ℝ) + 1)) 0}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, max (t / ((n : ℝ) + 1)) 0 ≤ 0 :=
    Eventually.of_forall fun n => max_le (div_nonpos_of_nonpos_of_nonneg ht (by positivity))
      le_rfl
  have h2 := hφ.limsup_rejection_local_le_of_isGaussian (Ω := fun _ : ℕ => ℝ)
    (P := fun _ => gaussianReal 0 1) (Q := fun _ => gaussShift t)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp)
    tendsto_natCast_add_one_atTop (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_succ_smul_div_succ t) (fun _ _ => trivial) (gaussPair t) (integral_gaussPair t)
    (covariance_gaussPair t) (weakConv_gaussShift t succ_smul_div_succ)
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun _ => ℝ) (ξ := fun _ => (gaussPair t).map Prod.fst) (Gs := fun _ _ w => w)
    (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self _ _) (derivEstConsistent_self _ _ _)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc) hcvx hhom
  rw [map_fst_gaussPair] at h2
  exact h2

/-- Non-vacuity of `Contiguous.derivEstConsistent`: Assumption 4 under `N(t, 1)` from Assumption 4
under `N(0, 1)`. -/
example (t : ℝ) : DerivEstConsistent (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
    (fun _ _ h => max h 0) (fun h : ℝ => max h 0) univ :=
  (contiguous_gaussShift t).derivEstConsistent (derivEstConsistent_self _ _ _)

/-- Non-vacuity of `Contiguous.forall_tendsto_measure`: the bootstrap-consistency hypothesis of
the examples under `N(t, 1)`, from the same statement under `N(0, 1)`. -/
example (t : ℝ) : ∀ ε : ℝ, 0 < ε → Tendsto (fun _ : ℕ => gaussShift t
    {_ω : ℝ | ε < dBL ((gaussianReal 0 1).map fun w : ℝ => w) (gaussianReal 0 1)}) atTop
      (𝓝 0) :=
  (contiguous_gaussShift t).forall_tendsto_measure (Ω := fun _ : ℕ => ℝ)
    (S := fun ε _ => {_ω : ℝ | ε < dBL ((gaussianReal 0 1).map fun w : ℝ => w) (gaussianReal 0 1)})
    (tendsto_measure_dBL_map_id_self _ _)

/-- `|ω|/(n + 1) → 0` in probability under `N(0, 1)`. -/
theorem tendsto_gaussianReal_abs_div_succ (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => gaussianReal 0 1 {ω : ℝ | ε < |ω| / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
  have hset : ∀ n : ℕ, {ω : ℝ | ε < |ω| / ((n : ℝ) + 1)} = {ω | ε * ((n : ℝ) + 1) < |ω|} := by
    intro n; ext ω
    simp only [mem_ofPred_eq]
    rw [lt_div_iff₀ (by positivity)]
  simp only [hset]
  have hanti : Antitone fun n : ℕ => {ω : ℝ | ε * ((n : ℝ) + 1) < |ω|} := by
    intro m k hmk ω (hω : ε * ((k : ℝ) + 1) < |ω|)
    show ε * ((m : ℝ) + 1) < |ω|
    have : ((m : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
    nlinarith
  have hI : (⋂ n : ℕ, {ω : ℝ | ε * ((n : ℝ) + 1) < |ω|}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (|ω| / ε)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  have := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun n => (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hI, measure_empty] at this

/-- Non-vacuity of `Contiguous.forall_tendsto_measure`, with contiguity used: `|ω|/(n + 1) → 0`
in probability under the alternatives `N(t, 1)`, transferred from the null `N(0, 1)` through
`contiguous_gaussShift`. -/
example (t : ℝ) : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => gaussShift t {ω : ℝ | ε < |ω| / ((n : ℝ) + 1)}) atTop (𝓝 0) :=
  (contiguous_gaussShift t).forall_tendsto_measure (Ω := fun _ : ℕ => ℝ)
    (S := fun ε n => {ω : ℝ | ε < |ω| / ((n : ℝ) + 1)}) tendsto_gaussianReal_abs_div_succ

end Examples

end EmpiricalProcess
