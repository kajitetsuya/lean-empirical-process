/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KacProcess
import EmpiricalProcess.Bootstrap.FiniteEnvelope
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Weak.Marginals
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The envelope tail of a Donsker class: Proposition A.2.3, Lemma 2.3.9 and Corollary 2.3.13

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Proposition A.2.3 (p. 605), Lemmas 2.3.9 and 2.3.11 and Corollary 2.3.13 (pp. 177–179).

A Donsker class satisfies `t² P*(‖f − Pf‖_𝓕 > t) → 0` (Corollary 2.3.13). The book derives this
from Lemma 2.3.9, whose proof uses that the norm of the tight Gaussian limit has moments of all
orders (Proposition A.2.3). This file proves that moment bound for tight laws on `ℓ^∞(T)` with
centered Gaussian marginals, identifies the marginals of the Donsker limit, and so derives the weak
second moment `hwm` and an envelope `F` with `t² P(F > t) → 0` from the library's Donsker
conditions. The envelope tail hypotheses of the Kac and bootstrap theorems are then discharged.

## Main results

* `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian`: **Fernique's theorem on `ℓ^∞(T)`**
  (the integrability in Proposition A.2.3): a tight Borel probability measure on `ℓ^∞(T)` with
  centered Gaussian finite-dimensional marginals has `∫ exp(β ‖z‖²) dν < ∞` for some `β > 0`;
  `lintegral_enorm_sq_ne_top_of_isGaussian`: `∫ ‖z‖² dν < ∞`. Supporting:
  `exists_seq_ae_norm_sub_lt_abs_apply` (a tight law is normed by countably many coordinates).
* `map_coordVec_eq_multivariateGaussian_of_weakConv`: the marginals of any weak limit of `𝔾ₙ`
  are `N(0, (cov(f(X₀), g(X₀))))`; `lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`: the
  hypothesis `hν2` for a tight limit; `lintegral_enorm_sq_ne_top_of_donsker`: the hypothesis
  `hA23` (for every weak limit) under the library's Donsker conditions.
* **Corollary 2.3.13**: `tendsto_sq_mul_measure_lt_iSup_centered_of_tight` and
  `tendsto_sq_mul_measure_lt_iSup_centered_of_donsker` (the hypothesis `hwm`, general sample
  space), `IsDonskerL2.tendsto_sq_mul_measure_lt_iSup_centered` and
  `IsDonsker.tendsto_sq_mul_measure_lt_iSup_centered` (in terms of `P`);
  `exists_envelope_tendsto_sq_mul_measure_lt_of_weakMoment` and
  `IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt` (the second assertion: an integrable
  envelope `F` with `t² P(F > t) → 0`). Supporting:
  `measurable_iSup_enorm_sub_integral_of_pointwise`.
* **Lemma 2.3.11** for Donsker classes:
  `IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le` ((ii) ⇒ (iii)),
  `IsDonsker.exists_eventually_lintegral_empProcSup_pairDiff_le` ((i) ⇒ (iii), through the
  library's (i) ⇒ (ii), `IsDonsker.isDonskerL2`), with (iii) over countable subclasses
  `𝓖 ⊆ 𝓕`, and the uniform mean bounds
  `IsDonskerL2.exists_lintegral_empProcSup_le`, `IsDonsker.exists_lintegral_empProcSup_le`.
* **Discharges** of the envelope tail condition `t² P(G > t) → 0` (`hGt`) and of `hν2`, `hA23`,
  `hwm`: `exists_piSumOuterMean_centered_le_of_donsker`,
  `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_pointwise` (Theorem 3.7.1,
  first clause), `IsDonskerL2.exists_piSumOuterMean_centered_le_of_integrable`,
  `IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le_of_integrable`,
  `IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le_of_integrable` and
  `IsDonskerL2.kac_weakConv_of_integrable` (Theorem 3.6.6, "Donsker ⇒ Kac", p. 491).

## Deviations from the book

* Proposition A.2.3 is stated in the book for mean-zero separable Gaussian processes with
  `‖X‖ < ∞` almost surely, with the sharp condition `β σ²(X) < 1/2` for `E exp(β‖X‖²) < ∞`.
  Here the law is a tight Borel measure on `ℓ^∞(T)` whose finite-dimensional marginals are
  centered Gaussian, only the existence of some `β > 0` is proved (by Fernique's argument instead
  of Borell's inequality), and the converse direction is not formalized.
* Lemma 2.3.9 and Corollary 2.3.13 are proved in the library's framework: the class is pointwise
  measurable (Example 2.3.4, p. 174) with an integrable envelope, and its members are in
  `L₂(P)` (the book obtains `var f(X₀) < ∞` from the Gaussian marginal limit, p. 177). In the
  book Corollary 2.3.13 holds for every Donsker class, with outer probabilities.
* The book leaves the envelope of the second assertion of Corollary 2.3.13 implicit
  ("Consequently", from `|f| ≤ ‖f − Pf‖*_𝓕 + ‖Pf‖_𝓕`); here it is `‖f − Pf‖_𝓕 + |PG|`,
  measurable by pointwise measurability.
* Lemma 2.3.11 is proved for the empirical process only (`Zᵢ(f) = f(Xᵢ) − Pf`), with the
  library's `ε`-`δ` forms and the uncentred `L₂(P)` distance, as in
  `EmpiricalProcess.Symmetrization.DonskerMoments`; condition (iii) is stated over countable
  subclasses `𝓖 ⊆ 𝓕`.

## Related files

* The converse "Kac ⇒ Donsker" of Theorem 3.6.6 (p. 491) and the equivalence are in
  `EmpiricalProcess.Statistics.KacDonskerConverse` (`IsKac.isDonsker`, `isKac_iff_isDonsker`).

## Not formalized

* The uniform moment bounds for `r ∈ (0, 2)`, `r ≠ 1`, and their convergence (last assertion
  of Lemma 2.3.11) without a moment condition on the envelope. (The first assertion of
  Lemma 2.3.9, `x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0`, is in `EmpiricalProcess.Symmetrization.UniformTail`;
  integrating its tails is not done.) The bound for `r = 1` under stochastic
  boundedness (no moment condition beyond an integrable envelope; pointwise measurable class)
  and the convergence for `0 < r ≤ p` under `P G^p < ∞`, `p ≥ 2`, are in
  `EmpiricalProcess.Symmetrization.MomentConvergence`.
* Proposition A.2.3 for Gaussian processes that are separable but not tight, the sharp constant,
  and Proposition A.2.4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EmpiricalProcess

section GaussianMoment

variable {T : Type*}

/-- In `ℓ^∞(T)` with `T` nonempty, the norm is approached by coordinates: for every `ε > 0` there
is `t` with `‖z‖ − ε < |z t|`. -/
theorem exists_norm_sub_lt_abs_apply [Nonempty T] (z : LInf T) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ‖z‖ - ε < |z t| := by
  by_contra h
  push Not at h
  rcases lt_or_ge (‖z‖ - ε) 0 with hneg | hnn
  · obtain ⟨t⟩ := ‹Nonempty T›
    exact absurd ((h t).trans_lt hneg) (not_lt.2 (abs_nonneg _))
  · have := lp.norm_le_of_forall_le hnn fun t => by rw [Real.norm_eq_abs]; exact h t
    linarith

/-- **A tight law on `ℓ^∞(T)` is normed by countably many coordinates**: there is a sequence
`e : ℕ → T` with `‖z‖ = sup_i |z(e i)|` for `ν`-almost every `z`, in the form
`∀ ε > 0, ∃ i, ‖z‖ − ε < |z(e i)|`. The law is concentrated on the separable set `⋃ₘ Kₘ` of
the compacts from tightness; coordinates norming a countable dense subset of it norm its
closure. -/
theorem exists_seq_ae_norm_sub_lt_abs_apply [Nonempty T] {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∃ e : ℕ → T, ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ i, ‖z‖ - ε < |z (e i)| := by
  choose K hK hνK using fun m : ℕ => hν (1 / ((m : ℝ) + 1)) (by positivity)
  set S := ⋃ m, K m with hSdef
  have hS : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun m => (hK m).isSeparable
  obtain ⟨D, hDc, hSD⟩ := hS
  choose t ht using fun (d : LInf T) (n : ℕ) =>
    exists_norm_sub_lt_abs_apply d (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  set A : Set T := insert (Classical.arbitrary T) (⋃ d ∈ D, range (t d)) with hAdef
  have hAc : A.Countable := (hDc.biUnion fun d _ => countable_range _).insert _
  obtain ⟨e, he⟩ := hAc.exists_eq_range (insert_nonempty _ _)
  refine ⟨e, ?_⟩
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun m => (hK m).isClosed.measurableSet
  have hS1 : ν S = 1 := by
    refine le_antisymm prob_le_one ?_
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (1 - 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, ENNReal.ofReal_one] at hlim
    exact le_of_tendsto' hlim fun m => (hνK m).trans (measure_mono (subset_iUnion K m))
  filter_upwards [(mem_ae_iff_prob_eq_one hSm).2 hS1] with z hz ε hε
  obtain ⟨d, hdD, hzd⟩ := Metric.mem_closure_iff.1 (hSD hz) (ε / 3) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have htA : t d n ∈ A := mem_insert_of_mem _ (mem_biUnion hdD (mem_range_self n))
  rw [he] at htA
  obtain ⟨i, hi⟩ := htA
  refine ⟨i, ?_⟩
  rw [hi]
  have h1 := ht d n
  have h2 := abs_apply_sub_le z d (t d n)
  have h3 : ‖z‖ - ‖d‖ ≤ ‖z - d‖ := norm_sub_norm_le z d
  rw [dist_eq_norm] at hzd
  have h4 : |d (t d n)| - |z (t d n)| ≤ |z (t d n) - d (t d n)| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  linarith

/-- **Fernique's theorem on `ℓ^∞(T)`** (the integrability part of Proposition A.2.3, p. 605): a
tight Borel probability measure `ν` on `ℓ^∞(T)` whose finite-dimensional marginals are centered
Gaussian has `∫ exp(β ‖z‖²) dν < ∞` for some `β > 0`. The proof applies Fernique's theorem for
rotation-invariant laws (Mathlib's `lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self`) to
the marginals in `ℝ^k` with the maximum norm, at one radius `a` with `ν(‖z‖ ≤ a) > 3/4`; the
resulting bound does not depend on `k`, and `‖z‖` is the increasing limit of finite maxima of
coordinates `ν`-almost surely (`exists_seq_ae_norm_sub_lt_abs_apply`). The book's
Proposition A.2.3 is stated for separable Gaussian processes and also identifies the optimal
`β` (`β σ²(X) < 1/2` with `σ²(X) = sup_t var X_t`); here `β` is not identified. -/
theorem exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hgauss : ∀ k (c : Fin k → T), IsGaussian (ν.map (coordVec c)))
    (hmean : ∀ k (c : Fin k → T), ∫ x, x ∂(ν.map (coordVec c)) = 0) :
    ∃ β : ℝ, 0 < β ∧ ∫⁻ z, ENNReal.ofReal (Real.exp (β * ‖z‖ ^ 2)) ∂ν < ⊤ := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨1, one_pos, ?_⟩
    have h0 : ∀ z : LInf T, ‖z‖ = 0 := fun z =>
      le_antisymm (lp.norm_le_of_forall_le le_rfl fun t => isEmptyElim t) (norm_nonneg z)
    simp [h0]
  obtain ⟨e, he⟩ := exists_seq_ae_norm_sub_lt_abs_apply hν
  -- a radius `a` with `ν(‖z‖ ≤ a) > 3/4`
  set s : ℕ → Set (LInf T) := fun n => {z | ‖z‖ ≤ (n : ℝ) + 1} with hsdef
  have hsm : Monotone s := fun m n hmn z hz => by
    simp only [s, mem_ofPred_eq] at hz ⊢
    exact hz.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsU : (⋃ n, s n) = univ := eq_univ_of_forall fun z => mem_iUnion.2
    ⟨⌈‖z‖⌉₊, by simp only [s, mem_ofPred_eq]; linarith [Nat.le_ceil ‖z‖]⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hsm
  rw [hsU, measure_univ] at hlim
  set c : ℝ≥0∞ := 3 / 4 with hcdef
  have hc1 : c < 1 := by
    rw [hcdef, ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]; norm_num
  have hc2 : (2 : ℝ≥0∞)⁻¹ < c := by
    rw [hcdef, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num),
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    norm_num
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hc1)).exists
  set a : ℝ := (N : ℝ) + 1 with hadef
  have ha : 0 < a := by positivity
  set β : ℝ := Fernique.logRatio c * a⁻¹ ^ 2 with hβdef
  have hβ : 0 < β := mul_pos (Fernique.logRatio_pos hc2 hc1) (by positivity)
  set B : ℝ≥0∞ := .ofReal (Real.exp (Fernique.logRatio c)) +
    ∑' n : ℕ, .ofReal (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n)) with hBdef
  have hB : B < ⊤ := by
    have hc_lt_top : c < ⊤ := hc1.trans ENNReal.one_lt_top
    have hc_one_sub_lt_top : 1 - c < ⊤ := lt_top_of_lt (b := 2) (tsub_le_self.trans_lt (by simp))
    have h_one_sub_lt_self : 1 - c < c := by
      refine ENNReal.sub_lt_of_lt_add hc1.le ?_
      rw [← two_mul]
      rwa [inv_eq_one_div, ENNReal.div_lt_iff (by simp) (by simp), mul_comm] at hc2
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
    refine Summable.tsum_ofReal_lt_top <|
      Real.summable_exp_nat_mul_of_ge ?_ (fun i ↦ mod_cast (Nat.lt_pow_self (by simp)).le)
    refine mul_neg_of_neg_of_pos (by simp) (Real.log_pos ?_)
    simp only [ENNReal.toReal_div, one_lt_div_iff, ENNReal.toReal_pos_iff, tsub_pos_iff_lt, hc1,
      hc_one_sub_lt_top, and_self, true_and]
    rw [ENNReal.toReal_lt_toReal hc_one_sub_lt_top.ne hc_lt_top.ne]
    exact .inl h_one_sub_lt_self
  -- finite maxima of coordinates
  set w : ℕ → LInf T → ℝ := fun m z => ⨆ j : Fin m, |z (e j)| with hwdef
  have hw0 : ∀ m z, 0 ≤ w m z := fun m z => Real.iSup_nonneg fun j => abs_nonneg _
  have hwle : ∀ m z, w m z ≤ ‖z‖ := fun m z =>
    Real.iSup_le (fun j => abs_apply_le_norm z _) (norm_nonneg z)
  have hwge : ∀ m z (i : ℕ), i < m → |z (e i)| ≤ w m z := fun m z i hi =>
    le_ciSup (f := fun j : Fin m => |z (e j)|) (Finite.bddAbove_range _) ⟨i, hi⟩
  have hwmono : ∀ z, Monotone fun m => w m z := fun z m m' hmm' =>
    Real.iSup_le (fun j => hwge m' z j (lt_of_lt_of_le j.2 hmm')) (hw0 m' z)
  have hwm : ∀ m, Measurable (w m) := fun m =>
    Measurable.iSup fun j => (continuous_apply_linf (e j)).abs.measurable
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (β * x ^ 2)) with hFdef
  have hFmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → F x ≤ F y := fun x y hx hxy =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hβ.le))
  have hFc : Continuous F :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_pow 2)))
  -- the uniform bound on the marginals
  have hbd : ∀ m, ∫⁻ z, F (w m z) ∂ν ≤ B := by
    intro m
    set cm : Fin m → T := fun j => e j
    set L := EuclideanSpace.equiv (Fin m) ℝ
    have := hgauss m cm
    set μm : Measure (Fin m → ℝ) := (ν.map (coordVec cm)).map L with hμm
    have hmeasπ : Measurable fun z => L (coordVec cm z) :=
      L.continuous.measurable.comp (continuous_coordVec cm).measurable
    have hμm' : μm = ν.map fun z => L (coordVec cm z) :=
      Measure.map_map L.continuous.measurable (continuous_coordVec cm).measurable
    have hπ : ∀ z, ‖L (coordVec cm z)‖ ≤ ‖z‖ := fun z =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => by
        rw [Real.norm_eq_abs]; exact abs_apply_le_norm z (cm j)
    have hwπ : ∀ z, w m z ≤ ‖L (coordVec cm z)‖ := fun z =>
      Real.iSup_le (fun j => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (L (coordVec cm z)) j) (norm_nonneg _)
    have hmean' : μm[id] = 0 := by
      rw [hμm, integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, hmean m cm, map_zero]
    have hrot := IsGaussian.map_rotation_eq_self hmean' (-(Real.pi / 4))
    have hcm : c ≤ μm {x | ‖x‖ ≤ a} := by
      refine hN.le.trans ?_
      rw [hμm']
      refine (measure_mono fun z hz => ?_).trans (Measure.le_map_apply hmeasπ.aemeasurable _)
      simp only [s, mem_ofPred_eq, mem_preimage] at hz ⊢
      exact (hπ z).trans hz
    have hbound : ∫⁻ x, F ‖x‖ ∂μm ≤ B :=
      lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self hrot hcm hc2
    rw [hμm', lintegral_map (f := fun x : Fin m → ℝ => F ‖x‖)
      (hFc.measurable.comp continuous_norm.measurable) hmeasπ] at hbound
    exact (lintegral_mono fun z => hFmono _ _ (hw0 m z) (hwπ z)).trans hbound
  -- pass to the limit
  refine ⟨β, hβ, lt_of_le_of_lt ?_ hB⟩
  have htend : ∀ᵐ z ∂ν, Tendsto (fun m => F (w m z)) atTop (𝓝 (F ‖z‖)) := by
    filter_upwards [he] with z hz
    refine (hFc.tendsto _).comp (tendsto_order.2 ⟨fun b hb => ?_, fun b hb =>
      Eventually.of_forall fun m => (hwle m z).trans_lt hb⟩)
    obtain ⟨i, hi⟩ := hz (‖z‖ - b) (sub_pos.2 hb)
    filter_upwards [eventually_gt_atTop i] with m hm
    have := hwge m z i hm
    linarith
  have hlim' := lintegral_tendsto_of_tendsto_of_monotone
    (fun m => (hFc.measurable.comp (hwm m)).aemeasurable)
    (ae_of_all _ fun z m m' hmm' => hFmono _ _ (hw0 m z) (hwmono z hmm')) htend
  exact le_of_tendsto' hlim' hbd

/-- **The second moment of a tight centered Gaussian law on `ℓ^∞(T)`** (order two of the remark
before Proposition A.2.3, p. 605, that the norm has moments of all orders, as cited in the proof
of Lemma 2.3.9, p. 177): `∫ ‖z‖² dν < ∞`, from
`exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian` and `β x ≤ exp(β x)`. This is the
hypothesis `hν2` of Lemma 2.3.9 in the library. -/
theorem lintegral_enorm_sq_ne_top_of_isGaussian {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hgauss : ∀ k (c : Fin k → T), IsGaussian (ν.map (coordVec c)))
    (hmean : ∀ k (c : Fin k → T), ∫ x, x ∂(ν.map (coordVec c)) = 0) :
    ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  obtain ⟨β, hβ, hint⟩ := exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian hν hgauss hmean
  have hpt : ∀ z : LInf T, ‖z‖ₑ ^ 2 ≤
      ENNReal.ofReal β⁻¹ * ENNReal.ofReal (Real.exp (β * ‖z‖ ^ 2)) := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.add_one_le_exp (β * ‖z‖ ^ 2)
    calc ‖z‖ ^ 2 = β⁻¹ * (β * ‖z‖ ^ 2) := by field_simp
      _ ≤ β⁻¹ * Real.exp (β * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hβ.le)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint.ne

end GaussianMoment

/-! ### The Donsker limit: Gaussian marginals and the second moment -/

section Limit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The marginals of any weak limit of `𝔾ₙ` are centered Gaussian**: if `𝔾ₙ ⇝ ν` in
`ℓ^∞(𝓕)`, then for members `φ₁, …, φ_k` the law of `(z(φ_j))_j` under `ν` is
`N(0, (cov(φ_j(X₀), φ_l(X₀)))_{j,l})` (the multivariate central limit theorem and uniqueness of
weak limits). No tightness of `ν` is used. -/
theorem map_coordVec_eq_multivariateGaussian_of_weakConv (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) {k : ℕ} (φ : Fin k → 𝓕) :
    ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
  have h := tendstoInDistribution_empProcLInf_marginal hX hind hid hFm hGi hG hf2 φ
  have hw' := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ)
    (fun n => measurable_coordVec_empProcLInf hX hFm hGi hG φ n) measurable_id).2 h
  rw [Measure.map_id] at hw'
  exact (hw.map (continuous_coordVec φ)).unique hw'

/-- **Proposition A.2.3 for the Donsker limit** (p. 605, order two): a tight weak limit `ν` of
`𝔾ₙ` in `ℓ^∞(𝓕)` has `E_ν ‖z‖² < ∞`. This discharges the hypothesis `hν2` wherever the limit
is tight (`exists_weakConv_empProcLInf` provides a tight limit; see also
`lintegral_enorm_sq_ne_top_of_donsker`). -/
theorem lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) :
    ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ :=
  lintegral_enorm_sq_ne_top_of_isGaussian htight
    (fun k c => by
      rw [map_coordVec_eq_multivariateGaussian_of_weakConv hX hind hid hFm hGi hG hf2 hw c]
      infer_instance)
    (fun k c => by
      rw [map_coordVec_eq_multivariateGaussian_of_weakConv hX hind hid hFm hGi hG hf2 hw c,
        integral_id_multivariateGaussian])

/-- **The hypothesis `hA23` for Donsker classes**: under the library's Donsker conditions
(`hf2`, `hnet`, `haec`) for a class of measurable functions with an integrable envelope, every
weak limit `ν` of `𝔾ₙ` has `E_ν ‖z‖² < ∞`. For a nonempty class every such limit equals the
tight limit of `exists_weakConv_empProcLInf` (weak limits are unique), to which
`lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf` applies; for the empty class `ℓ^∞(𝓕)` is
trivial. -/
theorem lintegral_enorm_sq_ne_top_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (ν : Measure (LInf 𝓕)) (hν : IsProbabilityMeasure ν)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) :
    ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
  · have h0 : ∀ z : LInf 𝓕, ‖z‖ₑ = 0 := fun z => by
      rw [← ofReal_norm, le_antisymm (lp.norm_le_of_forall_le le_rfl fun t => isEmptyElim t)
        (norm_nonneg z), ENNReal.ofReal_zero]
    simp [h0]
  obtain ⟨ν₀, hν₀, ht₀, hw₀, -⟩ := exists_weakConv_empProcLInf hX hind hid hFm hGi hG hf2 hnet
    haec
  have : IsProbabilityMeasure ν₀ := hν₀
  rw [hw.unique hw₀]
  exact lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf hX hind hid hFm hGi hG hf2 ht₀ hw₀

/-- **Corollary 2.3.13, first assertion, from a tight limit** (van der Vaart and Wellner (2023),
p. 179, with Lemma 2.3.9, p. 177): if `𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight law, then
`t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0` (the hypothesis `hwm` of the library), for a pointwise
measurable class with an integrable envelope and members in `L₂(P)`. -/
theorem tendsto_sq_mul_measure_lt_iSup_centered_of_tight (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0) :=
  tendsto_sq_mul_measure_lt_iSup_centered_of_weakConv hX hind hid hpm hGi hG hw
    (lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf hX hind hid hpm.1 hGi hG hf2 htight hw)

/-- **Corollary 2.3.13, first assertion, under the library's Donsker conditions** (p. 179):
for a pointwise measurable class with an integrable envelope, members in `L₂(P)`, finite
`L₂(P)`-nets and asymptotic `L₂(P)`-equicontinuity, `t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`: the
hypothesis `hwm` of the library follows from the other hypotheses. -/
theorem tendsto_sq_mul_measure_lt_iSup_centered_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
  · have h0 : ∀ ω, (⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ) = 0 := fun ω =>
      le_antisymm (iSup₂_le fun f hf => isEmptyElim (⟨f, hf⟩ : 𝓕)) zero_le
    simp [h0]
  obtain ⟨ν, hν, ht, hw, -⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1 hGi hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hν
  exact tendsto_sq_mul_measure_lt_iSup_centered_of_tight hX hind hid hpm hGi hG hf2 ht hw

end Limit

/-! ### Corollary 2.3.13: the envelope -/

section Envelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For a pointwise measurable class with an integrable envelope, `z ↦ ‖f(z) − Pf‖_𝓕` is
measurable (it is the supremum over the countable subclass, Example 2.3.4, p. 174). -/
theorem measurable_iSup_enorm_sub_integral_of_pointwise {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Measurable fun z => ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have heq : (fun z => ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ) =
      fun z => ⨆ g ∈ 𝓖, ‖g z - ∫ y, g y ∂P‖ₑ :=
    funext fun z => iSup_enorm_sub_integral_eq_of_pointwise h𝓖𝓕
      (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox hGi hG z
  rw [heq]
  exact Measurable.biSup _ h𝓖c fun g hg => ((h𝓕m g (h𝓖𝓕 hg)).sub_const _).eNorm

/-- **Corollary 2.3.13, second assertion** (p. 179: "if `‖Pf‖_𝓕 < ∞`, then `𝓕` possesses an
envelope function `F` with `P(F > x) = o(x⁻²)`"), from the weak second moment of
`‖f − Pf‖_𝓕`: for a pointwise measurable class with an integrable envelope `G` (which bounds
`‖Pf‖_𝓕` by `|PG|`), `F = ‖f − Pf‖_𝓕 + |PG|` is an integrable envelope with
`t² P(F > t) → 0`. -/
theorem exists_envelope_tendsto_sq_mul_measure_lt_of_weakMoment {P : Measure 𝒳}
    [IsFiniteMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      P {z | (t : ℝ≥0∞) < ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0)) :
    ∃ F : 𝒳 → ℝ, Integrable F P ∧ (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (F z)})
        atTop (𝓝 0) := by
  set W : 𝒳 → ℝ≥0∞ := fun z => ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ with hWdef
  set r : ℝ := |∫ y, G y ∂P| with hrdef
  have hr0 : 0 ≤ r := abs_nonneg _
  have hWle : ∀ z, W z ≤ ENNReal.ofReal (|G z| + r) := fun z =>
    iSup₂_le fun f hf => (enorm_sub_integral_le hGi (hG f hf) z).trans
      (ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self _) (le_abs_self _)))
  have hWne : ∀ z, W z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWle z)
  have hWr : ∀ z, (W z).toReal ≤ |G z| + r := fun z =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hWle z)
  have hWm : Measurable W := measurable_iSup_enorm_sub_integral_of_pointwise hpm hGi hG
  refine ⟨fun z => (W z).toReal + r, ?_, fun f hf z => ?_, ?_⟩
  · refine (hGi.abs.add (integrable_const (2 * r))).mono'
      (hWm.ennreal_toReal.add_const r).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have := hWr z
    simp only [Pi.add_apply]
    linarith
  · have h1 : |f z - ∫ y, f y ∂P| ≤ (W z).toReal := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono (hWne z) (le_iSup₂_of_le f hf le_rfl)
    have h2 : |∫ y, f y ∂P| ≤ r :=
      (abs_integral_le_integral_of_envelope hGi hG hf).trans (le_abs_self _)
    calc |f z| = |(f z - ∫ y, f y ∂P) + ∫ y, f y ∂P| := by rw [sub_add_cancel]
      _ ≤ |f z - ∫ y, f y ∂P| + |∫ y, f y ∂P| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  · have h2 := tendsto_sq_mul_measure_lt_two_mul (μ := P) (V := W) hwm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (2 * r).toNNReal] with t ht
    refine mul_le_mul_right (measure_mono fun z hz => ?_) _
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have ht' : 2 * r ≤ (t : ℝ) := Real.toNNReal_le_iff_le_coe.1 ht
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hz
    by_contra hle
    rw [not_lt] at hle
    have hW2 : 2 * (W z).toReal ≤ t := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat] at this
    linarith [hz.1]

/-- **Corollary 2.3.13, first assertion, for `IsDonskerL2` classes** (p. 179), in terms of the
law `P` itself: a pointwise measurable class with an integrable envelope satisfying the library's
`L₂(P)` Donsker property has `t² P(‖f − Pf‖_𝓕 > t) → 0`. -/
theorem IsDonskerL2.tendsto_sq_mul_measure_lt_iSup_centered {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      P {z | (t : ℝ≥0∞) < ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0) := by
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have h := tendsto_sq_mul_measure_lt_iSup_centered_of_donsker (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hpm (G := G) (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) (by rw [hmap]; exact haec)
  rw [hmap] at h
  refine h.congr fun t => ?_
  congr 1
  have hms : MeasurableSet {z | (t : ℝ≥0∞) < ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ} :=
    measurableSet_lt measurable_const (measurable_iSup_enorm_sub_integral_of_pointwise hpm hGi hG)
  calc _ = ((canonLaw P).map (canonSample 0))
        {z | (t : ℝ≥0∞) < ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ} := by
        rw [Measure.map_apply (measurable_canonSample 0) hms]; rfl
    _ = _ := by rw [hmap]

/-- **Corollary 2.3.13 for `IsDonskerL2` classes** (p. 179): a pointwise measurable class with an
integrable envelope satisfying the library's `L₂(P)` Donsker property possesses an integrable
envelope `F` with `t² P(F > t) → 0`. This is the envelope tail hypothesis `hGt` of
`IsDonskerL2.kac_weakConv` and related theorems, for the envelope `F`. -/
theorem IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ F : 𝒳 → ℝ, Integrable F P ∧ (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (F z)})
        atTop (𝓝 0) :=
  exists_envelope_tendsto_sq_mul_measure_lt_of_weakMoment hpm hGi hG
    (hD.tendsto_sq_mul_measure_lt_iSup_centered hpm hGi hG)

end Envelope

/-! ### Lemma 2.3.11 and the uniform mean bound for Donsker classes -/

section MeanBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Lemma 2.3.11, (ii) ⇒ (iii), for `IsDonskerL2` classes** (p. 178), with the weak second
moment derived (Corollary 2.3.13): for a pointwise measurable class with an integrable envelope
and any countable subclass `𝓖`, for every `ε > 0` there is `δ > 0` with
`E ‖𝔾ₙ‖_{𝓖_δ} ≤ ε` for all large `n`, `𝓖_δ = pairDiff 𝓖 P δ`. -/
theorem IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => canonSample i ω) ∂canonLaw P ≤
        ENNReal.ofReal ε := by
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have hwm := tendsto_sq_mul_measure_lt_iSup_centered_of_donsker (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hpm (G := G) (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) (by rw [hmap]; exact haec)
  have h := exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) h𝓖𝓕 h𝓖c
    (fun f hf => hpm.1 f (h𝓖𝓕 hf)) (by rw [hmap]; exact hGi) hG hwm
    (by rw [hmap]; exact haec) hε
  rwa [hmap] at h

/-- **`sup_n E‖𝔾ₙ‖_𝓕 < ∞` for `IsDonskerL2` classes** (Lemma 2.3.11, p. 178, with the remark
after Lemma 2.3.9, `r = 1`): `exists_lintegral_empProcSup_le_of_weakMoment` with the weak second
moment derived (Corollary 2.3.13), for a pointwise measurable class with an integrable
envelope. -/
theorem IsDonskerL2.exists_lintegral_empProcSup_le {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => canonSample i ω) ∂canonLaw P ≤ ENNReal.ofReal C := by
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have hwm := tendsto_sq_mul_measure_lt_iSup_centered_of_donsker (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hpm (G := G) (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) (by rw [hmap]; exact haec)
  have h := exists_lintegral_empProcSup_le_of_weakMoment measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) hwm (by rw [hmap]; exact haec)
  rwa [hmap] at h

/-- **Lemma 2.3.11, (i) ⇒ (iii)** (p. 178) for the book's Donsker predicate: a `P`-Donsker class
(`IsDonsker`) of square-integrable functions that is pointwise measurable with an integrable
envelope is asymptotically equicontinuous in mean over every countable subclass `𝓖`, in the form
of `IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le`. The step (i) ⇒ (ii) is
`IsDonsker.isDonskerL2` (the envelope bounds `‖Pf‖_𝓕`). -/
theorem IsDonsker.exists_eventually_lintegral_empProcSup_pairDiff_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => canonSample i ω) ∂canonLaw P ≤
        ENNReal.ofReal ε :=
  (hD.isDonskerL2 hpm.1 hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf)
    |>.exists_eventually_lintegral_empProcSup_pairDiff_le hpm hGi hG h𝓖𝓕 h𝓖c hε

/-- **`sup_n E‖𝔾ₙ‖_𝓕 < ∞` for `P`-Donsker classes** (Lemma 2.3.11 and the remark after
Lemma 2.3.9, p. 178, `r = 1`), for a pointwise measurable class of square-integrable functions
with an integrable envelope. -/
theorem IsDonsker.exists_lintegral_empProcSup_le {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => canonSample i ω) ∂canonLaw P ≤ ENNReal.ofReal C :=
  (hD.isDonskerL2 hpm.1 hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf)
    |>.exists_lintegral_empProcSup_le hpm hGi hG

/-- **Corollary 2.3.13 for `P`-Donsker classes** (p. 179): a pointwise measurable `P`-Donsker
class (`IsDonsker`) of square-integrable functions with an integrable envelope has
`t² P(‖f − Pf‖_𝓕 > t) → 0`. -/
theorem IsDonsker.tendsto_sq_mul_measure_lt_iSup_centered {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      P {z | (t : ℝ≥0∞) < ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0) :=
  (hD.isDonskerL2 hpm.1 hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf)
    |>.tendsto_sq_mul_measure_lt_iSup_centered hpm hGi hG

end MeanBound

/-! ### Discharging the envelope tail condition -/

section Discharge

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The mean bound `hC` of Theorem 3.6.6 for Donsker classes**, general sample space: under the
library's Donsker conditions for a pointwise measurable class with an integrable envelope,
`E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`. This is
`exists_piSumOuterMean_centered_le_of_weakConv` without its hypotheses `hw` and `hν2`. -/
theorem exists_piSumOuterMean_centered_le_of_donsker {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean (μ.map (X 0))
        (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂(μ.map (X 0))) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) :=
  exists_piSumOuterMean_centered_le_of_weakMoment hX hind hid hpm hGi hG hf2 hnet
    (tendsto_sq_mul_measure_lt_iSup_centered_of_donsker hX hind hid hpm hGi hG hf2 hnet haec) haec

/-- **Bootstrap in probability for Donsker classes under an integrable envelope** (van der Vaart
and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause only):
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment` with `hwm` derived
(Corollary 2.3.13), equivalently
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable` with `hA23`
discharged and `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_envelope` without
the envelope tail condition. The remaining hypotheses are the library's framework: pointwise
measurability, an integrable envelope (the book's need only be finite), `hf2`, `hnet` and
`haec`. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment hX hind hid hpm hGi
    hG hf2 hnet haec
    (tendsto_sq_mul_measure_lt_iSup_centered_of_donsker hX hind hid hpm hGi hG hf2 hnet haec)

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **`hC` for `IsDonskerL2` classes without an envelope tail condition** (Lemmas 2.3.9 and
2.3.11, pp. 177–178, with Corollary 2.3.13, p. 179): `IsDonskerL2.exists_piSumOuterMean_centered_le`
for the envelope of `IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt`; only an integrable
envelope and pointwise measurability are assumed. -/
theorem IsDonskerL2.exists_piSumOuterMean_centered_le_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  obtain ⟨F, hFi, hF, hFt⟩ := hD.exists_envelope_tendsto_sq_mul_measure_lt hpm hGi hG
  exact hD.exists_piSumOuterMean_centered_le hpm hFi hF hFt

/-- **Theorem 3.6.6, rate part, for `IsDonskerL2` classes without an envelope tail condition**
(p. 491): `IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le` under an integrable envelope and
pointwise measurability only. -/
theorem IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖∑ i ∈ Finset.range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            ∑ i ∈ Finset.range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  obtain ⟨F, hFi, hF, hFt⟩ := hD.exists_envelope_tendsto_sq_mul_measure_lt hpm hGi hG
  exact hD.exists_measure_lt_kacEmpirical_sub_le hpm hFi hF hFt

/-- **Theorem 3.6.6, rate statement for `𝔾_{Nₙ}`, for `IsDonskerL2` classes without an envelope
tail condition** (p. 491): `IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le` under an
integrable envelope and pointwise measurability only. -/
theorem IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (2 * K / Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖(Real.sqrt p.2)⁻¹ *
              ∑ i ∈ Finset.range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            (Real.sqrt n)⁻¹ *
              ∑ i ∈ Finset.range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) +
        ENNReal.ofReal (C / K) := by
  obtain ⟨F, hFi, hF, hFt⟩ := hD.exists_envelope_tendsto_sq_mul_measure_lt hpm hGi hG
  exact IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le P hD hpm hFi hF hFt

/-- **Kac central limit theorem for `IsDonskerL2` classes without an envelope tail condition**
(Theorem 3.6.6, "Donsker ⇒ Kac", p. 491): `IsDonskerL2.kac_weakConv` for a nonempty pointwise
measurable class with an integrable envelope. The envelope tail condition of that theorem is
met by the envelope of `IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt` (Corollary 2.3.13,
p. 179); the conclusion does not depend on the envelope. -/
theorem IsDonskerL2.kac_weakConv_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ (hB : IsPointwiseCenteredBounded P 𝓕)
      (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
      (ν ν' : Measure (LInf 𝓕)),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) =
        ν.map (coordVec c) ∗
          (gaussianReal 0 1).map (fun r : ℝ => r • coordVec c (meanLInfOf P hP)) := by
  obtain ⟨F, hFi, hF, hFt⟩ := hD.exists_envelope_tendsto_sq_mul_measure_lt hpm hGi hG
  exact IsDonskerL2.kac_weakConv P hD hpm hFi hF hFt

end Discharge

/-! ### Non-vacuity -/

/-- Corollary 2.3.13 for the upper half-line indicators `{1_{[t, ∞)} : t ∈ ℝ}` (an uncountable
pointwise measurable `IsDonskerL2` class) under any law on `ℝ`: an envelope with
`t² P(F > t) → 0` exists, derived from the Donsker property alone. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ F : ℝ → ℝ, Integrable F P ∧ (∀ f ∈ realHalfLineClass, ∀ z, |f z| ≤ F z) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (F z)})
        atTop (𝓝 0) := by
  refine (isDonskerL2_realHalfLineClass P).exists_envelope_tendsto_sq_mul_measure_lt
    isPointwiseMeasurable_realHalfLineClass (G := fun _ => 1) (integrable_const 1) ?_
  rintro _ ⟨t, rfl⟩ z
  by_cases h : z ∈ Ici t <;> simp [Set.indicator, h]

end EmpiricalProcess
