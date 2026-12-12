/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Weak.Portmanteau

/-!
# Fang and Santos (2019): the delta method for directionally differentiable maps

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, and its Supplementary Appendix (proofs in §S.2, pp. 6–7 of the appendix).

## Setting

`D` and `E` are real normed spaces (the paper takes Banach spaces, Assumption 1 (i), p. 383;
completeness is never used below). A map `φ : D_φ ⊆ D → E` is encoded as a total map
`φ : D → E` together with the set `Dφ`; values off `Dφ` are never used. A derivative
`φ'_θ : D₀ → E` is encoded as a total map `φ' : D → E` whose values off `D₀` are irrelevant to
`HadamardDirDiff`; `IsLinearOn` is intended for subspaces `D₀` (as in Proposition 2.1), and for a
general `D₀` it also constrains `φ'` at `x + y` and `c x`. Weak convergence `⇝` of arbitrary
(possibly non-measurable) maps is the Hoffmann-Jørgensen convergence `WeakConv` of
`EmpiricalProcess.Weak.Basic` (van der Vaart and Wellner (2023), Definition 1.3.3, p. 16), along
`atTop` on `ℕ`; `μ n s` for a non-measurable `s` is the outer probability `P*(s)`.

## Main declarations

* `HadamardDirDiff` — Definition 2.1 (ii) (p. 383): Hadamard directional differentiability
  tangentially to a set. `HadamardDiff` — Definition 2.1 (i) (pp. 382–383).
* `hadamardDirDiff_and_isLinearOn_iff` — Proposition 2.1 (p. 383).
* `HadamardDirDiff.map_smul_of_pos`, `HadamardDirDiff.map_zero` — positive homogeneity of the
  derivative (stated on p. 383 with a reference to Shapiro (1990)), under an explicit condition on
  the domain `Dφ`; see the deviations below.
* `HadamardDirDiff.tendsto_measure_remainder` — display (10) of Theorem 2.1 (p. 384):
  `r_n(φ(θ̂_n) − φ(θ₀)) − φ'(r_n(θ̂_n − θ₀)) → 0` in outer probability.
* `HadamardDirDiff.weakConv_map` — the second assertion of Theorem 2.1:
  `r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`.
* `HadamardDirDiff.deltaMethod` — Theorem 2.1 under Assumptions 1 and 2 (p. 383), both assertions.
* Examples: `hadamardDirDiff_max_zero` (Example 2.1, p. 381, with the derivative (12), p. 384).
  `not_hadamardDiff_max_zero` and `maxZeroDeriv_zero_not_additive` formalize the remark after (12)
  (p. 384) at `θ₀ = 0` (the converse, differentiability for `θ₀ ≠ 0`, is not formalized);
  `hadamardDirDiff_abs_zero` and `hadamardDirDiff_max_fst_snd` (the maximum of two coordinates at
  a tie) are the library's own illustrations.
* `HadamardDirDiff.mono` — the definition is antitone in the tangent set `D₀`.

## Proof route and deviations

* The paper (proof of Theorem 2.1, Supplementary Appendix p. 6–7) follows van der Vaart and
  Wellner (1996), Theorem 3.9.4 (Theorem 3.10.4, p. 520, in the 2023 edition), through the
  extended continuous mapping theorem (Theorem 1.11.1) and Lemma 1.10.2 (iii). The library has
  neither. The proof here is direct: a compactness argument
  (`exists_eventually_dist_lt_of_seq`) turns the sequential definition into uniform convergence
  of `g_n(h) = r_n(φ(θ₀ + h/r_n) − φ(θ₀))` to `φ'(h)` on a neighbourhood `K^δ` of a compact
  `K ⊆ D₀`, and the portmanteau bound `limsup P*(Z_n ∉ K^δ) ≤ L((K^δ)ᶜ)` (Theorem 1.3.4 (iii),
  p. 17, `WeakConv.limsup_measure_le_of_isClosed`) controls the complement. This is a direct
  argument of the kind van der Vaart and Wellner (2023), p. 520, mention as an alternative to the
  extended continuous mapping theorem.
* **Continuous extension.** The paper extends `φ'_{θ₀}` continuously from `D₀` (taken WLOG to be
  the support of `G₀`, a closed set) to `D` by Dugundji's extension theorem (Dugundji (1951),
  Theorem 4.1), see Remark 2.1 (p. 384). That theorem is from outside the paper and is not in
  Mathlib; here the continuous extension enters as the hypothesis `Continuous φ'` on all of `D`.
  This strengthens the hypotheses: the Lean theorem is Theorem 2.1 conditional on Dugundji's
  theorem, and moreover `φ'` on `D₀ \ supp G₀` may admit no continuous extension at all. To
  recover the paper's generality, apply it with `D₀` replaced by a closed `S ⊆ D₀` of full
  `L`-measure (`HadamardDirDiff` is antitone in `D₀`, `HadamardDirDiff.mono`) and `φ'` a
  continuous extension of `φ'|_S`.
* **Assumption 2 (ii).** "`G₀` is tight and its support is included in `D₀`" is used in the form:
  `L` is tight (`ofReal (1 − ε) ≤ L K` for compact `K`, the library's form) and `D₀` contains a
  closed set of full `L`-measure. The two agree when the support of the tight measure `L` carries
  full measure; that fact is not formalized. Only the consequence "for every `η > 0` there is a
  compact `K ⊆ D₀` with `L Kᶜ ≤ η`" is used (`exists_isCompact_subset_compl_le`).
* **`t_n ↓ 0`** in Definition 2.1 (ii) is read as `t_n > 0` and `t_n → 0` (no monotonicity).
  This is equivalent to the monotone reading: every positive null sequence has a decreasing
  subsequence, and the subsequence principle applies (standard; the equivalence itself is not
  formalized here).
  **`t_n → 0`** in Definition 2.1 (i) is read with `t_n ≠ 0` for all `n`, which the paper leaves
  implicit (the difference quotient must be defined). In Definition 2.1 (i), "continuous linear
  map `D₀ → E`" is encoded as `ContinuousOn φ' D₀` plus additivity and homogeneity on `D₀`
  (`IsLinearOn`); in Proposition 2.1 `D₀` is a subspace, as in the paper.
* Definition 2.1 is stated "at `θ ∈ D_φ`"; membership `θ ∈ Dφ` is not part of the encoding (the
  paper's Assumption 2 (i) asserts it separately, and the delta method does not use it).
* The rate `r_n ↑ ∞` is used only as `r_n → ∞`; the estimators `θ̂_n` are arbitrary maps
  `Ω_n → D_φ` on probability spaces, as in van der Vaart and Wellner, rather than functions of
  a sample `{X_i}`.
* Positive homogeneity: the paper states that (9) forces `φ'_θ` to be continuous and homogeneous
  of degree one (citing Shapiro (1990)). Continuity is part of Definition 2.1 (ii) itself.
  Homogeneity requires a condition on `Dφ` that the paper leaves implicit (for an arbitrary
  `Dφ`, e.g. `Dφ = {θ}`, condition (9) constrains only `φ'(0)`); it is proved here for a
  direction `h` with `θ + t h ∈ Dφ` for all small `t > 0`.
* Section 3 (the bootstrap) is in `Literature/FangSantosBootstrap.lean`: Theorem 3.1 (with its
  Gaussian, Cameron–Martin step as a hypothesis), Theorem 3.2, Lemmas S.3.6 and S.3.8, and the
  convexity step behind Corollary 3.2. The local analysis (Lemma 3.1, Theorem 3.3,
  Corollary 3.2) and Corollary 3.1 (conditional on the Gaussian step) are in
  `Literature/FangSantosLocal.lean`. The Gaussian step itself, and Theorem 3.1 and Corollary 3.1
  for a Gaussian limit without it, are in `Literature/FangSantosCameronMartin.lean` (for a
  separable Banach space `D`; no literature result enters as a hypothesis). Section 4 (convex
  set projections, Propositions 4.1–4.3 and Remark 4.2) is in
  `Literature/FangSantosProjection.lean`; Section 5 (an empirical application) has no formal
  results of its own.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

section Definitions

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Hadamard directional differentiability tangentially to a set** (Fang and Santos (2019),
Definition 2.1 (ii), p. 383): `φ : D_φ ⊆ D → E` is Hadamard directionally differentiable at `θ`
tangentially to `D₀` with derivative `φ'` if `φ'` is continuous on `D₀` and
`(φ(θ + t_n h_n) − φ(θ))/t_n → φ'(h)` (display (9)) for all `t_n > 0` with `t_n → 0` and all
`h_n → h ∈ D₀` with `θ + t_n h_n ∈ D_φ`. -/
structure HadamardDirDiff (φ : D → E) (Dφ : Set D) (θ : D) (D₀ : Set D) (φ' : D → E) :
    Prop where
  continuousOn : ContinuousOn φ' D₀
  tendsto : ∀ (t : ℕ → ℝ) (h : ℕ → D) (h₀ : D), h₀ ∈ D₀ → (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • h n ∈ Dφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' h₀))

/-- Linearity of `φ'` on a set `D₀` (meaningful when `D₀` is a subspace): additivity and
homogeneity for elements of `D₀`. The library's encoding of "linear map `D₀ → E`". -/
def IsLinearOn (φ' : D → E) (D₀ : Set D) : Prop :=
  (∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) ∧ ∀ c : ℝ, ∀ x ∈ D₀, φ' (c • x) = c • φ' x

/-- **Hadamard differentiability tangentially to a set** (Fang and Santos (2019),
Definition 2.1 (i), pp. 382–383): `φ'` is continuous and linear on `D₀` and
`(φ(θ + t_n h_n) − φ(θ))/t_n → φ'(h)` (display (8)) for all `t_n → 0` (here `t_n ≠ 0`) and
`h_n → h ∈ D₀` with `θ + t_n h_n ∈ D_φ`. -/
structure HadamardDiff (φ : D → E) (Dφ : Set D) (θ : D) (D₀ : Set D) (φ' : D → E) : Prop where
  continuousOn : ContinuousOn φ' D₀
  isLinearOn : IsLinearOn φ' D₀
  tendsto : ∀ (t : ℕ → ℝ) (h : ℕ → D) (h₀ : D), h₀ ∈ D₀ → (∀ n, t n ≠ 0) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • h n ∈ Dφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' h₀))

variable {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}

/-- `HadamardDirDiff` is antitone in the tangent set: differentiability tangentially to `D₀`
implies it tangentially to any `D₁ ⊆ D₀`, with the same derivative. -/
theorem HadamardDirDiff.mono {D₁ : Set D} (hD : D₁ ⊆ D₀) (hφ : HadamardDirDiff φ Dφ θ D₀ φ') :
    HadamardDirDiff φ Dφ θ D₁ φ' :=
  ⟨hφ.continuousOn.mono hD, fun t h h₀ h₀D => hφ.tendsto t h h₀ (hD h₀D)⟩

/-- `HadamardDiff` is antitone in the tangent set: differentiability tangentially to `D₀` implies
it tangentially to any `D₁ ⊆ D₀`, with the same derivative. -/
theorem HadamardDiff.mono {D₁ : Set D} (hD : D₁ ⊆ D₀) (hφ : HadamardDiff φ Dφ θ D₀ φ') :
    HadamardDiff φ Dφ θ D₁ φ' :=
  ⟨hφ.continuousOn.mono hD, ⟨fun x hx y hy => hφ.isLinearOn.1 x (hD hx) y (hD hy),
    fun c x hx => hφ.isLinearOn.2 c x (hD hx)⟩, fun t h h₀ h₀D => hφ.tendsto t h h₀ (hD h₀D)⟩

/-- Display (9) along sequences that are only eventually admissible. -/
theorem HadamardDirDiff.tendsto_of_eventually (hφ : HadamardDirDiff φ Dφ θ D₀ φ')
    {t : ℕ → ℝ} {h : ℕ → D} {h₀ : D} (h₀D : h₀ ∈ D₀) (ht : ∀ᶠ n in atTop, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hdom : ∀ᶠ n in atTop, θ + t n • h n ∈ Dφ) :
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' h₀)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.and hdom)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  exact hφ.tendsto (fun n => t (n + N)) (fun n => h (n + N)) h₀ h₀D
    (fun n => (hN (n + N) (by omega)).1) ((tendsto_add_atTop_iff_nat N).2 ht0)
    ((tendsto_add_atTop_iff_nat N).2 hh) (fun n => (hN (n + N) (by omega)).2)

/-- **Proposition 2.1** (Fang and Santos (2019), p. 383; proof in the Supplementary Appendix,
p. 6): for a subspace `D₀`, `φ` is Hadamard directionally differentiable at `θ` tangentially to
`D₀` with a linear derivative iff it is Hadamard differentiable at `θ` tangentially to `D₀`. -/
theorem hadamardDirDiff_and_isLinearOn_iff (D₀ : Submodule ℝ D) :
    (HadamardDirDiff φ Dφ θ D₀ φ' ∧ IsLinearOn φ' D₀) ↔ HadamardDiff φ Dφ θ D₀ φ' := by
  constructor
  · rintro ⟨hφ, hlin⟩
    refine ⟨hφ.continuousOn, hlin, fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    by_cases hpos : ∃ᶠ j in atTop, 0 < t (ns j)
    · obtain ⟨ms, hms, hpos'⟩ := extraction_of_frequently_atTop hpos
      have hc := hns.comp hms.tendsto_atTop
      exact ⟨ms, hφ.tendsto (fun j => t (ns (ms j))) (fun j => h (ns (ms j))) h₀ h₀D hpos'
        (ht0.comp hc) (hh.comp hc) fun j => hdom _⟩
    · have hneg : ∃ᶠ j in atTop, t (ns j) < 0 := by
        refine (not_frequently.1 hpos).frequently.mono fun j hj => ?_
        exact lt_of_le_of_ne (not_lt.1 hj) (ht _)
      obtain ⟨ms, hms, hneg'⟩ := extraction_of_frequently_atTop hneg
      have hc := hns.comp hms.tendsto_atTop
      have hmD : -h₀ ∈ D₀ := D₀.neg_mem h₀D
      have key := hφ.tendsto (fun j => -t (ns (ms j))) (fun j => -h (ns (ms j))) (-h₀) hmD
        (fun j => neg_pos.2 (hneg' j)) (by simpa using (ht0.comp hc).neg)
        ((hh.comp hc).neg) (fun j => by rw [neg_smul_neg]; exact hdom _)
      have hφ'neg : φ' (-h₀) = -φ' h₀ := by
        rw [← neg_one_smul ℝ h₀, hlin.2 (-1) h₀ h₀D, neg_one_smul]
      refine ⟨ms, ?_⟩
      have key' := key.neg
      rw [hφ'neg, neg_neg] at key'
      refine key'.congr fun j => ?_
      show -((-t (ns (ms j)))⁻¹ • _) = _
      rw [neg_smul_neg, inv_neg, neg_smul, neg_neg]
  · intro hd
    exact ⟨⟨hd.continuousOn, fun t h h₀ h₀D ht ht0 hh hdom =>
      hd.tendsto t h h₀ h₀D (fun n => (ht n).ne') ht0 hh hdom⟩, hd.isLinearOn⟩

/-- `φ'(0) = 0` when `0 ∈ D₀` and `θ ∈ Dφ` (take `h_n = 0` in display (9)). -/
theorem HadamardDirDiff.map_zero (hφ : HadamardDirDiff φ Dφ θ D₀ φ') (h0 : (0 : D) ∈ D₀)
    (hθ : θ ∈ Dφ) : φ' 0 = 0 := by
  have := hφ.tendsto (fun n => 1 / ((n : ℝ) + 1)) (fun _ => 0) 0 h0 (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds (fun n => by simpa using hθ)
  simp only [smul_zero, add_zero, sub_self] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- **Positive homogeneity of the directional derivative** (stated in Fang and Santos (2019),
p. 383, after Shapiro (1990)): `φ'(c h) = c φ'(h)` for `c > 0` and `h, c h ∈ D₀`, provided
`θ + t h ∈ D_φ` for all small `t > 0`. The paper leaves a domain condition implicit; this one is
the library's choice (see the module docstring). -/
theorem HadamardDirDiff.map_smul_of_pos (hφ : HadamardDirDiff φ Dφ θ D₀ φ') {c : ℝ}
    (hc : 0 < c) {x : D} (hx : x ∈ D₀) (hcx : c • x ∈ D₀)
    (hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ + t • x ∈ Dφ) : φ' (c • x) = c • φ' x := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs_def
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hspos : ∀ n, 0 < s n := fun n => by positivity
  have hcs : Tendsto (fun n => c * s n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hs0.const_mul c, ?_⟩
    exact Eventually.of_forall fun n => mul_pos hc (hspos n)
  have hA := hφ.tendsto_of_eventually (t := fun n => c * s n) (h := fun _ => x) hx
    (Eventually.of_forall fun n => mul_pos hc (hspos n)) (by simpa using hs0.const_mul c)
    tendsto_const_nhds (hcs.eventually hdom)
  have hB := hφ.tendsto_of_eventually (t := s) (h := fun _ => c • x) hcx
    (Eventually.of_forall hspos) hs0 tendsto_const_nhds
    ((hcs.eventually hdom).mono fun n hn => by rwa [smul_smul, mul_comm])
  refine tendsto_nhds_unique hB ((hA.const_smul c).congr fun n => ?_)
  have e : s n • c • x = (c * s n) • x := by rw [smul_smul, mul_comm]
  rw [e, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end Definitions

section Uniform

/-- **Uniform convergence near a compact set from sequential convergence.** If
`F_{n_j}(x_j) → G(k)` whenever `n_j → ∞`, `x_j → k ∈ K` and `x_j ∈ S_{n_j}`, and `G` is
continuous at the points of the compact `K`, then for every `ε > 0` there is `δ > 0` with
`d(F_m(x), G(x)) < ε` for all large `m`, all `x ∈ S_m` and all `x` in the open `δ`-enlargement
of `K`. This is the compactness step of the delta method. -/
theorem exists_eventually_dist_lt_of_seq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {S : ℕ → Set X} {F : ℕ → X → Y} {G : X → Y} {K : Set X}
    (hK : IsCompact K) (hG : ∀ k ∈ K, ContinuousAt G k)
    (hF : ∀ (n : ℕ → ℕ) (x : ℕ → X) (k : X), k ∈ K → Tendsto n atTop atTop →
      Tendsto x atTop (𝓝 k) → (∀ j, x j ∈ S (n j)) →
      Tendsto (fun j => F (n j) (x j)) atTop (𝓝 (G k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ x ∈ S m, x ∈ thickening δ K → dist (F m x) (G x) < ε := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ j : ℕ, ∃ m ≥ j, ∃ x ∈ S m, x ∈ thickening (1 / ((j : ℝ) + 1)) K ∧
      ε ≤ dist (F m x) (G x) := fun j =>
    (hcon _ (by positivity)).forall_exists_of_atTop j
  choose n hnj x hxS hxK hxε using hex
  have hk : ∀ j, ∃ k ∈ K, dist (x j) k < 1 / ((j : ℝ) + 1) := fun j =>
    mem_thickening_iff.1 (hxK j)
  choose k hkK hkd using hk
  obtain ⟨a, haK, ψ, hψ, hkψ⟩ := hK.tendsto_subseq hkK
  have hxψ : Tendsto (fun j => x (ψ j)) atTop (𝓝 a) := by
    refine hkψ.congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    rw [dist_comm]; exact (hkd (ψ j)).le
  have hn : Tendsto (fun j => n (ψ j)) atTop atTop :=
    (tendsto_atTop_mono hnj tendsto_id).comp hψ.tendsto_atTop
  have h1 := hF (fun j => n (ψ j)) (fun j => x (ψ j)) a haK hn hxψ fun j => hxS (ψ j)
  have h2 := ((hG a haK).tendsto.comp hxψ)
  have h3 := h1.dist h2
  rw [dist_self] at h3
  obtain ⟨j, hj⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact (hxε (ψ j)).not_gt hj

end Uniform

section DeltaMethod

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- The rescaled difference quotient `g_n(h) = r_n(φ(θ + h/r_n) − φ(θ))` converges to `φ'(k)`
along `n_j → ∞` and `h_j → k ∈ D₀` with `θ + h_j/r_{n_j} ∈ D_φ` (proof of Theorem 2.1,
Supplementary Appendix p. 7, display (S.27)). -/
theorem HadamardDirDiff.tendsto_rescaled (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → D} {k : D}
    (hk : k ∈ D₀) (hx : Tendsto x atTop (𝓝 k)) (hS : ∀ j, θ₀ + (r (n j))⁻¹ • x j ∈ Dφ) :
    Tendsto (fun j => r (n j) • (φ (θ₀ + (r (n j))⁻¹ • x j) - φ θ₀)) atTop (𝓝 (φ' k)) := by
  have hrn := hr.comp hn
  have := hφ.tendsto_of_eventually (t := fun j => (r (n j))⁻¹) hk
    ((hrn.eventually_gt_atTop 0).mono fun j hj => inv_pos.2 hj)
    (tendsto_inv_atTop_zero.comp hrn) hx (Eventually.of_forall hS)
  simpa only [inv_inv] using this

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- The uniform approximation of the delta method: for `K ⊆ D₀` compact and `f` continuous,
`f(g_n(h))` is uniformly within `ε` of `f(φ'(h))` on `K^δ ∩ D_n` for large `n`. -/
theorem HadamardDirDiff.exists_eventually_dist_lt (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {K : Set D}
    (hK : IsCompact K) (hKD : K ⊆ D₀) {Y : Type*} [PseudoMetricSpace Y] {f : E → Y}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ x, θ₀ + (r m)⁻¹ • x ∈ Dφ → x ∈ thickening δ K →
      dist (f (r m • (φ (θ₀ + (r m)⁻¹ • x) - φ θ₀))) (f (φ' x)) < ε :=
  exists_eventually_dist_lt_of_seq (S := fun m => {x | θ₀ + (r m)⁻¹ • x ∈ Dφ})
    (F := fun m x => f (r m • (φ (θ₀ + (r m)⁻¹ • x) - φ θ₀))) (G := fun x => f (φ' x)) hK
    (fun _ _ => (hf.comp hφ').continuousAt)
    (fun _ _ _ hk hn hx hS => (hf.tendsto _).comp (hφ.tendsto_rescaled hr hn (hKD hk) hx hS)) hε

omit [NormedSpace ℝ D] in
/-- The portmanteau step: if `Z_n ⇝ L` and `L Kᶜ ≤ η`, then eventually
`P*(Z_n ∉ K^δ) < 2η` (Theorem 1.3.4 (iii) of van der Vaart and Wellner (2023), p. 17, applied to
the closed set `(K^δ)ᶜ`). -/
theorem eventually_measure_not_mem_thickening_lt {Z : ∀ n, Ω n → D} {L : Measure D}
    [IsFiniteMeasure L] (hZ : WeakConv μ Z atTop L) {K : Set D} {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) (hK : L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ᶠ n in atTop, μ n {ω | Z n ω ∉ thickening δ K} < ENNReal.ofReal (2 * η) := by
  have h := hZ.limsup_measure_le_of_isClosed (F := (thickening δ K)ᶜ)
    isOpen_thickening.isClosed_compl
  refine eventually_lt_of_limsup_lt (lt_of_le_of_lt h ?_)
  calc L (thickening δ K)ᶜ ≤ L Kᶜ :=
        measure_mono (compl_subset_compl.2 (self_subset_thickening hδ K))
    _ ≤ ENNReal.ofReal η := hK
    _ < ENNReal.ofReal (2 * η) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Display (10) of Theorem 2.1** (Fang and Santos (2019), p. 384): under Assumption 1, with
the continuous extension `φ'` of the derivative to `D`, and Assumption 2 in the form "for every
`η > 0` there is a compact `K ⊆ D₀` with `L Kᶜ ≤ η`",
`r_n(φ(θ̂_n) − φ(θ₀)) − φ'(r_n(θ̂_n − θ₀)) → 0` in outer probability. -/
theorem HadamardDirDiff.tendsto_measure_remainder (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    (hθ : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D} [IsFiniteMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
      φ' (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ∞ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  set p := η.toReal / 2 with hp_def
  have hp : 0 < p := half_pos (ENNReal.toReal_pos hη.ne' hne)
  have hpη : ENNReal.ofReal (2 * p) = η := by
    rw [hp_def, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hne]
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt p hp
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_lt hφ' hr hK hKD continuous_id hε
  filter_upwards [hev, eventually_measure_not_mem_thickening_lt hconv hp hδ hLK,
    hr.eventually_gt_atTop 0] with n hn hprob hrn
  rw [← hpη]
  refine (measure_mono fun ω hω => ?_).trans hprob.le
  change ε < ‖_‖ at hω
  show _ ∉ _
  intro hZ
  have hrep : θ₀ + (r n)⁻¹ • (r n • (θh n ω - θ₀)) = θh n ω := by
    rw [inv_smul_smul₀ hrn.ne', add_sub_cancel]
  have := hn _ (by rw [hrep]; exact hθ n ω) hZ
  rw [hrep, dist_eq_norm] at this
  exact (lt_asymm this hω).elim

/-- A one-sided comparison of outer expectations: if `A − B ≤ a + b 1_s` pointwise with `b ≥ 0`,
then `E*A ≤ E*B + a + b P*(s)`. -/
theorem outerExp_le_add_of_sub_le {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {A B : Ω' → ℝ} (hA : IsBoundedMap A) (hB : IsBoundedMap B)
    {s : Set Ω'} {a b : ℝ} (hb : 0 ≤ b) (h : ∀ ω, A ω - B ω ≤ a + b * s.indicator 1 ω) :
    outerExp ν A ≤ outerExp ν B + (a + b * (ν s).toReal) := by
  set s' := toMeasurable ν s
  have hs' : MeasurableSet s' := measurableSet_toMeasurable ν s
  set U : Ω' → ℝ := fun ω => a + b * s'.indicator 1 ω
  have hUm : Measurable U :=
    measurable_const.add (measurable_const.mul (measurable_one.indicator hs'))
  have hI1 : Integrable (s'.indicator (1 : Ω' → ℝ)) ν := (integrable_const (1 : ℝ)).indicator hs'
  have hUi : Integrable U ν := (integrable_const a).add (hI1.const_mul b)
  have hAB : IsBoundedMap fun ω => A ω - B ω := by
    simpa only [sub_eq_add_neg] using hA.add hB.neg
  have h1 : outerExp ν A ≤ outerExp ν B + outerExp ν fun ω => A ω - B ω := by
    have := outerExp_add_le (μ := ν) hB hAB
    simpa only [add_sub_cancel] using this
  have h2 : outerExp ν (fun ω => A ω - B ω) ≤ ∫ ω, U ω ∂ν := by
    refine outerExp_le_integral hAB hUm hUi fun ω => (h ω).trans ?_
    have hind : s.indicator (1 : Ω' → ℝ) ω ≤ s'.indicator 1 ω :=
      indicator_le_indicator_of_subset (subset_toMeasurable ν s) (fun _ => zero_le_one) ω
    exact add_le_add_right (mul_le_mul_of_nonneg_left hind hb) a
  have h3 : ∫ ω, U ω ∂ν = a + b * (ν s).toReal := by
    simp only [U]
    rw [integral_add (integrable_const a) (hI1.const_mul b), integral_const_mul,
      integral_indicator_one hs', measureReal_def, measure_toMeasurable]
    simp
  linarith

/-- **Theorem 2.1, weak convergence** (Fang and Santos (2019), p. 384):
`r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`, the law of `φ'` under `L`, with the hypotheses of
`HadamardDirDiff.tendsto_measure_remainder`. -/
theorem HadamardDirDiff.weakConv_map (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    (hθ : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D} [IsFiniteMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') := by
  intro f
  rw [integral_map hφ'.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hB := hconv (f.compContinuous ⟨φ', hφ'⟩)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hB
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := ‖f‖
  have hC : 0 ≤ C := norm_nonneg f
  set p := ε / (8 * (C + 1)) with hp_def
  have hp : 0 < p := by positivity
  have hp8 : p * (8 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt p hp
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_lt hφ' hr hK hKD f.continuous
    (ε := ε / 4) (by positivity)
  filter_upwards [hev, eventually_measure_not_mem_thickening_lt hconv hp hδ hLK,
    hr.eventually_gt_atTop 0, (Metric.tendsto_nhds.1 hB) (ε / 4) (by positivity)]
    with n hn hprob hrn hBn
  set s := {ω | r n • (θh n ω - θ₀) ∉ thickening δ K}
  have hbd : ∀ ω, |f (r n • (φ (θh n ω) - φ θ₀)) - f (φ' (r n • (θh n ω - θ₀)))| ≤
      ε / 4 + 2 * C * s.indicator 1 ω := by
    intro ω
    by_cases hZ : r n • (θh n ω - θ₀) ∈ thickening δ K
    · have hrep : θ₀ + (r n)⁻¹ • (r n • (θh n ω - θ₀)) = θh n ω := by
        rw [inv_smul_smul₀ hrn.ne', add_sub_cancel]
      have := hn _ (by rw [hrep]; exact hθ n ω) hZ
      rw [hrep, Real.dist_eq] at this
      have hns : ω ∉ s := fun h => h hZ
      rw [indicator_of_notMem hns]
      linarith
    · have hs : ω ∈ s := hZ
      rw [indicator_of_mem hs, Pi.one_apply, mul_one]
      have h1 := f.norm_coe_le_norm (r n • (φ (θh n ω) - φ θ₀))
      have h2 := f.norm_coe_le_norm (φ' (r n • (θh n ω - θ₀)))
      rw [Real.norm_eq_abs] at h1 h2
      calc _ ≤ |f (r n • (φ (θh n ω) - φ θ₀))| + |f (φ' (r n • (θh n ω - θ₀)))| :=
            abs_sub _ _
        _ ≤ ε / 4 + 2 * C := by linarith
  have hA := isBoundedMap_comp f fun ω => r n • (φ (θh n ω) - φ θ₀)
  have hB' := isBoundedMap_comp f fun ω => φ' (r n • (θh n ω - θ₀))
  have hup := outerExp_le_add_of_sub_le (ν := μ n) (s := s) (a := ε / 4) (b := 2 * C) hA hB'
    (by positivity)
    (fun ω => (le_abs_self _).trans (hbd ω))
  have hlo := outerExp_le_add_of_sub_le (ν := μ n) (s := s) (a := ε / 4) (b := 2 * C) hB' hA
    (by positivity)
    (fun ω => by linarith [(abs_le.1 (hbd ω)).1])
  have hps : (μ n s).toReal < 2 * p := ENNReal.toReal_lt_of_lt_ofReal hprob
  have hps0 : 0 ≤ (μ n s).toReal := ENNReal.toReal_nonneg
  have h4 : 2 * C * (μ n s).toReal ≤ ε / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hps.le (by positivity : (0 : ℝ) ≤ 2 * C)]
  rw [Real.dist_eq] at hBn ⊢
  rw [abs_lt] at hBn ⊢
  constructor <;> linarith

omit [NormedSpace ℝ D] in
/-- From the library's form of tightness and a closed set of full measure inside `D₀`: for
every `η > 0` there is a compact `K ⊆ D₀` with `L Kᶜ ≤ η`. -/
theorem exists_isCompact_subset_compl_le {L : Measure D} [IsProbabilityMeasure L]
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hsupp : ∃ S : Set D, IsClosed S ∧ S ⊆ D₀ ∧ L Sᶜ = 0) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨S, hS, hSD, hLS⟩ := hsupp
  obtain ⟨K, hK, hLK⟩ := hLt η hη
  refine ⟨K ∩ S, hK.inter_right hS, inter_subset_right.trans hSD, ?_⟩
  have hKc : L Kᶜ ≤ ENNReal.ofReal η := by
    rw [prob_compl_eq_one_sub hK.isClosed.measurableSet, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (η + (1 - η)) := by simp
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (1 - η) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal η + L K := by gcongr
  calc L (K ∩ S)ᶜ = L (Kᶜ ∪ Sᶜ) := by rw [compl_inter]
    _ ≤ L Kᶜ + L Sᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal η := by rw [hLS, add_zero]; exact hKc

/-- **Theorem 2.1** (Fang and Santos (2019), p. 384; proof in the Supplementary Appendix,
pp. 6–7). Assumption 1: `φ : D_φ ⊆ D → E` is Hadamard directionally differentiable at `θ₀`
tangentially to `D₀` (Definition 2.1 (ii)), with `φ'` extended continuously to `D` (Remark 2.1).
The extension is a hypothesis here, which strengthens the hypotheses: this is Theorem 2.1
conditional on Dugundji's theorem; to recover the paper's generality, replace `D₀` by a closed
`S ⊆ D₀` of full `L`-measure (`HadamardDirDiff.mono`) and take `φ'` a continuous extension of
`φ'|_S`. Assumption 2: `θ̂_n` takes values
in `D_φ`, `r_n → ∞`, `r_n(θ̂_n − θ₀) ⇝ G₀ ∼ L` (Hoffmann-Jørgensen weak convergence), `L` is tight
and `D₀` contains a closed set of full `L`-measure. Then
(10) `r_n(φ(θ̂_n) − φ(θ₀)) − φ'(r_n(θ̂_n − θ₀)) → 0` in outer probability, and
`r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`. -/
theorem HadamardDirDiff.deltaMethod (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    (hθ : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hsupp : ∃ S : Set D, IsClosed S ∧ S ⊆ D₀ ∧ L Sᶜ = 0) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
      φ' (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') := by
  have := WeakConv.isProbabilityMeasure hconv
  have hcpt := exists_isCompact_subset_compl_le hLt hsupp
  exact ⟨fun ε hε => hφ.tendsto_measure_remainder hφ' hr hθ hconv hcpt hε,
    hφ.weakConv_map hφ' hr hθ hconv hcpt⟩

end DeltaMethod

section Examples

/-- The directional derivative (12) of `θ ↦ max{θ, 0}` at `θ₀` (Fang and Santos (2019),
Example 2.1 (cont.), p. 384): `h` if `θ₀ > 0`, `max{h, 0}` if `θ₀ = 0`, `0` if `θ₀ < 0`. -/
noncomputable def maxZeroDeriv (θ₀ : ℝ) (h : ℝ) : ℝ :=
  if 0 < θ₀ then h else if θ₀ = 0 then max h 0 else 0

/-- **Example 2.1** (Fang and Santos (2019), p. 381; derivative (12), p. 384): `θ ↦ max{θ, 0}` is
Hadamard directionally differentiable at every `θ₀ ∈ ℝ` tangentially to `D₀ = ℝ`, with
derivative `maxZeroDeriv θ₀`. -/
theorem hadamardDirDiff_max_zero (θ₀ : ℝ) :
    HadamardDirDiff (fun θ : ℝ => max θ 0) univ θ₀ univ (maxZeroDeriv θ₀) where
  continuousOn := by
    unfold maxZeroDeriv
    split_ifs
    · exact continuousOn_id
    · exact (continuous_id.max continuous_const).continuousOn
    · exact continuousOn_const
  tendsto := by
    intro t h h₀ _ ht ht0 hh _
    have hth : Tendsto (fun n => t n * h n) atTop (𝓝 0) := by simpa using ht0.mul hh
    have hθth : Tendsto (fun n => θ₀ + t n * h n) atTop (𝓝 θ₀) := by
      simpa using tendsto_const_nhds.add hth
    simp only [smul_eq_mul]
    unfold maxZeroDeriv
    split_ifs with h1 h2
    · refine hh.congr' ((hθth.eventually (lt_mem_nhds h1)).mono fun n hn => ?_)
      beta_reduce
      rw [max_eq_left hn.le, max_eq_left h1.le, add_sub_cancel_left, ← mul_assoc,
        inv_mul_cancel₀ (ht n).ne', one_mul]
    · subst h2
      refine (((continuous_id.max continuous_const).tendsto h₀).comp hh).congr fun n => ?_
      simp only [Function.comp, id, zero_add, max_self, sub_zero]
      rw [show max (t n * h n) 0 = t n * max (h n) 0 by
          rw [mul_max_of_nonneg _ _ (ht n).le, mul_zero], ← mul_assoc,
        inv_mul_cancel₀ (ht n).ne', one_mul]
    · have h3 : θ₀ < 0 := lt_of_le_of_ne (not_lt.1 h1) h2
      refine tendsto_const_nhds.congr' ((hθth.eventually (gt_mem_nhds h3)).mono fun n hn => ?_)
      beta_reduce
      rw [max_eq_right hn.le, max_eq_right h3.le, sub_self, mul_zero]

/-- In accord with Proposition 2.1 (Fang and Santos (2019), p. 384): the derivative (12) at
`θ₀ = 0` is not additive. -/
theorem maxZeroDeriv_zero_not_additive :
    maxZeroDeriv 0 (1 + -1) ≠ maxZeroDeriv 0 1 + maxZeroDeriv 0 (-1) := by
  norm_num [maxZeroDeriv]

/-- `θ ↦ max{θ, 0}` is not Hadamard differentiable at `0` (tangentially to `ℝ`), for any
candidate derivative: the one-sided quotients along `t_n = ±1/(n+1)`, `h_n = 1` have the
different limits `1` and `0`. -/
theorem not_hadamardDiff_max_zero (φ' : ℝ → ℝ) :
    ¬ HadamardDiff (fun θ : ℝ => max θ 0) univ 0 univ φ' := by
  intro hd
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 := hd.tendsto (fun n => 1 / ((n : ℝ) + 1)) (fun _ => 1) 1 trivial
    (fun n => (hpos n).ne') tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    (fun _ => trivial)
  have h2 := hd.tendsto (fun n => -(1 / ((n : ℝ) + 1))) (fun _ => 1) 1 trivial
    (fun n => neg_ne_zero.2 (hpos n).ne')
    (by have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg; rwa [neg_zero] at this)
    tendsto_const_nhds (fun _ => trivial)
  have e1 : ∀ n : ℕ, ((1 / ((n : ℝ) + 1))⁻¹ • (max (0 + (1 / ((n : ℝ) + 1)) • (1 : ℝ)) 0 -
      max 0 0)) = 1 := by
    intro n
    rw [smul_eq_mul, smul_eq_mul, mul_one, zero_add, max_eq_left (hpos n).le, max_self,
      sub_zero, inv_mul_cancel₀ (hpos n).ne']
  have e2 : ∀ n : ℕ, ((-(1 / ((n : ℝ) + 1)))⁻¹ • (max (0 + (-(1 / ((n : ℝ) + 1))) • (1 : ℝ)) 0
      - max 0 0)) = 0 := by
    intro n
    rw [smul_eq_mul, smul_eq_mul, mul_one, zero_add,
      max_eq_right (neg_nonpos.2 (hpos n).le), max_self, sub_zero, mul_zero]
  simp only [e1] at h1
  simp only [e2] at h2
  have := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)
  norm_num at this

/-- The absolute value is Hadamard directionally differentiable at `0` tangentially to `ℝ`, with
the nonlinear derivative `h ↦ |h|` (the library's illustration). -/
theorem hadamardDirDiff_abs_zero :
    HadamardDirDiff (fun θ : ℝ => |θ|) univ 0 univ (fun h => |h|) where
  continuousOn := continuous_abs.continuousOn
  tendsto := by
    intro t h h₀ _ ht _ hh _
    refine ((continuous_abs.tendsto h₀).comp hh).congr fun n => ?_
    simp only [Function.comp, smul_eq_mul, zero_add, abs_zero, sub_zero, abs_mul,
      abs_of_pos (ht n)]
    rw [← mul_assoc, inv_mul_cancel₀ (ht n).ne', one_mul]

/-- The maximum of two coordinates, `(x₁, x₂) ↦ max{x₁, x₂}` on `ℝ × ℝ` (sup norm), is Hadamard
directionally differentiable at a tie `(a, a)` tangentially to `ℝ × ℝ`, with the nonlinear
derivative `h ↦ max{h₁, h₂}` (the library's illustration). -/
theorem hadamardDirDiff_max_fst_snd (a : ℝ) :
    HadamardDirDiff (fun x : ℝ × ℝ => max x.1 x.2) univ (a, a) univ (fun h => max h.1 h.2) where
  continuousOn := (continuous_fst.max continuous_snd).continuousOn
  tendsto := by
    intro t h h₀ _ ht _ hh _
    refine (((continuous_fst.max continuous_snd).tendsto h₀).comp hh).congr fun n => ?_
    simp only [Function.comp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, max_self, max_add_add_left, add_sub_cancel_left]
    rw [← mul_max_of_nonneg _ _ (ht n).le, ← mul_assoc, inv_mul_cancel₀ (ht n).ne', one_mul]

end Examples

end EmpiricalProcess
