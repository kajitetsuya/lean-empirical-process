/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootExamples
import EmpiricalProcess.Literature.CubeRootNumericalHessian
import Mathlib.Data.Rat.Denumerable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.4: the bootstrap for empirical risk minimization

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), Section 3.1
(Lemma 1, p. 2210) and Section 4.4 (p. 2214), with the Supplemental Material, Section A.5
(Condition ERM and Corollary ERM, pp. 24–25).

`EmpiricalProcess.Literature.CubeRootExamples` proves display (9) for the empirical risk
minimizer with `d = 1` (the threshold classifier, `m_ERM(z, θ) = −1(h_θ(x) ≠ y)`, `qₙ = 1`,
`rₙ = n^{1/3}`). This file proves display (10), the consistency of the reshaped Efron bootstrap
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½H₀s²}`, from the same primitive conditions, through
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`.

## Main declarations

* `exists_measurable_isMaxOn_of_approx`, `exists_measurable_near_max_of_approx`: measurable
  (near) maximizers from a countable family of measurable candidates.
* `ermCand`, `exists_ermCand_ge`: a countable candidate set for criteria that depend on `θ` only
  through `{i : xᵢ < θ}` plus a continuous term.
* `locallyUniformCovariance_ermCrit`: Condition CRA (iv) in the locally uniform form used by the
  paper's Lemma A.9 (`LocallyUniformCovariance`), from the differentiability of `F` near `θ₀`
  with a derivative continuous at `θ₀` (online appendix, p. 25).
* `condWeakConvOuterProb_ermBootstrap_argmax`: **Theorem 1, display (10), for empirical risk
  minimization**, with the numerical derivative estimator `H̃ₙ^{ND}` of `H₀` (Lemma 1, proved for
  `d = 1` in `tendstoOuterProb_ndHessian`), and the consistency and rate of `θ̂ₙ` derived
  (Lemmas A.1, A.3, `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`).
* `ermSampleMax`, `ermBootMax`: a measurable exact maximizer `θ̂ₙ` of `M̂ₙ` and a measurable near
  maximizer `θ̃*ₙ` of the reshaped bootstrap criterion over `Θ = [a, b]`.
* `condWeakConvOuterProb_ermExample_bootstrap_argmax`: display (10) for the concrete law
  `ermExample` (`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`) of `weakConv_ermExample_argmax`, with
  these estimators and `εₙ = n^{−1/4}`.

## Deviations

* The estimator of `H₀` is the generic numerical derivative estimator `H̃ₙ^{ND}` of Section 3.1
  (with `d = 1`), whose consistency (Lemma 1) is proved here, not the case-specific plug-in
  estimator `2p̂ₙ(θ̂ₙ)f̂ₙ(θ̂ₙ)` of the online appendix (p. 24), which needs nonparametric estimators
  of `p` (the derivative of `P(y = 1 | x = ·)`) and `f`.
* The primitive conditions are those of `weakConv_ermEstimator_argmax` (weaker than Condition
  ERM; see its docstring). The positivity condition on `C₀` in Condition CRA (iv) is not used.
* `θ̃*ₙ` maximizes the reshaped criterion up to `o(rₙ⁻²)`, as in Theorem 1; the reshaped
  criterion need not attain its supremum (it has jumps of both signs).

## Literature input

* Pollard's maximal inequality (D. Pollard, *Asymptotics via empirical processes*, Statist.
  Sci. 4 (1989), 341–354, Theorem 4.2), for the sample (`hmax0`, `hmax`, as in
  `weakConv_ermEstimator_argmax`) and for the bootstrap sample (`hmax0b`, `hmaxb`, the form used in
  the proofs of Lemmas A.6 and A.8, online appendix, pp. 6–8), stated on the canonical product
  space `𝒳ⁿ × {1, …, n}ⁿ`. For the bootstrap form, Pollard (1989) applied
  conditionally on the data to i.i.d. sampling from `Pₙ` gives the bound `C·J·√(Pₙ F²/n)`;
  Jensen's inequality, `E√(Pₙ F²) ≤ √(P F²)`, and the bound of a product-space outer expectation
  by the iterated one give the stated form. All four are proved for these classes in
  `exists_pollard_ermCrit` (`EmpiricalProcess.Literature.CubeRootPollard`).
* The limit process: a two-sided Brownian motion with an a.s. unique maximizer of
  `G₀(s) − ½H₀s²` (Kim and Pollard (1990), Ann. Statist. 18, Lemma 2.6), through its properties,
  as in `weakConv_ermEstimator_argmax`.

## Not formalized

* The plug-in estimator of p. 24, the other examples of Section 4, and `d > 1`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Measurable maximizers over a countable candidate family -/

section Selection

variable {α : Type*} [MeasurableSpace α] {Θ : Set ℝ} {f : α → ℝ → ℝ} {c : ℕ → α → ℝ}

/-- **A measurable exact maximizer**: if measurable candidates `c k x ∈ Θ` approximate the values
of `f x` on `Θ` from above (`happrox`) and `f x` attains its maximum over the candidates
(`hatt`), then `f x` has a maximizer over `Θ` depending measurably on `x`. -/
theorem exists_measurable_isMaxOn_of_approx (hc : ∀ k, Measurable (c k))
    (hcΘ : ∀ k x, c k x ∈ Θ) (hfc : ∀ k, Measurable fun x => f x (c k x))
    (happrox : ∀ x, ∀ θ ∈ Θ, ∀ τ : ℝ, 0 < τ → ∃ k, f x θ ≤ f x (c k x) + τ)
    (hatt : ∀ x, ∃ k, ∀ j, f x (c j x) ≤ f x (c k x)) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Θ) ∧ ∀ x, ∀ θ ∈ Θ, f x θ ≤ f x (g x) := by
  classical
  refine ⟨fun x => c (Nat.find (hatt x)) x, Measurable.find hc (fun k => ?_) hatt,
    fun x => hcΘ _ _, fun x θ hθ => ?_⟩
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hfc j) (hfc k)
  · have hk := Nat.find_spec (hatt x)
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    obtain ⟨j, hj⟩ := happrox x θ hθ τ hτ
    linarith [hk j]

/-- **A measurable near maximizer**: if measurable candidates `c k x ∈ Θ` approximate the values
of `f x` on `Θ` from above and their values are bounded above, then for every `tol > 0` there is
a measurable `g` with `g x ∈ Θ` and `f x θ ≤ f x (g x) + tol` for all `θ ∈ Θ`. For parameters in
any measurable space see `exists_measurable_near_maxOn_of_approx`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample`). -/
theorem exists_measurable_near_max_of_approx (hc : ∀ k, Measurable (c k))
    (hcΘ : ∀ k x, c k x ∈ Θ) (hfc : ∀ k, Measurable fun x => f x (c k x))
    (happrox : ∀ x, ∀ θ ∈ Θ, ∀ τ : ℝ, 0 < τ → ∃ k, f x θ ≤ f x (c k x) + τ)
    (hbdd : ∀ x, BddAbove (range fun k => f x (c k x))) {tol : ℝ} (htol : 0 < tol) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Θ) ∧ ∀ x, ∀ θ ∈ Θ, f x θ ≤ f x (g x) + tol := by
  classical
  set S : α → ℝ := fun x => ⨆ k, f x (c k x) with hSdef
  have hS : Measurable S := Measurable.iSup hfc
  have hex : ∀ x, ∃ k, S x - tol < f x (c k x) := fun x =>
    exists_lt_of_lt_ciSup (by linarith : S x - tol < S x)
  refine ⟨fun x => c (Nat.find (hex x)) x,
    Measurable.find hc (fun k => measurableSet_lt (hS.sub_const tol) (hfc k)) hex,
    fun x => hcΘ _ _, fun x θ hθ => ?_⟩
  have hk := Nat.find_spec (hex x)
  have hθS : f x θ ≤ S x := le_of_forall_pos_le_add fun τ hτ => by
    obtain ⟨j, hj⟩ := happrox x θ hθ τ hτ
    have := le_ciSup (hbdd x) j
    linarith
  linarith

end Selection

/-! ### Candidates for step criteria on `[a, b]` -/

section Candidates

/-- A countable candidate set in `[a, b]` for criteria that depend on `θ` through
`{i : xᵢ < θ}` and a continuous term: the points `xᵢ` and the rationals, clipped to `[a, b]`, and
`b`. -/
noncomputable def ermCand (a b : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then max a (min b (x ⟨k, h⟩))
  else if k = n then b else max a (min b ((Denumerable.ofNat ℚ (k - n - 1) : ℚ) : ℝ))

theorem ermCand_mem {a b : ℝ} (hab : a ≤ b) {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    ermCand a b x k ∈ Icc a b := by
  unfold ermCand
  split_ifs
  · exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem measurable_ermCand {β : Type*} [MeasurableSpace β] (a b : ℝ) {n : ℕ}
    {x : β → Fin n → ℝ} (hx : Measurable x) (k : ℕ) : Measurable fun y => ermCand a b (x y) k := by
  unfold ermCand
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    exact measurable_const.max (measurable_const.min ((measurable_pi_apply _).comp hx))
  · by_cases h' : k = n
    · subst h'
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact measurable_const
    · simp only [h, h', ↓reduceDIte, ↓reduceIte]
      exact measurable_const

/-- **The candidates represent a step criterion**: if `f − g` depends on `θ` only through
`{i : xᵢ < θ}` and `g` is continuous, then for `θ ∈ [a, b]` and `τ > 0` some candidate `c` has
`f(θ) − g(θ) = f(c) − g(c)` and `|g(c) − g(θ)| < τ`. -/
theorem exists_ermCand_sub_eq {a b : ℝ} {n : ℕ} (x : Fin n → ℝ) {f g : ℝ → ℝ}
    (hstep : ∀ θ θ', (∀ i, x i < θ ↔ x i < θ') → f θ - g θ = f θ' - g θ')
    (hg : Continuous g) {θ : ℝ} (hθ : θ ∈ Icc a b) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k, f θ - g θ = f (ermCand a b x k) - g (ermCand a b x k) ∧
      |g (ermCand a b x k) - g θ| < τ := by
  by_cases h1 : ∃ i, x i = θ
  · obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    have : ermCand a b x i = θ := by
      simp only [ermCand, i.2, ↓reduceDIte, Fin.eta, hi]
      rw [min_eq_right hθ.2, max_eq_right hθ.1]
    rw [this, sub_self, abs_zero]; exact ⟨rfl, hτ⟩
  by_cases h2 : θ = b
  · refine ⟨n, ?_⟩
    have : ermCand a b x n = θ := by simp [ermCand, h2]
    rw [this, sub_self, abs_zero]; exact ⟨rfl, hτ⟩
  have hθb : θ < b := lt_of_le_of_ne hθ.2 h2
  simp only [not_exists] at h1
  have hF : IsClosed (range x) := (finite_range x).isClosed
  have hθF : θ ∈ (range x)ᶜ := by
    rintro ⟨i, hi⟩; exact h1 i hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl θ hθF
  obtain ⟨ρ, hρ, hgc⟩ := Metric.continuous_iff.1 hg θ τ hτ
  set t := min (min b (θ + ε)) (θ + ρ) with htdef
  have hθt : θ < t := lt_min (lt_min hθb (by linarith)) (by linarith)
  obtain ⟨q, hθq, hqt⟩ := exists_rat_btwn hθt
  have hqb : (q : ℝ) ≤ b := (hqt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hqε : (q : ℝ) < θ + ε := hqt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hqρ : (q : ℝ) < θ + ρ := hqt.trans_le (min_le_right _ _)
  obtain ⟨j, hj⟩ := (Denumerable.eqv ℚ).symm.surjective q
  change Denumerable.ofNat ℚ j = q at hj
  refine ⟨n + 1 + j, ?_⟩
  have hcq : ermCand a b x (n + 1 + j) = q := by
    have hk1 : ¬ (n + 1 + j < n) := by omega
    have hk2 : n + 1 + j ≠ n := by omega
    have hk3 : n + 1 + j - n - 1 = j := by omega
    simp only [ermCand, hk1, hk2, ↓reduceDIte, ↓reduceIte, hk3, hj]
    rw [min_eq_right hqb, max_eq_right (hθ.1.trans hθq.le)]
  rw [hcq]
  have hiff : ∀ i, x i < θ ↔ x i < q := by
    intro i
    refine ⟨fun h => h.trans hθq, fun h => ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have hmem : x i ∈ ball θ ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hball hmem ⟨i, rfl⟩
  refine ⟨hstep θ q hiff, ?_⟩
  have hgq : dist (g q) (g θ) < τ := hgc q (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rwa [Real.dist_eq] at hgq

/-- **The candidates approximate a step criterion from above**: under the hypotheses of
`exists_ermCand_sub_eq`, some candidate `c` has `f(θ) ≤ f(c) + τ`. -/
theorem exists_ermCand_ge {a b : ℝ} {n : ℕ} (x : Fin n → ℝ) {f g : ℝ → ℝ}
    (hstep : ∀ θ θ', (∀ i, x i < θ ↔ x i < θ') → f θ - g θ = f θ' - g θ')
    (hg : Continuous g) {θ : ℝ} (hθ : θ ∈ Icc a b) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k, f θ ≤ f (ermCand a b x k) + τ := by
  obtain ⟨k, h1, h2⟩ := exists_ermCand_sub_eq x hstep hg hθ hτ
  refine ⟨k, ?_⟩
  rw [abs_lt] at h2
  linarith

end Candidates

/-! ### The ERM criterion as a step function of `θ` -/

section Step

/-- `m_ERM(z, θ)` depends on `θ` only through `1(x < θ)`. -/
theorem ermCrit_eq_of_iff {θ θ' : ℝ} {z : Bool × ℝ} (h : z.2 < θ ↔ z.2 < θ') :
    ermCrit θ z = ermCrit θ' z := by
  rw [ermCrit_eq, ermCrit_eq]
  rcases lt_or_ge z.2 θ with h1 | h1
  · rw [ltInd_of_lt h1, ltInd_of_lt (h.1 h1)]
  · rw [ltInd_of_le h1, ltInd_of_le (not_lt.1 fun h2 => (not_lt.2 h1) (h.2 h2))]

theorem sampleMean_ermCrit_eq_of_iff {n : ℕ} {x : Fin n → Bool × ℝ} {θ θ' : ℝ}
    (h : ∀ i, (x i).2 < θ ↔ (x i).2 < θ') :
    sampleMean (fun z θ => ermCrit θ z) x θ = sampleMean (fun z θ => ermCrit θ z) x θ' := by
  unfold sampleMean
  congr 1
  exact Finset.sum_congr rfl fun i _ => ermCrit_eq_of_iff (h i)

theorem measurable_ermCrit_comp {β : Type*} [MeasurableSpace β] {c : β → ℝ} {z : β → Bool × ℝ}
    (hc : Measurable c) (hz : Measurable z) : Measurable fun y => ermCrit (c y) (z y) := by
  have heq : (fun y => ermCrit (c y) (z y)) = fun y => -boolSign (z y).1 *
      {y | (z y).2 < c y}.indicator 1 y - (if (z y).1 then 0 else 1) := by
    funext y
    rw [ermCrit_eq]
    by_cases h : (z y).2 < c y
    · rw [ltInd_of_lt h, indicator_of_mem (show y ∈ {y | (z y).2 < c y} from h)]; rfl
    · rw [ltInd_of_le (not_lt.1 h), indicator_of_notMem (show y ∉ {y | (z y).2 < c y} from h)]
  rw [heq]
  have hb : Measurable fun y => boolSign (z y).1 :=
    (measurable_of_countable boolSign).comp (measurable_fst.comp hz)
  have hi : Measurable fun y => (if (z y).1 then (0 : ℝ) else 1) :=
    (measurable_of_countable fun b : Bool => if b then (0 : ℝ) else 1).comp
      (measurable_fst.comp hz)
  exact (hb.neg.mul (measurable_const.indicator
    (measurableSet_lt (measurable_snd.comp hz) hc))).sub hi

theorem measurable_sampleMean_ermCrit_comp {β : Type*} [MeasurableSpace β] {n : ℕ} {c : β → ℝ}
    {x : β → Fin n → Bool × ℝ} (hc : Measurable c) (hx : Measurable x) :
    Measurable fun y => sampleMean (fun z θ => ermCrit θ z) (x y) (c y) := by
  unfold sampleMean
  exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    measurable_ermCrit_comp hc ((measurable_pi_apply i).comp hx))

theorem abs_sampleMean_ermCrit_le_one {n : ℕ} (x : Fin n → Bool × ℝ) (θ : ℝ) :
    |sampleMean (fun z θ => ermCrit θ z) x θ| ≤ 1 := by
  unfold sampleMean
  refine abs_inv_mul_sum_le_one (g := ermCrit θ) (fun z => ?_) x
  rw [ermCrit, abs_neg]
  by_cases hz : z ∈ ermMisclass θ <;> simp [hz]

end Step

/-! ### Condition CRA (iv), locally uniform form -/

section Covariance

/-- **A local linearization bound**: if `F' = f` on `ball θ₀ η` and `f` is continuous at `θ₀`,
then for every `ε > 0` there is `ρ > 0` with `|F(b) − F(a) − f(θ₀)(b − a)| ≤ ε|b − a|` for all
`a, b ∈ closedBall θ₀ ρ`. -/
theorem exists_abs_sub_sub_mul_le_of_hasDerivAt {F f : ℝ → ℝ} {θ0 η : ℝ} (hη : 0 < η)
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt F (f θ) θ) (hfc : ContinuousAt f θ0) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ > 0, ∀ a ∈ closedBall θ0 ρ, ∀ b ∈ closedBall θ0 ρ,
      |F b - F a - f θ0 * (b - a)| ≤ ε * |b - a| := by
  obtain ⟨ρ1, hρ1, hc⟩ := Metric.continuousAt_iff.1 hfc ε hε
  refine ⟨min ρ1 η / 2, by positivity, fun a ha b hb => ?_⟩
  have hsub : closedBall θ0 (min ρ1 η / 2) ⊆ ball θ0 (min ρ1 η) :=
    closedBall_subset_ball (half_lt_self (lt_min hρ1 hη))
  have hη' : ball θ0 (min ρ1 η) ⊆ ball θ0 η := ball_subset_ball (min_le_right _ _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := closedBall θ0 (min ρ1 η / 2))
    (f := fun y => F y - f θ0 * y) (f' := fun y => f y - f θ0)
    (fun y hy => (((hFd y (hη' (hsub hy))).sub ((hasDerivAt_id y).const_mul (f θ0))).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hc (lt_of_lt_of_le (hsub hy) (min_le_left _ _))).le)
    (convex_closedBall _ _) ha hb
  simp only [Real.norm_eq_abs] at h
  calc |F b - F a - f θ0 * (b - a)| = |F b - f θ0 * b - (F a - f θ0 * a)| := by ring_nf
    _ ≤ ε * |b - a| := h

private theorem abs_min_le_abs_add_abs (s t : ℝ) : |min s t| ≤ |s| + |t| := by
  rcases min_choice s t with h | h <;> rw [h] <;> linarith [abs_nonneg s, abs_nonneg t]

/-- **Condition CRA (iv) for empirical risk minimization, in the locally uniform form**
`LocallyUniformCovariance` (p. 2209; online appendix, p. 25): for every `δₙ > 0` with
`δₙ = O(rₙ⁻¹)`, uniformly in `|θ − θ₀| ≤ δₙ`,
`δₙ⁻¹ E[(m(θ + δₙs) − m(θ))(m(θ + δₙt) − m(θ))] → f(θ₀)(s ∧ t − s ∧ 0 − 0 ∧ t) = C_ERM(s, t)`.
Only the differentiability of `F(θ) = P(x < θ)` on a ball around `θ₀`, with derivative `f`
continuous at `θ₀`, is used (the online appendix uses Condition ERM (ii)); `rₙ → ∞` is used only
through `δₙ → 0`. -/
theorem locallyUniformCovariance_ermCrit (P : Measure (Bool × ℝ)) [IsFiniteMeasure P]
    (Θ : Set ℝ) {θ0 η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousAt f θ0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    LocallyUniformCovariance P Θ θ0 r (fun _ => 1) (fun _ => ermCrit)
      (fun s t => f θ0 * (min s t - min s 0 - min 0 t)) := by
  intro δ hδpos ⟨C, hC⟩ s t ε hε
  set R := |s| + |t| with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨ρ, hρ, hlin⟩ := exists_abs_sub_sub_mul_le_of_hasDerivAt hη hFd hfc
    (ε := ε / (3 * R + 1)) (by positivity)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hCr : Tendsto (fun n => C / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr ?_ hC
    filter_upwards [hδpos] with n hn using hn.le
  have hsmall : ∀ᶠ n in atTop, δ n * (1 + R) ≤ ρ := by
    have h := hδ0.mul_const (1 + R)
    rw [zero_mul] at h
    exact (h.eventually (ge_mem_nhds hρ))
  filter_upwards [hδpos, hsmall] with n hn hsn θ _ hθ
  set D : ℝ → ℝ := fun u => ermF P (θ + δ n * u) - ermF P θ - f θ0 * (δ n * u) with hDdef
  have hθ' : θ ∈ closedBall θ0 ρ := by
    rw [mem_closedBall, Real.dist_eq, ← Real.norm_eq_abs]
    nlinarith [hθ]
  have hD : ∀ u, |u| ≤ R → |D u| ≤ ε / (3 * R + 1) * (δ n * |u|) := by
    intro u hu
    have hmem : θ + δ n * u ∈ closedBall θ0 ρ := by
      rw [mem_closedBall, Real.dist_eq]
      rw [Real.norm_eq_abs] at hθ
      calc |θ + δ n * u - θ0| ≤ |θ - θ0| + |δ n * u| := by
            rw [show θ + δ n * u - θ0 = (θ - θ0) + δ n * u by ring]; exact abs_add_le _ _
        _ ≤ δ n + δ n * R := by
            rw [abs_mul, abs_of_pos hn]; gcongr
        _ ≤ ρ := by linarith
    have h := hlin θ hθ' _ hmem
    rw [show θ + δ n * u - θ = δ n * u by ring, abs_mul, abs_of_pos hn] at h
    exact h
  have hm : ∀ u v : ℝ, min (θ + δ n * u) (θ + δ n * v) = θ + δ n * min u v := fun u v => by
    rw [min_add_add_left, mul_min_of_nonneg _ _ hn.le]
  have h1 := hm 0 t
  have h2 := hm s 0
  simp only [mul_zero, add_zero] at h1 h2
  simp only [smul_eq_mul]
  rw [integral_ermCrit_sub_mul_sub, h1, h2, hm s t]
  have hu1 := hD (min 0 t) ((abs_min_le_abs_add_abs 0 t).trans (by simp [hRdef]))
  have hu2 := hD (min s 0) ((abs_min_le_abs_add_abs s 0).trans (by simp [hRdef]))
  have hu3 := hD (min s t) (abs_min_le_abs_add_abs s t)
  have hkey : 1 / δ n * (ermF P θ - ermF P (θ + δ n * min 0 t) - ermF P (θ + δ n * min s 0) +
      ermF P (θ + δ n * min s t)) - f θ0 * (min s t - min s 0 - min 0 t) =
      (D (min s t) - D (min 0 t) - D (min s 0)) / δ n := by
    simp only [hDdef]; field_simp; ring
  rw [hkey, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hb1 : |min 0 t| ≤ R := (abs_min_le_abs_add_abs 0 t).trans (by simp [hRdef])
  have hb2 : |min s 0| ≤ R := (abs_min_le_abs_add_abs s 0).trans (by simp [hRdef])
  have hb3 : |min s t| ≤ R := abs_min_le_abs_add_abs s t
  have htri : |D (min s t) - D (min 0 t) - D (min s 0)| ≤
      |D (min s t)| + |D (min 0 t)| + |D (min s 0)| := by
    have := abs_sub (D (min s t) - D (min 0 t)) (D (min s 0))
    have := abs_sub (D (min s t)) (D (min 0 t))
    linarith
  have hε' : ε / (3 * R + 1) * (δ n * (3 * R)) ≤ ε * δ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hn.le, hε.le]
  have hsum : |D (min s t)| + |D (min 0 t)| + |D (min s 0)| ≤
      ε / (3 * R + 1) * (δ n * (3 * R)) := by
    have hc : 0 ≤ ε / (3 * R + 1) := by positivity
    calc |D (min s t)| + |D (min 0 t)| + |D (min s 0)| ≤
        ε / (3 * R + 1) * (δ n * |min s t|) + ε / (3 * R + 1) * (δ n * |min 0 t|) +
          ε / (3 * R + 1) * (δ n * |min s 0|) := by linarith
      _ = ε / (3 * R + 1) * (δ n * (|min s t| + |min 0 t| + |min s 0|)) := by ring
      _ ≤ ε / (3 * R + 1) * (δ n * (3 * R)) := by gcongr; linarith
  linarith

end Covariance

/-! ### Display (10) for empirical risk minimization -/

section Display10

/-- The numerical derivative estimator as a bilinear form on `ℝ`: `(u, v) ↦ H̃^{ND} uv`. -/
noncomputable def ndHessianBilin (M : ℝ → ℝ) (θ ε : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ndHessian M θ ε • ContinuousLinearMap.mul ℝ ℝ

theorem smul_clmMul_apply (c u v : ℝ) : (c • ContinuousLinearMap.mul ℝ ℝ) u v = c * (u * v) := by
  simp

theorem norm_smul_clmMul_sub_le (c c' : ℝ) :
    ‖c • ContinuousLinearMap.mul ℝ ℝ - c' • ContinuousLinearMap.mul ℝ ℝ‖ ≤ |c - c'| := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.opNorm_mul_le _ _)

/-- **Theorem 1, display (10)** (p. 2210) **for the empirical risk minimizer of Section 4.4**
(p. 2214; online appendix, Section A.5, pp. 24–25), `d = 1`: for i.i.d. data `Xᵢ = (yᵢ, xᵢ) ∼ P`
on `(Ω, μ)`, `m = m_ERM` (`ermCrit`), `qₙ = 1`, `rₙ = n^{1/3}`, an approximate maximizer `θ̂ₙ`
of `M̂ₙ`, the numerical derivative estimator
`H̃ₙ = −(M̂ₙ(θ̂ₙ + 2εₙ) − 2M̂ₙ(θ̂ₙ) + M̂ₙ(θ̂ₙ − 2εₙ))/(4εₙ²)` (`ndHessianBilin`; Section 3.1),
Efron's resampling `w ∼ efronMeasure n` and an approximate maximizer `θ̃*ₙ` of the reshaped
bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½H̃ₙ(θ − θ̂ₙ)²`,
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½H₀s²}` conditionally on the data, in outer
probability, with `H₀ = −d'(θ₀)` and `G₀` the two-sided Brownian motion of display (9).

**Primitive conditions**: those of `weakConv_ermEstimator_argmax` (implied by Condition ERM).
**Tuning**: `εₙ > 0`, `εₙ → 0` and `n^{1/3}εₙ → ∞` (Lemma 1).

**Derived here**: Condition CRA (i)–(v) and the measurability conditions (as in display (9)); the
locally uniform form of Condition CRA (iv) (`locallyUniformCovariance_ermCrit`); the consistency
and rate of `θ̂ₙ` (Lemmas A.1, A.3, `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`); the
consistency `H̃ₙ →_P H₀` (Lemma 1, `tendstoOuterProb_ndHessian`). The conclusion is
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`.

**Literature hypotheses**:
* `hmax0`, `hmax`: Pollard (1989), *Asymptotics via empirical processes*, Statist. Sci. 4,
  341–354, Theorem 4.2, for the sample, as in `weakConv_ermEstimator_argmax`;
* `hmax0b`, `hmaxb`: the same inequality for the bootstrap sample (the form used in the proofs of
  Lemmas A.6 and A.8, online appendix, pp. 6–8), conditionally on the data and integrated,
  stated on the canonical space `𝒳ⁿ × {1, …, n}ⁿ` (`(Pⁿ) ⊗ efronMeasure n`). The classes are VC
  with envelopes `F = 1` and `F = d̄^δ`, so these hold for some constants: Pollard (1989) applied
  conditionally on the data to i.i.d. sampling from `Pₙ` gives the bound `C·J·√(Pₙ F²/n)`;
  Jensen's inequality, `E√(Pₙ F²) ≤ √(P F²)`, and the bound of a product-space outer expectation
  by the iterated one give the stated form (proved in `exists_pollard_ermCrit`,
  `EmpiricalProcess.Literature.CubeRootPollard`);
* the limit process `G0`, `G0K`, `sl`, `hpath`, as in `weakConv_ermEstimator_argmax` (a two-sided
  Brownian motion; Kim and Pollard (1990), Lemma 2.6).

**Estimator hypotheses**: `θ̂ₙ` measurable with values in `Θ` and `hnear`; `θ̃*ₙ` jointly
measurable with values in `Θ` and `hnearb`. They hold for `Θ = [a, b]` with `ermSampleMax` and
`ermBootMax`.

Non-vacuity: `condWeakConvOuterProb_ermExample_bootstrap_argmax` (the concrete law `ermExample`,
with only the literature hypotheses left). -/
theorem condWeakConvOuterProb_ermBootstrap_argmax (P : Measure (Bool × ℝ))
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → Bool × ℝ} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (ermF P)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousOn f (ball θ0 η))
    {d d' : ℝ → ℝ} (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ermB P θ - ermA P θ) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, ermCrit θ z ∂P < ∫ z, ermCrit θ0 z ∂P)
    {K0 C K0b Cb : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂P|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)))
    (hmax0b : ∀ᶠ n in atTop,
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ|) ≤
        ENNReal.ofReal (K0b * Real.sqrt (1 / n)))
    (hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)))
    {G0 : Ω' → ℝ → ℝ} {G0K : ∀ K : Set ℝ, Ω' → LInf K}
    (hG0K : ∀ K : Set ℝ, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set ℝ, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => f θ0 * (min (c j : ℝ) (c l) - min (c j : ℝ) 0 - min 0 (c l : ℝ))))
    {θhat : ℕ → Ω → ℝ} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ermCrit (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, ermCrit θ (X i ω)}) atTop (𝓝 0))
    {εn : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < εn n) (hε0 : Tendsto εn atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * εn n) atTop atTop)
    {θt : ∀ n, Ω → (Fin n → Fin n) → ℝ} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => ermCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => ermCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) θ}) atTop (𝓝 0))
    {sl : Ω' → ℝ} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + d' θ0 * s ^ 2 / 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω))
      atTop (P'.map sl) := by
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : ℝ → ℝ := fun θ => ∫ z, ermCrit θ z ∂P with hM0
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hint2 : ball θ0 (η / 2) ⊆ Θ := hball2.trans hint
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  -- the population criterion and its derivatives
  have hM0eq : ∀ θ, M0 θ = ermB P θ - ermA P θ - P.real {z | z.1 = false} :=
    integral_ermCrit P
  have hM0cont : Continuous M0 := by
    have : M0 = fun θ => ermB P θ - ermA P θ - P.real {z | z.1 = false} := funext hM0eq
    rw [this]
    exact ((continuous_ermB P hF).sub (continuous_ermA P hF)).sub continuous_const
  have hM0d : ∀ θ ∈ ball θ0 η, HasDerivAt M0 (d θ) θ := by
    intro θ hθ
    have : M0 = fun θ => ermB P θ - ermA P θ - P.real {z | z.1 = false} := funext hM0eq
    rw [this]
    exact (hDd θ hθ).sub_const _
  have hlocmax : IsLocalMax M0 θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hd0 : d θ0 = 0 := hlocmax.hasDerivAt_eq_zero (hM0d θ0 (mem_ball_self hη))
  have hd'neg : d' θ0 < 0 :=
    neg_of_isLocalMax_of_hasDerivAt (Filter.mem_of_superset (ball_mem_nhds θ0 hη) hM0d)
      (hdd θ0 (mem_ball_self hη)) hd'0 hlocmax
  set DM : ℕ → ℝ → ℝ →L[ℝ] ℝ := fun _ θ => d θ • (1 : ℝ →L[ℝ] ℝ) with hDMdef
  set D2 : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun θ =>
    ContinuousLinearMap.toSpanSingleton ℝ (d' θ • (1 : ℝ →L[ℝ] ℝ)) with hD2def
  have hD2apply : ∀ θ h k : ℝ, D2 θ h k = d' θ * h * k := fun θ h k => by
    simp [hD2def]; ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 (η / 2),
      HasFDerivAt (fun θ => ∫ z, ermCrit θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have h := (hM0d θ (hball2 hθ)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (d θ) = d θ • (1 : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rw [heq] at h
    exact h
  have hD2M : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (DM n) (D2 θ) θ := by
    intro n θ hθ
    exact ((hdd θ (hball2 hθ)).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  have hD2cont : ContinuousAt D2 θ0 := by
    have heq : D2 = fun θ => d' θ • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (1 : ℝ →L[ℝ] ℝ) := by
      funext θ
      refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k => ?_
      rw [hD2apply]; simp; ring
    rw [heq]
    exact hd'c.smul continuousAt_const
  have hκ : 0 < -d' θ0 / 2 := by linarith
  have hcoer : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤ (-D2 θ0) h h := by
    intro h
    rw [neg_apply, neg_apply, hD2apply,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp [hDMdef, hd0]
  have hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ ball θ0 (η / 2),
      ‖(fun _ : ℕ => D2) n θ - D2 θ‖ ≤ ε := fun ε hε =>
    Eventually.of_forall fun θ _ => by simp [hε.le]
  -- Condition CRA (iii)
  obtain ⟨L, hL0, hL⟩ := exists_abs_ermF_sub_le P hη hFd hfc
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_incrClass_ermCrit_le
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, ermEnv θ0 δ z ^ 2 ∂P ≤ (2 * L) * δ :=
    Eventually.of_forall fun n δ hδ hδη => by
    rw [one_mul, integral_ermEnv_sq P hδ.le]
    have h1 : θ0 + δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδη.le
    have h2 : θ0 - δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδη.le
    have := hL _ h1 _ h2
    rw [show θ0 + δ - (θ0 - δ) = 2 * δ by ring,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at this
    linarith [le_abs_self (ermF P (θ0 + δ) - ermF P (θ0 - δ))]
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hc.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- separability and measurability
  have happrox := fun K n => exists_countable_approx_cubeRootClass_ermCrit Θ r θ0 K n (hr0 n)
  have hpsep : ∀ K : Set ℝ, IsCompact K → ∀ n, ∃ 𝓖 : Set (Bool × ℝ → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Bool × ℝ → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s z)) := by
    intro K _ n
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => ermCrit) K n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨t, htS, -, htz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => ermCrit) K n (t k),
      fun k => mem_image_of_mem _ (htS k), htz⟩
  have hclassm : ∀ (K : Set ℝ) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s) := fun K n s =>
    measurable_cubeRootClass (fun _ θ => measurable_ermCrit θ) n s
  have hsmeas : ∀ K : Set ℝ, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 (fun _ => ermCrit) K) n) δ) (x, e) := by
    intro K _ n δ _ e
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine measurable_indepSignedSup_of_approx (fun i t => (hclassm K n t).const_mul _) hSc
      (fun t => ?_) δ e
    obtain ⟨u, huS, hu, huz⟩ := hS t
    exact ⟨u, huS, hu, fun i y => (huz y).const_mul _⟩
  -- Lemmas A.1 and A.3
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => ermCrit) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq hδ) hDM hD2M
    hD2unif hD2cont hD1 hκ hcoer (e0 := fun _ => 1) (A0 := 1) hmax0
    (Eventually.of_forall fun _ => by norm_num) hmax hmom hθhatΘ hnear
  -- Lemma 1
  have hmaxμ : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral μ (fun ω => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i ω) θ - M0 θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)) :=
    hmax.mono fun n hn δ hδ hδη => (outerLIntegral_comp_sample_le hX (hlawn n)
      (fun x => MEstimators.locSup (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ)).trans (hn δ hδ hδη)
  have hHnd := tendstoOuterProb_ndHessian (μ := μ) hη2 hr hrq
    (Eventually.of_forall fun _ => one_pos) (M := fun _ => M0) (DM := fun _ => d)
    (D2M := fun _ => d') (D2M0 := d') (fun _ θ hθ => hM0d θ (hball2 hθ))
    (fun _ θ hθ => hdd θ (hball2 hθ)) (fun ε hε => Eventually.of_forall fun θ _ => by
      simp [hε.le]) hd'c hmaxμ hmom hrate hεpos hε0 hrε
  have hH : TendstoOuterProb μ (fun n ω => ndHessianBilin
      (sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i ω)) (θhat n ω) (εn n)) atTop
      (fun _ => (-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hHnd ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    rw [dist_eq_norm, ndHessianBilin] at hω
    rw [Real.dist_eq]
    exact hω.trans_le (norm_smul_clmMul_sub_le _ _)
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_ermCrit P Θ hη hFd
    (hfc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη))) hr
  -- the bootstrap maximal inequalities on `Ω × {1, …, n}ⁿ`
  have hmax0b' : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => ermCrit θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (K0b * Real.sqrt (1 / n)) :=
    hmax0b.mono fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n) (efronMeasure n)
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => ermCrit θ z) p.1 θ|)).trans hn
  have hmaxb' : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)) :=
    hmaxb.mono fun n hn δ hδ hδη => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      (hn δ hδ hδη)
  -- the limit: coercivity and the drift
  have hcoerH : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤
      ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) h h := by
    intro h
    rw [smul_clmMul_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hquad : ∀ s : ℝ, -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s =
      d' θ0 * s ^ 2 / 2 := fun s => by rw [smul_clmMul_apply]; ring
  have hpathH : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s +
      -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s <
        G0 ω (sl ω) + -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) (sl ω) (sl ω) := by
    simp_rw [hquad]; exact hpath
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance P
    hX hlawn hη2 hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => ermCrit)
    (fun _ θ => measurable_ermCrit θ) (fun _ θ _ => integrable_ermCrit P θ) hDM hD2M
    hD2unif hD2cont hD1 (dbar := fun _ δ => ermEnv θ0 δ) (fun _ δ => measurable_ermEnv θ0 δ)
    (fun _ δ θ _ hθ z => abs_ermCrit_sub_le_ermEnv (by simpa [Real.norm_eq_abs] using hθ) z)
    (fun _ δ => MemLp.of_bound (measurable_ermEnv θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ermEnv_nonneg _ _ _)]; exact ermEnv_le_one _ _ _))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ Θ θ0 δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : Bool × ℝ | (1 : ℝ) < 1 * ermEnv θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact ermEnv_le_one _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R hR => ⟨L, by
      have hRr : Tendsto (fun n => R / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
      filter_upwards [hRr.eventually (ge_mem_nhds (half_pos hη))] with n hn θ θ' hθ hθ'
      rw [integral_abs_ermCrit_sub_eq, Real.norm_eq_abs]
      refine hL θ ?_ θ' ?_
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ; linarith
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ'; linarith⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoerH (e0 := fun _ => 1) (A0 := 1) hmax0b'
    (Eventually.of_forall fun _ => by norm_num) hmaxb' hmom hG0K hG0Km hG0Ktight hG0Kmarg
    hθtm hθtΘ hnearb hslm hpathH hltight

end Display10


/-! ### Measurable estimators on `Θ = [a, b]` -/

section Estimators

theorem measurable_snd_comp_pi {β : Type*} [MeasurableSpace β] {n : ℕ}
    {x : β → Fin n → Bool × ℝ} (hx : Measurable x) : Measurable fun y (i : Fin n) => (x y i).2 :=
  measurable_pi_iff.mpr fun i => measurable_snd.comp ((measurable_pi_apply i).comp hx)

/-- The bootstrap sample `(x_{w 1}, …, x_{w n})` is a measurable function of `(x, w)`. -/
theorem measurable_bootSample {n : ℕ} :
    Measurable fun p : (Fin n → Bool × ℝ) × (Fin n → Fin n) => fun j => p.1 (p.2 j) := by
  refine measurable_pi_iff.mpr fun j => ?_
  exact measurable_from_prod_countable_left fun w => measurable_pi_apply (w j)

/-- **Exact maximizers of `M̂ₙ` over `[a, b]` can be chosen measurably in the sample.** -/
theorem exists_measurable_isMaxOn_sampleMean_ermCrit {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ g : (Fin n → Bool × ℝ) → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc a b) ∧
      ∀ x, ∀ θ ∈ Icc a b, sampleMean (fun z θ => ermCrit θ z) x θ ≤
        sampleMean (fun z θ => ermCrit θ z) x (g x) := by
  have hstep : ∀ x : Fin n → Bool × ℝ, ∀ θ θ', (∀ i, (x i).2 < θ ↔ (x i).2 < θ') →
      sampleMean (fun z θ => ermCrit θ z) x θ - (fun _ : ℝ => (0 : ℝ)) θ =
        sampleMean (fun z θ => ermCrit θ z) x θ' - (fun _ : ℝ => (0 : ℝ)) θ' :=
    fun x θ θ' h => by rw [sampleMean_ermCrit_eq_of_iff h]
  have hcm : ∀ k, Measurable fun x : Fin n → Bool × ℝ => ermCand a b (fun i => (x i).2) k :=
    fun k => measurable_ermCand a b (measurable_snd_comp_pi measurable_id) k
  refine exists_measurable_isMaxOn_of_approx
    (f := fun x θ => sampleMean (fun z θ => ermCrit θ z) x θ)
    (c := fun k x => ermCand a b (fun i => (x i).2) k) hcm
    (fun k x => ermCand_mem hab _ k)
    (fun k => measurable_sampleMean_ermCrit_comp (hcm k) measurable_id)
    (fun x θ hθ τ hτ => exists_ermCand_ge (fun i => (x i).2) (hstep x) continuous_const hθ hτ)
    (fun x => ?_)
  obtain ⟨θs, hθs, hmax⟩ := exists_isMaxOn_sampleMean_ermCrit (nonempty_Icc.2 hab) n x
  obtain ⟨k, hk, -⟩ := exists_ermCand_sub_eq (a := a) (b := b) (fun i => (x i).2) (hstep x)
    continuous_const hθs one_pos
  refine ⟨k, fun j => ?_⟩
  have h1 := hmax _ (ermCand_mem hab (fun i => (x i).2) j)
  simp only [sub_zero] at hk
  change sampleMean _ x _ ≤ sampleMean _ x _
  rw [← hk]
  exact h1

/-- A measurable exact maximizer `θ̂ₙ` of `M̂ₙ(θ) = n⁻¹∑ᵢ m_ERM(zᵢ, θ)` over `[a, b]`. -/
noncomputable def ermSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) : (Fin n → Bool × ℝ) → ℝ :=
  Classical.choose (exists_measurable_isMaxOn_sampleMean_ermCrit hab n)

theorem measurable_ermSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Measurable (ermSampleMax hab n) :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_ermCrit hab n)).1

theorem ermSampleMax_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : Fin n → Bool × ℝ) :
    ermSampleMax hab n x ∈ Icc a b :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_ermCrit hab n)).2.1 x

theorem sampleMean_le_ermSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : Fin n → Bool × ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    sampleMean (fun z θ => ermCrit θ z) x θ ≤
      sampleMean (fun z θ => ermCrit θ z) x (ermSampleMax hab n x) :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_ermCrit hab n)).2.2 x θ hθ

/-- The reshaped bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½H̃ₙ(θ − θ̂ₙ)²` for the data
`x`, the resampling `w` (`p = (x, w)`), an estimator `θ̂ₙ = θh(x)` and the numerical derivative
estimator `H̃ₙ` with step `ε`. -/
noncomputable def ermBootCrit {n : ℕ} (θh : (Fin n → Bool × ℝ) → ℝ) (ε : ℝ)
    (p : (Fin n → Bool × ℝ) × (Fin n → Fin n)) (θ : ℝ) : ℝ :=
  reshape (sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)))
    (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1)
    (ndHessianBilin (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1) ε) θ

theorem quadDrift_ndHessianBilin (M : ℝ → ℝ) (θh θh' ε θ : ℝ) :
    quadDrift θh (ndHessianBilin M θh' ε) θ =
      -(1 / 2) * (ndHessian M θh' ε * ((θ - θh) * (θ - θh))) := by
  rw [quadDrift, ndHessianBilin, smul_clmMul_apply]

/-- **Near maximizers of the reshaped bootstrap criterion over `[a, b]` can be chosen
measurably** in the data and the resampling, for every tolerance `tol > 0`. -/
theorem exists_measurable_near_max_ermBootCrit {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {θh : (Fin n → Bool × ℝ) → ℝ} (hθh : Measurable θh) (hθhΘ : ∀ x, θh x ∈ Icc a b) (ε : ℝ)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ g : (Fin n → Bool × ℝ) × (Fin n → Fin n) → ℝ, Measurable g ∧ (∀ p, g p ∈ Icc a b) ∧
      ∀ p, ∀ θ ∈ Icc a b, ermBootCrit θh ε p θ ≤ ermBootCrit θh ε p (g p) + tol := by
  have hθ1 : Measurable fun p : (Fin n → Bool × ℝ) × (Fin n → Fin n) => θh p.1 :=
    hθh.comp measurable_fst
  have hHt : Measurable fun p : (Fin n → Bool × ℝ) × (Fin n → Fin n) =>
      ndHessian (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1) ε := by
    unfold ndHessian
    have h1 := measurable_sampleMean_ermCrit_comp (hθ1.add_const (2 * ε)) measurable_fst
    have h0 := measurable_sampleMean_ermCrit_comp hθ1 measurable_fst
    have h2 := measurable_sampleMean_ermCrit_comp (hθ1.sub_const (2 * ε)) measurable_fst
    exact ((h1.sub (h0.const_mul 2)).add h2).neg.div_const _
  have hcm : ∀ k, Measurable fun p : (Fin n → Bool × ℝ) × (Fin n → Fin n) =>
      ermCand a b (fun i => (p.1 i).2) k :=
    fun k => measurable_ermCand a b (measurable_snd_comp_pi measurable_fst) k
  refine exists_measurable_near_max_of_approx (f := ermBootCrit θh ε)
    (c := fun k p => ermCand a b (fun i => (p.1 i).2) k) hcm (fun k p => ermCand_mem hab _ k)
    (fun k => ?_) (fun p θ hθ τ hτ => ?_) (fun p => ?_) htol
  · simp only [ermBootCrit, reshape, quadDrift_ndHessianBilin]
    exact ((measurable_sampleMean_ermCrit_comp (hcm k) measurable_bootSample).sub
      (measurable_sampleMean_ermCrit_comp (hcm k) measurable_fst)).add
      (measurable_const.mul (hHt.mul (((hcm k).sub hθ1).mul ((hcm k).sub hθ1))))
  · refine exists_ermCand_ge (fun i => (p.1 i).2) (f := ermBootCrit θh ε p)
      (g := fun θ => quadDrift (θh p.1)
        (ndHessianBilin (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1) ε) θ)
      (fun θ θ' h => ?_) ?_ hθ hτ
    · simp only [ermBootCrit, reshape]
      rw [sampleMean_ermCrit_eq_of_iff (x := fun j => p.1 (p.2 j)) (fun j => h (p.2 j)),
        sampleMean_ermCrit_eq_of_iff (x := p.1) h]
      ring
    · simp only [quadDrift_ndHessianBilin]
      fun_prop
  · refine ⟨2 + 1 / 2 * |ndHessian (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1) ε| *
      (b - a) ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    set c := ermCand a b (fun i => (p.1 i).2) k
    set h := ndHessian (sampleMean (fun z θ => ermCrit θ z) p.1) (θh p.1) ε
    have hc := ermCand_mem hab (fun i => (p.1 i).2) k
    have hθ := hθhΘ p.1
    have hu : (c - θh p.1) * (c - θh p.1) ≤ (b - a) ^ 2 := by
      have h1 : |c - θh p.1| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hθ.1, hθ.2]
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hq : -(1 / 2) * (h * ((c - θh p.1) * (c - θh p.1))) ≤ 1 / 2 * |h| * (b - a) ^ 2 := by
      have h0 : 0 ≤ (c - θh p.1) * (c - θh p.1) := mul_self_nonneg _
      nlinarith [neg_abs_le h, abs_nonneg h]
    have h1 := abs_sampleMean_ermCrit_le_one (fun j => p.1 (p.2 j)) c
    have h2 := abs_sampleMean_ermCrit_le_one p.1 c
    rw [abs_le] at h1 h2
    simp only [ermBootCrit, reshape, quadDrift_ndHessianBilin]
    linarith

/-- The tolerance `1/((n + 1)(n^{2/3} + 1)) = o(rₙ⁻²)` of `ermBootMax`. -/
noncomputable def ermBootTol (n : ℕ) : ℝ := 1 / ((n + 1) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 + 1))

theorem ermBootTol_pos (n : ℕ) : 0 < ermBootTol n := by
  unfold ermBootTol; positivity

theorem eventually_ermBootTol_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ermBootTol n ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε),
    eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hR : 0 < ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
  have hεn : 1 ≤ ε * (n + 1) := by
    rw [div_le_iff₀ hε] at hn; nlinarith
  unfold ermBootTol
  rw [div_le_div_iff₀ (by positivity) hR]
  nlinarith

/-- A measurable near maximizer `θ̃*ₙ` (within `tol`) of the reshaped bootstrap criterion over
`[a, b]`, with `θ̂ₙ = ermSampleMax` and the numerical derivative estimator with step `ε`. -/
noncomputable def ermBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol) :
    (Fin n → Bool × ℝ) × (Fin n → Fin n) → ℝ :=
  Classical.choose (exists_measurable_near_max_ermBootCrit hab (measurable_ermSampleMax hab n)
    (ermSampleMax_mem hab n) ε htol)

theorem measurable_ermBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol) :
    Measurable (ermBootMax hab n ε tol htol) :=
  (Classical.choose_spec (exists_measurable_near_max_ermBootCrit hab
    (measurable_ermSampleMax hab n) (ermSampleMax_mem hab n) ε htol)).1

theorem ermBootMax_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol)
    (p : (Fin n → Bool × ℝ) × (Fin n → Fin n)) : ermBootMax hab n ε tol htol p ∈ Icc a b :=
  (Classical.choose_spec (exists_measurable_near_max_ermBootCrit hab
    (measurable_ermSampleMax hab n) (ermSampleMax_mem hab n) ε htol)).2.1 p

theorem ermBootCrit_le_ermBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol)
    (p : (Fin n → Bool × ℝ) × (Fin n → Fin n)) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    ermBootCrit (ermSampleMax hab n) ε p θ ≤
      ermBootCrit (ermSampleMax hab n) ε p (ermBootMax hab n ε tol htol p) + tol :=
  (Classical.choose_spec (exists_measurable_near_max_ermBootCrit hab
    (measurable_ermSampleMax hab n) (ermSampleMax_mem hab n) ε htol)).2.2 p θ hθ

end Estimators

/-! ### The concrete model -/

section Example

/-- The canonical i.i.d. sequence: under `P^∞` the first `n` coordinates have law `Pⁿ`, so the
data hypothesis `hlawn` of `condWeakConvOuterProb_ermExample_bootstrap_argmax` holds on
`(ℕ → 𝒳, P^∞)` with `Xᵢ(ω) = ωᵢ`. -/
theorem Measure.map_infinitePi_fin_eq_pi {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun ω (i : Fin n) => ω i) =
      Measure.pi fun _ => P := by
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) Fin.val_injective

/-- **Display (10) for the concrete model `ermExample`** (`x ~ Uniform[0, 1]`,
`P(y = 1 | x) = x`; `Θ = [0, 1]`, `θ₀ = 1/2`, `f(θ₀) = 1`, `H₀ = 2`): with the measurable exact
maximizer `θ̂ₙ = ermSampleMax`, the numerical derivative estimator with `εₙ = n^{−1/4}`, and the
measurable near maximizer `θ̃*ₙ = ermBootMax` (tolerance `ermBootTol n = o(n^{−2/3})`),
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − s²}` conditionally on the data, `G₀` a standard
two-sided Brownian motion. This is the bootstrap counterpart of `weakConv_ermExample_argmax`.

All primitive, tuning and estimator hypotheses of `condWeakConvOuterProb_ermBootstrap_argmax`
are discharged; the remaining hypotheses are the data model (`hX`, `hlawn`; they hold on
`(ℕ → Bool × ℝ, ermExample^∞)` by `Measure.map_infinitePi_fin_eq_pi`) and the literature
hypotheses: Pollard (1989, Theorem 4.2) for the sample (`hmax0`, `hmax`) and for the bootstrap
sample (`hmax0b`, `hmaxb`), and the properties of the limit process (a two-sided Brownian motion
with continuous paths and an a.s. unique maximizer of `G₀(s) − s²`, Kim and Pollard (1990),
Lemma 2.6). `condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard`
(`EmpiricalProcess.Literature.CubeRootExamplesBootstrapBM`) discharges the data model and the
limit process, leaving only Pollard's maximal inequality;
`condWeakConvOuterProb_ermExample_bootstrap_argmax_unconditional`
(`EmpiricalProcess.Literature.CubeRootPollard`) also proves that, leaving no hypotheses. -/
theorem condWeakConvOuterProb_ermExample_bootstrap_argmax {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool × ℝ}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => ermExample)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K0 C K0b Cb : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => ermExample)
      (fun x => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂ermExample|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => ermExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂ermExample)
        (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n)))
    (hmax0b : ∀ᶠ n in atTop,
      outerLIntegral ((Measure.pi fun _ : Fin n => ermExample).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal
          |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ|) ≤
        ENNReal.ofReal (K0b * Real.sqrt (1 / n)))
    (hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral ((Measure.pi fun _ : Fin n => ermExample).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n)))
    {G0 : Ω' → ℝ → ℝ} {G0K : ∀ K : Set ℝ, Ω' → LInf K}
    (hG0K : ∀ K : Set ℝ, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set ℝ, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => min (c j : ℝ) (c l) - min (c j : ℝ) 0 - min 0 (c l : ℝ)))
    {sl : Ω' → ℝ} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s - s ^ 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => (n : ℝ) ^ (1 / 3 : ℝ) •
        (ermBootMax zero_le_one n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n) (ermBootTol_pos n)
          ((fun i => X i ω), w) - ermSampleMax zero_le_one n fun i => X i ω))
      atTop (P'.map sl) := by
  obtain ⟨hF, hFd, hfc, hDd, hdd, hd'c, hη, hd'0, hint, hΘ, huniq⟩ := ermExample_conditions
  have hXn : ∀ n, Measurable fun ω (i : Fin n) => X i ω := fun n =>
    measurable_pi_iff.mpr fun (i : Fin n) => hX i
  -- the tuning sequence `εₙ = n^{−1/4}`
  have hεpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have hε0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop
      atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add (Nat.cast_pos.2 hn)]
    norm_num
  refine condWeakConvOuterProb_ermBootstrap_argmax ermExample hX hlawn hΘ hη hint hF hFd hfc
    hDd hdd hd'c hd'0 huniq hmax0 hmax hmax0b hmaxb hG0K hG0Km hG0Ktight
    (fun K hK k c => by simpa using hG0Kmarg K hK k c)
    (θhat := fun n ω => ermSampleMax zero_le_one n fun i => X i ω)
    (fun n => (measurable_ermSampleMax zero_le_one n).comp (hXn n))
    (fun n ω => ermSampleMax_mem zero_le_one n _) (fun ε hε => ?_) hεpos hε0 hrε
    (θt := fun n ω w => ermBootMax zero_le_one n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n)
      (ermBootTol_pos n) ((fun i => X i ω), w))
    (fun n => (measurable_ermBootMax zero_le_one n _ _ _).comp
      (((hXn n).comp measurable_fst).prodMk measurable_snd))
    (fun n ω w => ermBootMax_mem zero_le_one n _ _ _ _) (fun ε hε => ?_) hslm ?_
  · -- `θ̂ₙ` is an exact maximizer
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine Eq.trans ?_ (measure_empty (μ := μ))
    apply congrArg (fun s => (μ) s)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro θ hθ
    have h := sampleMean_le_ermSampleMax zero_le_one n (fun i => X i ω) hθ
    have : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := div_nonneg hε.le (sq_nonneg _)
    exact h.trans (le_add_of_nonneg_right this)
  · -- `θ̃*ₙ` is a near maximizer within `ermBootTol n = o(rₙ⁻²)`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p hp => ?_) (measure_empty (μ := μ.prod (efronMeasure n)))
    obtain ⟨θ, hθ, hlt⟩ := hp
    have h := ermBootCrit_le_ermBootMax zero_le_one n ((n : ℝ) ^ (-(1 / 4 : ℝ)))
      (ermBootTol n) (ermBootTol_pos n) ((fun i => X i p.1), p.2) hθ
    exact absurd hlt (not_lt.2 (h.trans (add_le_add le_rfl hn)))
  · filter_upwards [hpath] with ω h
    have e : ∀ s : ℝ, G0 ω s + -2 * s ^ 2 / 2 = G0 ω s - s ^ 2 := fun s => by ring
    simpa only [e] using h

end Example


end CubeRoot

end EmpiricalProcess
