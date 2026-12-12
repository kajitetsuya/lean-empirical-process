/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegral
import EmpiricalProcess.Statistics.CompositionMap

/-!
# Analytic complements to the delta-method examples (van der Vaart and Wellner (2023), §3.10.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.3 "Composition" (Lemma 3.10.26, p. 533) and §3.10.5.5 "The Product Integral" (p. 538).
The product integral `φ(A) = prodInt A` is the unique bounded regulated solution of the Volterra
equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)` (`Statistics/ProductIntegral.lean`); the
composition map is `compMapLInf` (`Statistics/CompositionMap.lean`).

## Main declarations

* **Product limit** (p. 538, `φ(A)(t) = lim ∏ (1 + A(tᵢ) − A(tᵢ₋₁))` over partitions):
  `partitionProd D τ n = ∏_{i<n} (1 + D(τ_{i+1}) − D(τ_i))`.
  - `abs_prodInt_sub_mul_partitionProd_le` (explicit error bound): for a chain
    `τ_0 ≤ … ≤ τ_n` of mesh at most `δ`,
    `|φ(A)(τ_n) − φ(A)(τ_0) ∏ (1 + A(τ_{i+1}+) − A(τ_i+))| ≤
    exp(ν(τ_0, τ_n]) ‖φ(A)‖ ∫_{(τ_0, τ_n]} ν(s − δ, s) dν(s)`, `ν = |dA|`.
  - `exists_integral_measureReal_Ioo_sub_le`: `∫ ν(s − δ, s) dν(s) → 0` as `δ ↓ 0` for every
    finite measure `ν` (atoms included).
  - `exists_abs_prodInt_sub_mul_partitionProd_le` (relative form, any starting point),
    `exists_abs_prodInt_sub_partitionProd_le` (the starting point tends to `−∞`) and
    `exists_abs_prodInt_sub_partitionProd_le_of_rightCts` (right-continuous `A`, increments of
    `A` itself): the partition products converge to `φ(A)` as the mesh tends to zero, uniformly
    in the endpoint and in the number of points.
  - Tools: `prodInt_sub_eq_stieltjesInt_Ioc`, `abs_prodInt_sub_le`, `abs_prodInt_sub_one_le`,
    `abs_leftLim_prodInt_sub_le` (the bound `|φ(A)(s−) − φ(A)(a)| ≤ ‖φ(A)‖ ν(a, s)`, open at
    `s`), `abs_rightLim_sub_le`, `abs_prodInt_sub_mul_le` (one step), `abs_partitionProd_le`,
    `partitionProd_zero`, `partitionProd_succ`, `partition_zero_le`, `abs_one_add_le_exp_abs`,
    `measurable_measureReal_Ioo_sub`, `integrable_measureReal_Ioo_sub`,
    `exists_measureReal_Iic_le`.
* **Lemma 3.10.26 for `C¹` maps** (p. 533): `hasFDerivWithinAt_compMapLInf_of_isOpen`,
  `hasFDerivAt_compMapLInf_of_isOpen`, `hadamardDiff_compMapLInf_of_isOpen`: `B ↦ g ∘ B` is
  Fréchet (hence Hadamard) differentiable at `A` with derivative `α ↦ g'(A) α`, for `S` open,
  `g` differentiable on `S` with `g'` continuous on `S`, and `closure (range A) ⊆ S`.
  Example on a non-connected `S`: `hadamardDiff_logMapLInf` (`g = log |·|` on `ℝ ∖ {0}` at
  `|A| ≥ δ > 0`).

## Proof of the product limit

On a cell `(a, b]`, `φ(A)(b) = φ(A)(a)(1 + A(b+) − A(a+)) + r` with
`r = ∫_{(a, b]} (φ(A)(s−) − φ(A)(a)) dA(s)`, and `|φ(A)(s−) − φ(A)(a)| ≤ ‖φ(A)‖ ν(a, s)`. The
errors `e_k = φ(A)(τ_k) − φ(A)(τ_0) ∏_{i<k} (1 + ΔA_i)` satisfy `e_{k+1} = (1 + ΔA_k) e_k + r_k`
with `|1 + ΔA_k| ≤ exp ν(τ_k, τ_{k+1}]`, which gives the error bound. The window `(a, s)` is
open at `s`, so a jump of `A` at `s` does not enter it, and `ν(s − δ, s) → 0` for every `s`.

## Deviations and generality

* `A` is any function of bounded variation on `ℝ`: no cadlag assumption and no normalization
  `A(0) = 0`. Since the Stieltjes measure of `A` is that of its right-continuous version, the
  general statements use the increments of `A(·+)` (`rightLim`); for right-continuous `A` these
  are the book's increments `A(tᵢ) − A(tᵢ₋₁)`. The book's partitions of `(0, t]` correspond, in
  the library's encoding of `D[0, b]` by constant extension (`A` cadlag), to chains starting at
  `0`, where `φ(A)(0) = 1`; the relative form `exists_abs_prodInt_sub_mul_partitionProd_le`
  covers them.
* The book states the limit along partitions with mesh tending to zero; here the convergence is
  uniform over all chains of small mesh, all endpoints and all numbers of points, with an
  explicit error bound in terms of the window integral `∫ ν(s − δ, s) dν(s)`. Repeated points
  (`τ_i = τ_{i+1}`) are allowed.
* The open-set form of Lemma 3.10.26 does not generalize the book's statement; the two are
  incomparable. The book (p. 533) assumes `g'` bounded and uniformly continuous on an interval
  `(a, b)` and needs only `a < A < b` pointwise, so `inf A = a` is allowed. The open-set form
  assumes only continuity of `g'` on an open `S`, but needs `closure (range A) ⊆ S`. When `S` is
  an interval, the compact closure of the range lies in a smaller closed interval inside `S` on
  which `g'` is bounded and uniformly continuous, so the book's lemma already applies there; the
  open-set form gains only for `S` that is not connected (for instance `S = ℝ ∖ {0}` with `A`
  taking values of both signs, `hadamardDiff_logMapLInf`). The book's statement is
  `hadamardDiff_compMapLInf_of_ordConnected` in `Statistics/CompositionMap.lean` (`S`
  order-connected, `g'` uniformly continuous on `S`, `A(x) ∈ S`). Both forms are corollaries of
  `hasFDerivWithinAt_compMapLInf` there, which assumes only `A(x) ∈ S`, segments of length at
  most `ρ` from the values of `A` inside `S`, and uniform continuity of `g'` on the part of `S`
  within `ρ` of the range of `A`.
* Under `closure (range A) ⊆ S` with `S` open, the domain `{B : B(x) ∈ S ∀ x}` is a sup-norm
  neighbourhood of `A`, so the derivative is a full Fréchet derivative
  (`hasFDerivAt_compMapLInf_of_isOpen`).
* Open strengthening, not stated in the book and not proved here: Lemma 3.10.26 when `g'` is
  only bounded (not continuous) near the range of `A`, and necessity statements (whether
  differentiability of `B ↦ g ∘ B` at `A` forces uniform continuity of `g'` on the range).

## Not formalized

* A product-limit representation of the two-parameter product integral `φ(A)(s, t]` itself.
  The relative product limit `exists_abs_prodInt_sub_mul_partitionProd_le` is the one-parameter
  counterpart of `φ(A)(t) = φ(A)(s) φ(A)(s, t]` (`prodInt_eq_mul_prodIntFrom`).
  (Formalized elsewhere: `φ(A)(s, t]`, Problems 3.10.5–3.10.8 and Problem 3.10.10 are in
  `Statistics/ProductIntegralTwoParam.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function

section PartitionProduct

/-- The finite product `∏_{i < n} (1 + D(τ_{i+1}) − D(τ_i))` along the points
`τ_0, τ_1, …, τ_n`. -/
noncomputable def partitionProd (D : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + (D (τ (i + 1)) - D (τ i)))

theorem partitionProd_zero (D : ℝ → ℝ) (τ : ℕ → ℝ) : partitionProd D τ 0 = 1 := by
  simp [partitionProd]

theorem partitionProd_succ (D : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    partitionProd D τ (n + 1) = partitionProd D τ n * (1 + (D (τ (n + 1)) - D (τ n))) :=
  Finset.prod_range_succ _ _

/-- The first point of a nondecreasing chain `τ_0 ≤ τ_1 ≤ … ≤ τ_n` is below every point. -/
theorem partition_zero_le {τ : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, τ i ≤ τ (i + 1)) :
    ∀ k ≤ n, τ 0 ≤ τ k := by
  intro k
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih => exact fun hk => (ih (by omega)).trans (h k (by omega))

/-- `|1 + c| ≤ exp |c|`. -/
theorem abs_one_add_le_exp_abs (c : ℝ) : |1 + c| ≤ Real.exp |c| := by
  have h1 := abs_add_le (1 : ℝ) c
  have h2 := Real.add_one_le_exp |c|
  rw [abs_one] at h1
  linarith

/-- `s ↦ ν(s − δ, s)` is measurable for a finite measure `ν` and `δ > 0` (a difference of two
nondecreasing functions). -/
theorem measurable_measureReal_Ioo_sub (ν : Measure ℝ) [IsFiniteMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) : Measurable fun s => ν.real (Ioo (s - δ) s) := by
  have e : (fun s => ν.real (Ioo (s - δ) s)) =
      fun s => ν.real (Iio s) - ν.real (Iic (s - δ)) := by
    funext s
    have hs : Ioo (s - δ) s = Iio s \ Iic (s - δ) := by
      ext x; simp only [mem_Ioo, Set.mem_sdiff, mem_Iio, mem_Iic, not_le]; tauto
    rw [hs, measureReal_sdiff (Iic_subset_Iio.2 (by linarith)) measurableSet_Iic]
  rw [e]
  have m1 : Monotone fun s => ν.real (Iio s) := fun a b hab =>
    measureReal_mono (Iio_subset_Iio hab)
  have m2 : Monotone fun s => ν.real (Iic (s - δ)) := fun a b hab =>
    measureReal_mono (Iic_subset_Iic.2 (by linarith))
  exact m1.measurable.sub m2.measurable

theorem integrable_measureReal_Ioo_sub (ν : Measure ℝ) [IsFiniteMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) : Integrable (fun s => ν.real (Ioo (s - δ) s)) ν := by
  refine Integrable.of_bound (measurable_measureReal_Ioo_sub ν hδ).aestronglyMeasurable
    (ν.real univ) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- **The window integral vanishes in the limit**: for a finite measure `ν` on `ℝ`,
`∫ ν(s − δ, s) dν(s) → 0` as `δ ↓ 0` (the open windows `(s − δ, s)` decrease to `∅`; dominated
convergence). Atoms of `ν` do not contribute, because the windows are open on the right. -/
theorem exists_integral_measureReal_Ioo_sub_le (ν : Measure ℝ) [IsFiniteMeasure ν] {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∫ s, ν.real (Ioo (s - δ) s) ∂ν ≤ ε := by
  set F : ℕ → ℝ → ℝ := fun k s => ν.real (Ioo (s - 1 / ((k : ℝ) + 1)) s) with hF
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hlim : ∀ s, Tendsto (fun k => F k s) atTop (𝓝 0) := by
    intro s
    have hanti : Antitone fun k : ℕ => Ioo (s - 1 / ((k : ℝ) + 1)) s := by
      intro k l hkl
      refine Ioo_subset_Ioo_left (sub_le_sub_left ?_ s)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hI : (⋂ k : ℕ, Ioo (s - 1 / ((k : ℝ) + 1)) s) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      rw [mem_iInter] at hx
      have h0 : x < s := (hx 0).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
      have := (hx k).1
      linarith
    have h := tendsto_measure_iInter_atTop (μ := ν)
      (fun _ => measurableSet_Ioo.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [hF, measureReal_def, Function.comp_def] using h'
  have hT : Tendsto (fun k => ∫ s, F k s ∂ν) atTop (𝓝 (∫ _s, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ν.real univ)
      (fun k => (measurable_measureReal_Ioo_sub ν (hpos k)).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall hlim)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  rw [integral_zero] at hT
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hT).2 ε hε).exists
  exact ⟨_, hpos k, hk.le⟩

variable {A : LInf ℝ}

/-- Increments of the product integral: `φ(A)(b) − φ(A)(a) = ∫_{(a, b]} φ(A)(s−) dA(s)`. -/
theorem prodInt_sub_eq_stieltjesInt_Ioc (hA : BoundedVariationOn (⇑A) univ) {a b : ℝ}
    (hab : a ≤ b) :
    prodInt A b - prodInt A a = stieltjesInt (Ioc a b) (leftLim ⇑(prodInt A)) A := by
  have hm := measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA)
  have hc := abs_leftLim_le (abs_apply_le_norm (prodInt A))
  rw [prodInt_apply hA b, prodInt_apply hA a, ← Iic_union_Ioc_eq_Iic hab,
    stieltjesInt_union (Iic_disjoint_Ioc le_rfl) measurableSet_Iic measurableSet_Ioc hm hc]
  ring

/-- `|φ(A)(b) − φ(A)(a)| ≤ ‖φ(A)‖ |dA|(a, b]`. -/
theorem abs_prodInt_sub_le (hA : BoundedVariationOn (⇑A) univ) {a b : ℝ} (hab : a ≤ b) :
    |prodInt A b - prodInt A a| ≤
      ‖prodInt A‖ * hA.vectorMeasure.variation.real (Ioc a b) := by
  rw [prodInt_sub_eq_stieltjesInt_Ioc hA hab]
  exact abs_stieltjesInt_le_measureReal _ hA (abs_leftLim_le (abs_apply_le_norm (prodInt A)))

/-- `|φ(A)(t) − 1| ≤ ‖φ(A)‖ |dA|(−∞, t]`. -/
theorem abs_prodInt_sub_one_le (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    |prodInt A t - 1| ≤ ‖prodInt A‖ * hA.vectorMeasure.variation.real (Iic t) := by
  rw [prodInt_apply hA t, add_sub_cancel_left]
  exact abs_stieltjesInt_le_measureReal _ hA (abs_leftLim_le (abs_apply_le_norm (prodInt A)))

/-- `|φ(A)(s−) − φ(A)(a)| ≤ ‖φ(A)‖ |dA|(a, s)` for `a < s`: the open interval excludes the
jump of `A` at `s`. -/
theorem abs_leftLim_prodInt_sub_le (hA : BoundedVariationOn (⇑A) univ) {a s : ℝ}
    (has : a < s) :
    |leftLim ⇑(prodInt A) s - prodInt A a| ≤
      ‖prodInt A‖ * hA.vectorMeasure.variation.real (Ioo a s) := by
  have := isFiniteMeasure_variation hA
  have ht : Tendsto (⇑(prodInt A)) (𝓝[<] s) (𝓝 (leftLim ⇑(prodInt A) s)) :=
    tendsto_leftLim_of_tendsto ((mem_regLInf.1 (prodInt_mem_regLInf hA)).left s)
  refine le_of_tendsto (ht.sub_const (prodInt A a)).abs ?_
  filter_upwards [Ioo_mem_nhdsLT has] with u hu
  exact (abs_prodInt_sub_le hA hu.1.le).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (Ioc_subset_Ioo_right hu.2)) (norm_nonneg _))

/-- `|A(b+) − A(a+)| ≤ |dA|(a, b]`. -/
theorem abs_rightLim_sub_le (hA : BoundedVariationOn (⇑A) univ) {a b : ℝ} (hab : a ≤ b) :
    |rightLim ⇑A b - rightLim ⇑A a| ≤ hA.vectorMeasure.variation.real (Ioc a b) := by
  have := isFiniteMeasure_variation hA
  rw [← hA.vectorMeasure_Ioc hab, ← Real.norm_eq_abs]
  exact VectorMeasure.norm_measure_le_variation

/-- **One step of the product-limit approximation**: for `a ≤ b` with `b − a ≤ δ`,
`|φ(A)(b) − φ(A)(a) (1 + A(b+) − A(a+))| ≤ ‖φ(A)‖ ∫_{(a, b]} ν(s − δ, s) dν(s)`, `ν = |dA|`. -/
theorem abs_prodInt_sub_mul_le (hA : BoundedVariationOn (⇑A) univ) {a b δ : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hbδ : b - a ≤ δ) :
    |prodInt A b - prodInt A a * (1 + (rightLim ⇑A b - rightLim ⇑A a))| ≤
      ‖prodInt A‖ * ∫ s in Ioc a b, hA.vectorMeasure.variation.real (Ioo (s - δ) s)
        ∂hA.vectorMeasure.variation := by
  have := isFiniteMeasure_variation hA
  set ν := hA.vectorMeasure.variation with hν
  set Y := prodInt A with hY
  set f := leftLim ⇑Y with hf
  have hm : Measurable f := measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA)
  have hc : ∀ x, |f x| ≤ ‖Y‖ := abs_leftLim_le (abs_apply_le_norm Y)
  have hconst : stieltjesInt (Ioc a b) (fun _ => Y a) A =
      Y a * (rightLim ⇑A b - rightLim ⇑A a) := by
    rw [stieltjesInt_of_bv hA, VectorMeasure.setIntegral_const, hA.vectorMeasure_Ioc hab]
    simp [smul_eq_mul, mul_comm]
  have hsplit : Y b - Y a * (1 + (rightLim ⇑A b - rightLim ⇑A a)) =
      stieltjesInt (Ioc a b) (f - fun _ => Y a) A := by
    rw [stieltjesInt_sub measurableSet_Ioc hm measurable_const hc (fun _ => le_refl |Y a|),
      hconst, ← prodInt_sub_eq_stieltjesInt_Ioc hA hab]
    ring
  rw [hsplit]
  refine (abs_stieltjesInt_le_setIntegral measurableSet_Ioc hA).trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
  · refine Integrable.integrableOn (Integrable.of_bound
      (continuous_abs.measurable.comp (hm.sub measurable_const)).aestronglyMeasurable
      (‖Y‖ + |Y a|) (Eventually.of_forall fun s => ?_))
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hc s) le_rfl)
  · exact ((integrable_measureReal_Ioo_sub ν hδ).const_mul _).integrableOn
  · intro s hs
    simp only [Pi.sub_apply]
    refine (abs_leftLim_prodInt_sub_le hA hs.1).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (Ioo_subset_Ioo_left (by linarith [hs.2]))) (norm_nonneg _))

/-- The partition product is bounded: `|∏_{i<n} (1 + A(τ_{i+1}+) − A(τ_i+))| ≤
exp |dA|(τ_0, τ_n]`. -/
theorem abs_partitionProd_le (hA : BoundedVariationOn (⇑A) univ) {τ : ℕ → ℝ} :
    ∀ n : ℕ, (∀ i < n, τ i ≤ τ (i + 1)) →
      |partitionProd (rightLim ⇑A) τ n| ≤
        Real.exp (hA.vectorMeasure.variation.real (Ioc (τ 0) (τ n))) := by
  have := isFiniteMeasure_variation hA
  set ν := hA.vectorMeasure.variation with hν
  intro n
  induction n with
  | zero => intro _; simp [partitionProd_zero]
  | succ n ih =>
    intro hmono
    have ih' := ih fun i hi => hmono i (by omega)
    have h0n : τ 0 ≤ τ n := partition_zero_le hmono n (by omega)
    have hn : τ n ≤ τ (n + 1) := hmono n (by omega)
    have hdisj : Disjoint (Ioc (τ 0) (τ n)) (Ioc (τ n) (τ (n + 1))) :=
      Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2)
    rw [partitionProd_succ, abs_mul, ← Ioc_union_Ioc_eq_Ioc h0n hn,
      measureReal_union hdisj measurableSet_Ioc, Real.exp_add]
    have hc := (abs_one_add_le_exp_abs _).trans
      (Real.exp_le_exp.2 (abs_rightLim_sub_le hA hn))
    exact mul_le_mul ih' hc (abs_nonneg _) (Real.exp_pos _).le

/-- **Product-limit error bound, relative form**: for a chain `τ_0 ≤ … ≤ τ_n` with mesh at
most `δ`, `|φ(A)(τ_n) − φ(A)(τ_0) ∏_{i<n} (1 + A(τ_{i+1}+) − A(τ_i+))|` is at most
`exp(ν(τ_0, τ_n]) ‖φ(A)‖ ∫_{(τ_0, τ_n]} ν(s − δ, s) dν(s)`, `ν = |dA|` (discrete Duhamel
recursion for the errors). -/
theorem abs_prodInt_sub_mul_partitionProd_le (hA : BoundedVariationOn (⇑A) univ) {δ : ℝ}
    (hδ : 0 < δ) {τ : ℕ → ℝ} :
    ∀ n : ℕ, (∀ i < n, τ i ≤ τ (i + 1)) → (∀ i < n, τ (i + 1) - τ i ≤ δ) →
      |prodInt A (τ n) - prodInt A (τ 0) * partitionProd (rightLim ⇑A) τ n| ≤
        Real.exp (hA.vectorMeasure.variation.real (Ioc (τ 0) (τ n))) *
          (‖prodInt A‖ * ∫ s in Ioc (τ 0) (τ n),
            hA.vectorMeasure.variation.real (Ioo (s - δ) s) ∂hA.vectorMeasure.variation) := by
  have := isFiniteMeasure_variation hA
  set ν := hA.vectorMeasure.variation with hν
  set Y := prodInt A with hY
  have hGi := integrable_measureReal_Ioo_sub ν hδ
  intro n
  induction n with
  | zero =>
    intro _ _
    simp only [partitionProd_zero, mul_one, sub_self, abs_zero]
    refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) ?_)
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ => measureReal_nonneg
  | succ n ih =>
    intro hmono hmesh
    have ih' := ih (fun i hi => hmono i (by omega)) (fun i hi => hmesh i (by omega))
    have h0n : τ 0 ≤ τ n := partition_zero_le hmono n (by omega)
    have hn : τ n ≤ τ (n + 1) := hmono n (by omega)
    have hstep := abs_prodInt_sub_mul_le hA hn hδ (hmesh n (by omega))
    have hdisj : Disjoint (Ioc (τ 0) (τ n)) (Ioc (τ n) (τ (n + 1))) :=
      Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2)
    set c := rightLim ⇑A (τ (n + 1)) - rightLim ⇑A (τ n) with hc
    have hc' : |1 + c| ≤ Real.exp (ν.real (Ioc (τ n) (τ (n + 1)))) :=
      (abs_one_add_le_exp_abs _).trans (Real.exp_le_exp.2 (abs_rightLim_sub_le hA hn))
    set m1 := ν.real (Ioc (τ 0) (τ n))
    set m2 := ν.real (Ioc (τ n) (τ (n + 1)))
    set I1 := ∫ s in Ioc (τ 0) (τ n), ν.real (Ioo (s - δ) s) ∂ν
    set I2 := ∫ s in Ioc (τ n) (τ (n + 1)), ν.real (Ioo (s - δ) s) ∂ν
    have hI2 : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => measureReal_nonneg
    have hm : ν.real (Ioc (τ 0) (τ (n + 1))) = m1 + m2 := by
      rw [← Ioc_union_Ioc_eq_Ioc h0n hn, measureReal_union hdisj measurableSet_Ioc]
    have hI : ∫ s in Ioc (τ 0) (τ (n + 1)), ν.real (Ioo (s - δ) s) ∂ν = I1 + I2 := by
      rw [← Ioc_union_Ioc_eq_Ioc h0n hn]
      exact setIntegral_union hdisj measurableSet_Ioc hGi.integrableOn hGi.integrableOn
    rw [hm, hI, partitionProd_succ, Real.exp_add]
    have e : Y (τ (n + 1)) - Y (τ 0) * (partitionProd (rightLim ⇑A) τ n * (1 + c)) =
        (Y (τ (n + 1)) - Y (τ n) * (1 + c)) +
          (1 + c) * (Y (τ n) - Y (τ 0) * partitionProd (rightLim ⇑A) τ n) := by ring
    rw [e]
    have h1 : 1 ≤ Real.exp m1 * Real.exp m2 := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (add_nonneg measureReal_nonneg measureReal_nonneg)
    have hYI2 : 0 ≤ ‖Y‖ * I2 := mul_nonneg (norm_nonneg _) hI2
    calc _ ≤ |Y (τ (n + 1)) - Y (τ n) * (1 + c)| +
          |1 + c| * |Y (τ n) - Y (τ 0) * partitionProd (rightLim ⇑A) τ n| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖Y‖ * I2 + Real.exp m2 * (Real.exp m1 * (‖Y‖ * I1)) :=
          add_le_add hstep (mul_le_mul hc' ih' (abs_nonneg _) (Real.exp_pos _).le)
      _ ≤ Real.exp m1 * Real.exp m2 * (‖Y‖ * I2) +
          Real.exp m1 * Real.exp m2 * (‖Y‖ * I1) := by
          refine add_le_add (le_mul_of_one_le_left hYI2 h1) (le_of_eq (by ring))
      _ = Real.exp m1 * Real.exp m2 * (‖Y‖ * (I1 + I2)) := by ring

/-- `|dA|(−∞, a]` is small for `a` far to the left. -/
theorem exists_measureReal_Iic_le (ν : Measure ℝ) [IsFiniteMeasure ν] {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, ν.real (Iic a) ≤ η := by
  have hanti : Antitone fun k : ℕ => Iic (-(k : ℝ)) := fun k l hkl =>
    Iic_subset_Iic.2 (neg_le_neg (by exact_mod_cast hkl))
  have hI : (⋂ k : ℕ, Iic (-(k : ℝ))) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rw [mem_iInter] at hx
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    have := hx k
    rw [mem_Iic] at this
    linarith
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun _ => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨k, hk⟩ := ((tendsto_order.1 h').2 η hη).exists
  exact ⟨-(k : ℝ), by simpa [measureReal_def] using hk.le⟩

/-- **The product integral as a limit of finite products over partitions** (van der Vaart and
Wellner (2023), §3.10.5.5, p. 538): for every `A` of bounded variation and `ε > 0` there are
`a ∈ ℝ` and `δ > 0` such that for every chain `τ_0 ≤ τ_1 ≤ … ≤ τ_n` with `τ_0 ≤ a` and mesh
`max (τ_{i+1} − τ_i) ≤ δ`,
`|φ(A)(τ_n) − ∏_{i<n} (1 + A(τ_{i+1}+) − A(τ_i+))| ≤ ε`. The bound is uniform in the endpoint
`τ_n` and in the number of points. -/
theorem exists_abs_prodInt_sub_partitionProd_le (hA : BoundedVariationOn (⇑A) univ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : ℝ, ∃ δ > 0, ∀ (n : ℕ) (τ : ℕ → ℝ), τ 0 ≤ a → (∀ i < n, τ i ≤ τ (i + 1)) →
      (∀ i < n, τ (i + 1) - τ i ≤ δ) →
        |prodInt A (τ n) - partitionProd (rightLim ⇑A) τ n| ≤ ε := by
  have := isFiniteMeasure_variation hA
  set ν := hA.vectorMeasure.variation with hν
  set Y := prodInt A with hY
  set V := ν.real univ with hV
  set K := Real.exp V * (‖Y‖ + 1) with hK
  have hK0 : 0 < K := mul_pos (Real.exp_pos _) (by positivity)
  set η := ε / (2 * K) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδε⟩ := exists_integral_measureReal_Ioo_sub_le ν hη0
  obtain ⟨a, ha⟩ := exists_measureReal_Iic_le ν hη0
  refine ⟨a, δ, hδ, fun n τ hτa hmono hmesh => ?_⟩
  have hGi := integrable_measureReal_Ioo_sub ν hδ
  have h0n : τ 0 ≤ τ n := partition_zero_le hmono n le_rfl
  have hexp : Real.exp (ν.real (Ioc (τ 0) (τ n))) ≤ Real.exp V :=
    Real.exp_le_exp.2 (measureReal_mono (subset_univ _))
  have hint : ∫ s in Ioc (τ 0) (τ n), ν.real (Ioo (s - δ) s) ∂ν ≤ η :=
    (setIntegral_le_integral hGi (Eventually.of_forall fun _ => measureReal_nonneg)).trans hδε
  have h1 := abs_prodInt_sub_mul_partitionProd_le hA hδ n hmono hmesh
  have h2 := abs_partitionProd_le hA n hmono
  have h3 : |Y (τ 0) - 1| ≤ ‖Y‖ * η :=
    (abs_prodInt_sub_one_le hA (τ 0)).trans (mul_le_mul_of_nonneg_left
      ((measureReal_mono (Iic_subset_Iic.2 hτa)).trans ha) (norm_nonneg _))
  set P := partitionProd (rightLim ⇑A) τ n
  have e : Y (τ n) - P = (Y (τ n) - Y (τ 0) * P) + (Y (τ 0) - 1) * P := by ring
  have hYn := norm_nonneg Y
  have hI0 : 0 ≤ ∫ s in Ioc (τ 0) (τ n), ν.real (Ioo (s - δ) s) ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => measureReal_nonneg
  rw [e]
  calc _ ≤ |Y (τ n) - Y (τ 0) * P| + |Y (τ 0) - 1| * |P| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ Real.exp V * (‖Y‖ * η) + ‖Y‖ * η * Real.exp V := by
        refine add_le_add (h1.trans (mul_le_mul hexp
          (mul_le_mul_of_nonneg_left hint hYn) (mul_nonneg hYn hI0) (Real.exp_pos _).le))
          (mul_le_mul h3 (h2.trans hexp) (abs_nonneg _) (mul_nonneg hYn hη0.le))
    _ = 2 * (Real.exp V * ‖Y‖) * η := by ring
    _ ≤ 2 * K * η := by
        gcongr
        rw [hK]
        nlinarith [Real.exp_pos V]
    _ = ε := by rw [hη]; field_simp

/-- **Product limit from a fixed starting point**: for every `ε > 0` there is `δ > 0` such that
`|φ(A)(τ_n) − φ(A)(τ_0) ∏_{i<n} (1 + A(τ_{i+1}+) − A(τ_i+))| ≤ ε` for every chain
`τ_0 ≤ … ≤ τ_n` of mesh at most `δ`, with no condition on `τ_0`. For `A` constant on
`(−∞, c]` and right-continuous (as for cadlag `A ∈ D[0, b]` encoded by constant extension, with
`c = 0`), `φ(A)(c) = 1` and this is the book's product limit over partitions of `(c, t]`. -/
theorem exists_abs_prodInt_sub_mul_partitionProd_le (hA : BoundedVariationOn (⇑A) univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (τ : ℕ → ℝ), (∀ i < n, τ i ≤ τ (i + 1)) →
      (∀ i < n, τ (i + 1) - τ i ≤ δ) →
        |prodInt A (τ n) - prodInt A (τ 0) * partitionProd (rightLim ⇑A) τ n| ≤ ε := by
  have := isFiniteMeasure_variation hA
  set ν := hA.vectorMeasure.variation with hν
  set K := Real.exp (ν.real univ) * (‖prodInt A‖ + 1) with hK
  have hK0 : 0 < K := mul_pos (Real.exp_pos _) (by positivity)
  obtain ⟨δ, hδ, hδε⟩ := exists_integral_measureReal_Ioo_sub_le ν (div_pos hε hK0)
  refine ⟨δ, hδ, fun n τ hmono hmesh => ?_⟩
  have hGi := integrable_measureReal_Ioo_sub ν hδ
  have hint := (setIntegral_le_integral (s := Ioc (τ 0) (τ n)) hGi
    (Eventually.of_forall fun _ => measureReal_nonneg)).trans hδε
  have hI0 : 0 ≤ ∫ s in Ioc (τ 0) (τ n), ν.real (Ioo (s - δ) s) ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => measureReal_nonneg
  have hexp : Real.exp (ν.real (Ioc (τ 0) (τ n))) ≤ Real.exp (ν.real univ) :=
    Real.exp_le_exp.2 (measureReal_mono (subset_univ _))
  have hYn := norm_nonneg (prodInt A)
  refine (abs_prodInt_sub_mul_partitionProd_le hA hδ n hmono hmesh).trans ?_
  calc _ ≤ Real.exp (ν.real univ) * ((‖prodInt A‖ + 1) * (ε / K)) :=
        mul_le_mul hexp (mul_le_mul (by linarith) hint hI0 (by positivity))
          (mul_nonneg hYn hI0) (Real.exp_pos _).le
    _ = ε := by rw [hK]; field_simp

/-- **Product limit for right-continuous integrators** (p. 538, the book's form
`φ(A)(t) = lim ∏ (1 + A(tᵢ) − A(tᵢ₋₁))`): if `A` is of bounded variation and right-continuous,
the partition products of the increments of `A` itself converge to `φ(A)`, uniformly in the
endpoint, as the mesh tends to zero and the first point tends to `−∞`. -/
theorem exists_abs_prodInt_sub_partitionProd_le_of_rightCts
    (hA : BoundedVariationOn (⇑A) univ) (hrc : ∀ x, ContinuousWithinAt (⇑A) (Ici x) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, ∃ δ > 0, ∀ (n : ℕ) (τ : ℕ → ℝ), τ 0 ≤ a → (∀ i < n, τ i ≤ τ (i + 1)) →
      (∀ i < n, τ (i + 1) - τ i ≤ δ) →
        |prodInt A (τ n) - partitionProd (⇑A) τ n| ≤ ε := by
  have h : rightLim (⇑A) = ⇑A := funext fun x => (hrc x).rightLim_eq
  simpa only [h] using exists_abs_prodInt_sub_partitionProd_le hA hε

end PartitionProduct

section CompositionC1

variable {X : Type*}

/-- **Lemma 3.10.26 for `C¹` maps on open sets** (van der Vaart and Wellner (2023), p. 533):
if `S ⊆ ℝ` is open, `g` is differentiable on `S` with derivative `g'` continuous on `S`, and the
closure of the range of `A ∈ ℓ^∞(X)` lies in `S`, then `B ↦ g ∘ B` is Fréchet differentiable at
`A` within `{B : B(x) ∈ S ∀ x}` with derivative `α ↦ g'(A) α`. Neither boundedness nor uniform
continuity of `g'` on `S` is assumed: both hold on a compact neighbourhood of the closure of the
range, which is all the proof uses. This does not generalize the book's statement (which allows
`inf A = a` on an interval `(a, b)`, `hadamardDiff_compMapLInf_of_ordConnected`); it gains only
for `S` that is not connected. -/
theorem hasFDerivWithinAt_compMapLInf_of_isOpen {g g' : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hd : ∀ y ∈ S, HasDerivAt g (g' y) y) (hc : ContinuousOn g' S) {A : LInf X}
    (hA : closure (range fun x => A x) ⊆ S) :
    HasFDerivWithinAt (compMapLInf g)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x)))
      {B | ∀ x, B x ∈ S} A := by
  set K := closure (range fun x => A x) with hKdef
  have hsub : (range fun x => A x) ⊆ Icc (-‖A‖) ‖A‖ := by
    rintro _ ⟨x, rfl⟩; exact abs_le.1 (abs_apply_le_norm A x)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_Icc (-‖A‖) ‖A‖ |>.subset (closure_minimal hsub isClosed_Icc))
  obtain ⟨r, hr, hrS⟩ := hK.exists_cthickening_subset_open hS hA
  have hball : ∀ x, ∀ y, |y - A x| ≤ r → y ∈ Metric.cthickening r K := fun x y hy =>
    Metric.mem_cthickening_of_dist_le y (A x) r K (subset_closure (mem_range_self x))
      (by rwa [Real.dist_eq])
  refine hasFDerivWithinAt_compMapLInf (fun x => hA (subset_closure (mem_range_self x))) hr
    (fun x y _ hy z hz => hrS (hball x z ((abs_sub_left_of_mem_uIcc hz).trans hy)))
    (fun y hy => (hd y hy).hasDerivWithinAt) ?_
  exact ((hK.cthickening (r := r)).uniformContinuousOn_of_continuous (hc.mono hrS)).mono
    fun y hy => hball _ y hy.2.choose_spec

/-- **Lemma 3.10.26 for `C¹` maps on open sets**, Hadamard form (tangentially to all of
`ℓ^∞(X)`); see `hasFDerivWithinAt_compMapLInf_of_isOpen`. -/
theorem hadamardDiff_compMapLInf_of_isOpen {g g' : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hd : ∀ y ∈ S, HasDerivAt g (g' y) y) (hc : ContinuousOn g' S) {A : LInf X}
    (hA : closure (range fun x => A x) ⊆ S) :
    HadamardDiff (compMapLInf g) {B | ∀ x, B x ∈ S} A univ
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x))) :=
  HasFDerivWithinAt.hadamardDiff (hasFDerivWithinAt_compMapLInf_of_isOpen hS hd hc hA) univ

/-- **Lemma 3.10.26 for `C¹` maps on open sets**, full Fréchet form: under
`closure (range A) ⊆ S` with `S` open, the domain `{B : B(x) ∈ S ∀ x}` is a sup-norm
neighbourhood of `A`, so `B ↦ g ∘ B` has Fréchet derivative `α ↦ g'(A) α` at `A`. -/
theorem hasFDerivAt_compMapLInf_of_isOpen {g g' : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hd : ∀ y ∈ S, HasDerivAt g (g' y) y) (hc : ContinuousOn g' S) {A : LInf X}
    (hA : closure (range fun x => A x) ⊆ S) :
    HasFDerivAt (compMapLInf g)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x))) A := by
  set K := closure (range fun x => A x) with hKdef
  have hsub : (range fun x => A x) ⊆ Icc (-‖A‖) ‖A‖ := by
    rintro _ ⟨x, rfl⟩; exact abs_le.1 (abs_apply_le_norm A x)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_Icc (-‖A‖) ‖A‖ |>.subset (closure_minimal hsub isClosed_Icc))
  obtain ⟨r, hr, hrS⟩ := hK.exists_cthickening_subset_open hS hA
  have hn : {B : LInf X | ∀ x, B x ∈ S} ∈ 𝓝 A := by
    refine Metric.mem_nhds_iff.2 ⟨r, hr, fun B hB x => hrS ?_⟩
    have hBA : ‖B - A‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hB
    have h1 := abs_apply_le_norm (B - A) x
    have e : (B - A) x = B x - A x := by simp
    rw [e] at h1
    exact Metric.mem_cthickening_of_dist_le (B x) (A x) r K
      (subset_closure (mem_range_self x)) (by rw [Real.dist_eq]; linarith)
  exact (hasFDerivWithinAt_of_mem_nhds hn).1
    (hasFDerivWithinAt_compMapLInf_of_isOpen hS hd hc hA)

/-- Example on a non-connected domain: `B ↦ log |B|` (Mathlib's `Real.log` is `log |·|`) on
`S = ℝ ∖ {0}` is Hadamard differentiable at every `A` with `|A| ≥ δ > 0`, with derivative
`α ↦ α / A`. `A` may take values of both signs, in which case no interval `(a, b)` on which
`log |·|` is differentiable contains the range of `A`. (For `A ≥ δ > 0` the book's lemma
applies with `(a, b) = (δ/2, ∞)`.) -/
theorem hadamardDiff_logMapLInf {A : LInf X} {δ : ℝ} (hδ : 0 < δ) (hA : ∀ x, δ ≤ |A x|) :
    HadamardDiff (compMapLInf Real.log) {B | ∀ x, B x ∈ ({0}ᶜ : Set ℝ)} A univ
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => (A x)⁻¹)) := by
  refine hadamardDiff_compMapLInf_of_isOpen isOpen_compl_singleton
    (fun y hy => Real.hasDerivAt_log hy) continuousOn_inv₀ ?_
  have hsub : (range fun x => A x) ⊆ {y : ℝ | δ ≤ |y|} := range_subset_iff.2 hA
  refine (closure_minimal hsub (isClosed_le continuous_const continuous_abs)).trans
    fun y hy h0 => ?_
  rw [mem_singleton_iff] at h0
  rw [mem_ofPred_eq, h0, abs_zero] at hy
  linarith

end CompositionC1

end EmpiricalProcess
