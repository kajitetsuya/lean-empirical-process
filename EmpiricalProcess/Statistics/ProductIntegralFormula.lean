/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductLimit

/-!
# The product-integral formula (van der Vaart and Wellner (2023), §3.10.5.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", p. 538: the formula
`φ(A)(t) = ∏_{0<s≤t} (1 + ΔA(s)) exp(A^c(t))`, with `ΔA(s) = A(s) − A(s−)` and `A^c` the
continuous part of `A`. In the library `φ(A) = prodInt A` is the unique bounded regulated
solution of the Volterra equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)`
(`Statistics/ProductIntegral.lean`, Problem 3.10.5). The formula is proved here for integrators
with finitely many jumps by checking that it solves the Volterra equation and applying
uniqueness (`eq_prodInt`). The analytic input is a chain rule for Stieltjes integrals against
continuous integrators of bounded variation.

## Main declarations

* **The Stieltjes chain rule** `stieltjesInt_Ioc_comp_eq_sub`: if `D : ℝ → ℝ` is continuous and
  of bounded variation and `f` is differentiable with continuous derivative `f'`, then
  `∫_{(a, b]} f'(D(s)) dD(s) = f(D(b)) − f(D(a))`; `stieltjesInt_Iic_comp_eq_sub`: over
  `(−∞, t]`, `∫_{(−∞, t]} f'(D(s)) dD(s) = f(D(t)) − f(L)` with `L = lim_{s → −∞} D(s)` (the
  limit exists for every `D` of bounded variation: `BoundedVariationOn.tendsto_atBot_limUnder`).
  The
  proof bounds the increments of `t ↦ f(D(t)) − ∫_{(−∞, t]} f'(D) dD` over short intervals by
  `2ε |dD|` (a first-order Taylor estimate and uniform continuity) and telescopes along a fine
  partition (`abs_sub_le_of_forall_close`).
* **The continuous case** `prodInt_eq_exp_of_continuous`: if `A` is continuous and of bounded
  variation with `A(t) → L` as `t → −∞`, then `φ(A)(t) = exp(A(t) − L)`; the hypothesis on `L`
  always holds with `L = limUnder atBot A` (`prodInt_eq_exp_limUnder_of_continuous`).
* **Finitely many jumps** `prodInt_eq_exp_mul_prod`: if `A = A^c + Σ_{s ∈ S, s ≤ ·} j(s)` with
  `A^c` continuous and of bounded variation, `A^c(t) → L` as `t → −∞`, and `S` finite, then
  `φ(A)(t) = exp(A^c(t) − L) ∏_{s ∈ S, s ≤ t} (1 + j(s))`; `prodInt_eq_exp_mul_prod_jump`: the
  same with `j(s)` replaced by `ΔA(s)`. The proof shows that `Y(t) − ∫_{(−∞, t]} Y(s−) dA(s)` for
  the candidate `Y` is constant across every interval whose interior contains no jump point
  (the chain rule for `exp`), hence everywhere (induction on the number of jump points in
  between), and equals `1` to the left of all jumps. The versions with `L = limUnder atBot A^c`
  and no limit hypothesis are `prodInt_eq_exp_limUnder_mul_prod` and
  `prodInt_eq_exp_limUnder_mul_prod_jump`.
* Tools: `vectorMeasure_add` and `stieltjesInt_add_integrator` (`d(D + D') = dD + dD'`),
  `stieltjesInt_congr_fun`, `IsRegulated.mul`, `vectorMeasure_Ioc_of_continuous`,
  `abs_sub_le_measureReal_variation` (`|D(y) − D(x)| ≤ |dD|(x, y]` for continuous `D`),
  `abs_stieltjesInt_le_of_forall_mem`, `tendsto_measureReal_variation_Iic_atBot`,
  `abs_le_of_boundedVariationOn`.
* Non-vacuity: `A(t) = c · max(0, min(t, 1))` (`φ(A)(1) = e^c`), the same plus a jump of
  size `j` at `1/2` (`φ(A)(1) = e^c (1 + j)`), and that integrator shifted by `1` (`L = 1`).

## Deviations and generality

* Functions live on `ℝ` and integrals run over `(−∞, t]` (the book: `A ∈ D(0, b]` and `(0, t]`).
  The book's continuous part `A^c(t) = A(t) − Σ_{0<s≤t} ΔA(s)` presumes `A(0) = 0` (and, for the
  formula to give `φ(A)(0+) = 1`, implicitly `A(0+) = 0`); since `φ(A)`
  depends only on the Stieltjes measure of `A`, the formula here is normalized by
  `L = lim_{t → −∞} A^c(t)`, which is `0` for the constant extension of an `A` with `A(0) = 0`.
* The jump part is a finite sum with arbitrary real jump sizes (a jump of size `−1` is allowed),
  and `A^c` is any continuous function of bounded variation (no monotonicity or absolute
  continuity). The decomposition `A = A^c + Σ j` is a hypothesis; the jumps of `A` are then `j`
  on `S` (`prodInt_eq_exp_mul_prod_jump`).
* The chain rule holds for every `f` differentiable on `ℝ` with continuous derivative, and for
  every continuous `D` of bounded variation. The limit `L` at `−∞` is kept as a parameter with a
  hypothesis `Tendsto · atBot (𝓝 L)`; for functions of bounded variation that hypothesis always
  holds with `L = limUnder atBot ·`.
* Integrators with countably many jumps, the infinite product `∏_{s ≤ t} (1 + ΔA(s))`, and the
  decomposition of a general function of bounded variation into its continuous part and its jump
  part are in `Statistics/ProductIntegralJumps.lean`.

## Not formalized

* The product-limit representation over partitions (p. 538).
* The chain rule under weaker hypotheses on `f` (for instance `f` differentiable only near the
  range of `D`, with `f'` only bounded and continuous there).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function

section Telescope

/-- **Local increment bounds give global ones.** If `|E(y) − E(x)| ≤ W(y) − W(x)` whenever
`a ≤ x ≤ y ≤ b` and `y − x < η`, then `|E(b) − E(a)| ≤ W(b) − W(a)` (telescoping along a uniform
partition of mesh `< η`). -/
theorem abs_sub_le_of_forall_close {E W : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x < η → |E y - E x| ≤ W y - W x) :
    |E b - E a| ≤ W b - W a := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hba hη.le) hn
  set d := (b - a) / n with hd
  set t : ℕ → ℝ := fun k => a + k * d with ht
  have hd0 : 0 ≤ d := div_nonneg hba hn0.le
  have hdη : d < η := by
    rw [hd, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hn
    linarith
  have hnd : (n : ℝ) * d = b - a := by rw [hd]; field_simp
  have ht0 : t 0 = a := by simp [ht]
  have htn : t n = b := by simp only [ht]; linarith
  have key : ∀ k < n, |E (t (k + 1)) - E (t k)| ≤ W (t (k + 1)) - W (t k) := by
    intro k hk
    have hk' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
    refine h _ _ ?_ ?_ ?_ ?_
    · simp only [ht]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · simp only [ht]; push_cast; nlinarith
    · simp only [ht]; push_cast; nlinarith
    · simp only [ht]; push_cast; linarith
  calc |E b - E a| = |∑ k ∈ Finset.range n, (E (t (k + 1)) - E (t k))| := by
        rw [Finset.sum_range_sub (fun k => E (t k)), ht0, htn]
    _ ≤ ∑ k ∈ Finset.range n, |E (t (k + 1)) - E (t k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (W (t (k + 1)) - W (t k)) :=
        Finset.sum_le_sum fun k hk => key k (Finset.mem_range.1 hk)
    _ = W b - W a := by rw [Finset.sum_range_sub (fun k => W (t k)), ht0, htn]

/-- A real number bounded by every positive multiple of a fixed constant is zero. -/
theorem eq_zero_of_forall_abs_le_mul {x K : ℝ} (h : ∀ ε > 0, |x| ≤ ε * K) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.2 hx
  have hK : 0 ≤ K := by
    have := h 1 one_pos
    linarith
  have := h (|x| / (K + 1)) (by positivity)
  have h2 : |x| / (K + 1) * K < |x| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end Telescope

section ChainRule

variable {D : ℝ → ℝ}

/-- For a continuous function of bounded variation, the Stieltjes mass of `(x, y]` is
`D(y) − D(x)`. -/
theorem vectorMeasure_Ioc_of_continuous (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    {x y : ℝ} (hxy : x ≤ y) : hD.vectorMeasure (Ioc x y) = D y - D x := by
  rw [hD.vectorMeasure_Ioc hxy, (hDc.continuousAt (x := y)).continuousWithinAt.rightLim_eq,
    (hDc.continuousAt (x := x)).continuousWithinAt.rightLim_eq]

/-- A function of bounded variation on `ℝ` is bounded. -/
theorem abs_le_of_boundedVariationOn (hD : BoundedVariationOn D univ) (x : ℝ) :
    |D x| ≤ |D 0| + (eVariationOn D univ).toReal := by
  have h := eVariationOn.edist_le D (mem_univ x) (mem_univ 0)
  have h2 : dist (D x) (D 0) ≤ (eVariationOn D univ).toReal := by
    rw [dist_edist]; exact ENNReal.toReal_mono hD h
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (D x) (D 0)
  linarith

/-- The Stieltjes integral of a constant over `(x, y]` against a continuous integrator. -/
theorem stieltjesInt_Ioc_const (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    {x y : ℝ} (hxy : x ≤ y) (c : ℝ) :
    stieltjesInt (Ioc x y) (fun _ => c) D = c * (D y - D x) := by
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hD, VectorMeasure.setIntegral_const,
    vectorMeasure_Ioc_of_continuous hD hDc hxy]
  simp

/-- Increments of `t ↦ ∫_{(−∞, t]} g dD` are integrals over `(x, y]`. -/
theorem stieltjesInt_Iic_sub_Iic {g : ℝ → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ x, |g x| ≤ c)
    {x y : ℝ} (hxy : x ≤ y) :
    stieltjesInt (Iic y) g D - stieltjesInt (Iic x) g D = stieltjesInt (Ioc x y) g D := by
  rw [← Iic_union_Ioc_eq_Iic hxy, stieltjesInt_union (Iic_disjoint_Ioc le_rfl) measurableSet_Iic
    measurableSet_Ioc hg hc]
  ring

/-- The variation measure of `(x, y]` as an increment. -/
theorem measureReal_variation_Ioc (hD : BoundedVariationOn D univ) {x y : ℝ} (hxy : x ≤ y) :
    hD.vectorMeasure.variation.real (Ioc x y) =
      hD.vectorMeasure.variation.real (Iic y) - hD.vectorMeasure.variation.real (Iic x) := by
  have := isFiniteMeasure_variation hD
  rw [← Iic_union_Ioc_eq_Iic hxy, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  ring

/-- `|∫_s g dD| ≤ c |dD|(s)` when `|g| ≤ c` on `s` (the form of
`abs_stieltjesInt_le_measureReal` with the bound required only on `s`). -/
theorem abs_stieltjesInt_le_of_forall_mem (hD : BoundedVariationOn D univ) {s : Set ℝ}
    {g : ℝ → ℝ} {c : ℝ} (hc : ∀ x ∈ s, |g x| ≤ c) :
    |stieltjesInt s g D| ≤ c * hD.vectorMeasure.variation.real s := by
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hD, ← Real.norm_eq_abs]
  rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x0 hx0)
  refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (C := c)
    fun x hx => by rw [Real.norm_eq_abs]; exact hc x hx).trans ?_
  have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  calc c * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        hD.vectorMeasure.variation.real s
      ≤ c * 1 * hD.vectorMeasure.variation.real s := by gcongr
    _ = _ := by ring

/-- `|D(y) − D(x)| ≤ |dD|(x, y]` for continuous `D`. -/
theorem abs_sub_le_measureReal_variation (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    {x y : ℝ} (hxy : x ≤ y) :
    |D y - D x| ≤ hD.vectorMeasure.variation.real (Ioc x y) := by
  have := isFiniteMeasure_variation hD
  rw [← vectorMeasure_Ioc_of_continuous hD hDc hxy, ← Real.norm_eq_abs]
  exact VectorMeasure.norm_measure_le_variation

/-- The variation measure of `(−∞, a]` vanishes as `a → −∞`. -/
theorem tendsto_measureReal_variation_Iic_atBot (hD : BoundedVariationOn D univ) :
    Tendsto (fun a => hD.vectorMeasure.variation.real (Iic a)) atBot (𝓝 0) := by
  have := isFiniteMeasure_variation hD
  have h := tendsto_measure_iInter_atBot (μ := hD.vectorMeasure.variation) (s := fun a : ℝ => Iic a)
    (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ hab => Iic_subset_Iic.2 hab)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ a : ℝ, Iic a) = ∅ := by
    ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨x - 1, by linarith⟩
  rw [he, measure_empty] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact this

variable {f f' : ℝ → ℝ}

/-- **The Stieltjes chain rule** over `(a, b]`: for `D` continuous and of bounded variation and
`f` differentiable with continuous derivative `f'`,
`∫_{(a, b]} f'(D(s)) dD(s) = f(D(b)) − f(D(a))`. Only the values of `f` and `f'` on the
(compact) range of `D` enter the argument; the hypotheses are stated on all of `ℝ`. -/
theorem stieltjesInt_Ioc_comp_eq_sub (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {a b : ℝ} (hab : a ≤ b) :
    stieltjesInt (Ioc a b) (fun s => f' (D s)) D = f (D b) - f (D a) := by
  have := isFiniteMeasure_variation hD
  set ν := hD.vectorMeasure.variation with hν
  set R := |D 0| + (eVariationOn D univ).toReal with hR
  set K := Icc (-R) R with hK
  have hDK : ∀ u, D u ∈ K := fun u => abs_le.1 (abs_le_of_boundedVariationOn hD u)
  set g : ℝ → ℝ := fun s => f' (D s) with hg
  have hgm : Measurable g := (hf'.comp hDc).measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.continuousOn (s := K))
  have hgC : ∀ s, |g s| ≤ C := fun s => by rw [← Real.norm_eq_abs]; exact hC _ (hDK s)
  set W : ℝ → ℝ := fun x => ν.real (Iic x) with hW
  set I : ℝ → ℝ := fun x => stieltjesInt (Iic x) g D with hI
  set E : ℝ → ℝ := fun x => f (D x) - I x with hE
  suffices hEab : E b = E a by
    rw [← stieltjesInt_Iic_sub_Iic hgm hgC hab]
    simp only [hE, hI] at hEab
    linarith
  refine sub_eq_zero.1 (eq_zero_of_forall_abs_le_mul (K := 2 * (W b - W a)) fun ε hε => ?_)
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf'.continuousOn (s := K))) ε hε
  obtain ⟨η, hη, hηD⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hDc.continuousOn) δ hδ
  have hloc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x < η →
      |E y - E x| ≤ 2 * ε * W y - 2 * ε * W x := by
    intro x y hax hxy hyb hyx
    have hclose : ∀ u ∈ Icc x y, |D u - D x| < δ := fun u hu => by
      have := hηD u ⟨hax.trans hu.1, hu.2.trans hyb⟩ x ⟨hax, hxy.trans hyb⟩
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      rwa [Real.dist_eq] at this
    have hf'close : ∀ z ∈ K, |z - D x| < δ → |f' z - f' (D x)| < ε := fun z hz h => by
      have := hδf z hz (D x) (hDK x) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this
    have h1 : |f (D y) - f (D x) - f' (D x) * (D y - D x)| ≤ ε * |D y - D x| := by
      have hφ : ∀ z ∈ uIcc (D x) (D y), HasDerivWithinAt (fun w => f w - f' (D x) * w)
          (f' z - f' (D x)) (uIcc (D x) (D y)) z := fun z _ => by
        have h := (hf z).sub ((hasDerivAt_id' z).const_mul (f' (D x)))
        rw [mul_one] at h
        exact h.hasDerivWithinAt
      have hb : ∀ z ∈ uIcc (D x) (D y), ‖f' z - f' (D x)‖ ≤ ε := fun z hz => by
        have hzK : z ∈ K := uIcc_subset_Icc (hDK x) (hDK y) hz
        rw [Real.norm_eq_abs]
        refine (hf'close z hzK ((abs_sub_left_of_mem_uIcc hz).trans_lt ?_)).le
        exact hclose y ⟨hxy, le_rfl⟩
      have := (convex_uIcc (D x) (D y)).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hb
        left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      convert this using 2
      ring
    have h2 : |stieltjesInt (Ioc x y) (fun s => g s - f' (D x)) D| ≤ ε * ν.real (Ioc x y) :=
      abs_stieltjesInt_le_of_forall_mem hD fun u hu =>
        (hf'close (D u) (hDK u) (hclose u (Ioc_subset_Icc_self hu))).le
    have e1 : stieltjesInt (Ioc x y) (fun s => g s - f' (D x)) D =
        stieltjesInt (Ioc x y) g D - f' (D x) * (D y - D x) := by
      rw [show (fun s => g s - f' (D x)) = g - fun _ => f' (D x) from rfl,
        stieltjesInt_sub measurableSet_Ioc hgm measurable_const hgC (fun _ => le_refl _),
        stieltjesInt_Ioc_const hD hDc hxy]
    have e2 : I y - I x = stieltjesInt (Ioc x y) g D := stieltjesInt_Iic_sub_Iic hgm hgC hxy
    have hsplit : E y - E x = (f (D y) - f (D x) - f' (D x) * (D y - D x)) -
        stieltjesInt (Ioc x y) (fun s => g s - f' (D x)) D := by
      simp only [hE]
      linarith [e1, e2]
    rw [hsplit]
    calc _ ≤ |f (D y) - f (D x) - f' (D x) * (D y - D x)| +
          |stieltjesInt (Ioc x y) (fun s => g s - f' (D x)) D| := abs_sub _ _
      _ ≤ ε * |D y - D x| + ε * ν.real (Ioc x y) := add_le_add h1 h2
      _ ≤ ε * ν.real (Ioc x y) + ε * ν.real (Ioc x y) := by
          gcongr; exact abs_sub_le_measureReal_variation hD hDc hxy
      _ = 2 * ε * W y - 2 * ε * W x := by
          rw [measureReal_variation_Ioc hD hxy]; ring
  have := abs_sub_le_of_forall_close hab hη hloc
  linarith

/-- **The Stieltjes chain rule** over `(−∞, t]`: for `D` continuous and of bounded variation
with `D(s) → L` as `s → −∞`, and `f` differentiable with continuous derivative `f'`,
`∫_{(−∞, t]} f'(D(s)) dD(s) = f(D(t)) − f(L)`. The limit hypothesis always holds with
`L = limUnder atBot D` (`BoundedVariationOn.tendsto_atBot_limUnder`). -/
theorem stieltjesInt_Iic_comp_eq_sub (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {L : ℝ}
    (hL : Tendsto D atBot (𝓝 L)) (t : ℝ) :
    stieltjesInt (Iic t) (fun s => f' (D s)) D = f (D t) - f L := by
  have := isFiniteMeasure_variation hD
  set R := |D 0| + (eVariationOn D univ).toReal with hR
  have hDK : ∀ u, D u ∈ Icc (-R) R := fun u => abs_le.1 (abs_le_of_boundedVariationOn hD u)
  set g : ℝ → ℝ := fun s => f' (D s) with hg
  have hgm : Measurable g := (hf'.comp hDc).measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.continuousOn (s := Icc (-R) R))
  have hgC : ∀ s, |g s| ≤ C := fun s => by rw [← Real.norm_eq_abs]; exact hC _ (hDK s)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlim : Tendsto (fun a => stieltjesInt (Iic a) g D + (f (D t) - f (D a))) atBot
      (𝓝 (0 + (f (D t) - f L))) := by
    refine Tendsto.add ?_ (tendsto_const_nhds.sub ((hfc.tendsto L).comp hL))
    have h0 : Tendsto (fun a => C * hD.vectorMeasure.variation.real (Iic a)) atBot (𝓝 0) := by
      simpa using (tendsto_measureReal_variation_Iic_atBot hD).const_mul C
    refine squeeze_zero_norm (fun a => ?_) h0
    rw [Real.norm_eq_abs]
    exact abs_stieltjesInt_le_of_forall_mem hD fun u _ => hgC u
  have hev : (fun a => stieltjesInt (Iic a) g D + (f (D t) - f (D a))) =ᶠ[atBot]
      fun _ => stieltjesInt (Iic t) g D := by
    filter_upwards [eventually_le_atBot t] with a ha
    rw [← stieltjesInt_Ioc_comp_eq_sub hD hDc hf hf' ha, ← stieltjesInt_Iic_sub_Iic hgm hgC ha]
    ring
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  linarith

end ChainRule

section ContinuousCase

/-- `z ↦ exp(z − L)` is its own derivative. -/
theorem hasDerivAt_exp_sub_const (L x : ℝ) :
    HasDerivAt (fun z => Real.exp (z - L)) (Real.exp (x - L)) x := by
  have h := (Real.hasDerivAt_exp (x - L)).comp x ((hasDerivAt_id' x).sub_const L)
  rw [mul_one] at h
  exact h

/-- `z ↦ exp(z − L)` is continuous. -/
theorem continuous_exp_sub_const (L : ℝ) : Continuous fun z => Real.exp (z - L) :=
  Real.continuous_exp.comp (continuous_sub_right L)

/-- `t ↦ exp(D(t) − L)` is regulated for `D` continuous and of bounded variation with
`D(t) → L` as `t → −∞` (which holds with `L = limUnder atBot D`). -/
theorem isRegulated_exp_sub {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) (hDc : Continuous D)
    {L : ℝ} (hL : Tendsto D atBot (𝓝 L)) : IsRegulated fun u => Real.exp (D u - L) := by
  obtain ⟨M, hM⟩ := (BoundedVariationOn.isRegulated hD).atTop
  exact isRegulated_of_continuous ((continuous_exp_sub_const L).comp hDc)
    ⟨_, ((continuous_exp_sub_const L).tendsto L).comp hL⟩
    ⟨_, ((continuous_exp_sub_const L).tendsto M).comp hM⟩

/-- A bound for `exp(D(u) − L)` when `D` is of bounded variation. -/
theorem abs_exp_sub_le {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) (L u : ℝ) :
    |Real.exp (D u - L)| ≤ Real.exp (|D 0| + (eVariationOn D univ).toReal + |L|) := by
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (abs_le_of_boundedVariationOn hD u)
  have h2 := neg_abs_le L
  linarith [h1.2]

/-- **The product integral of a continuous integrator** (van der Vaart and Wellner (2023),
§3.10.5.5, p. 538, the case without jumps): if `A` is continuous and of bounded variation with
`A(t) → L` as `t → −∞`, then `φ(A)(t) = exp(A(t) − L)`. The limit hypothesis always holds
with `L = limUnder atBot A` (`prodInt_eq_exp_limUnder_of_continuous`). -/
theorem prodInt_eq_exp_of_continuous {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ)
    (hAc : Continuous ⇑A) {L : ℝ} (hL : Tendsto (⇑A) atBot (𝓝 L)) (t : ℝ) :
    prodInt A t = Real.exp (A t - L) := by
  set y : ℝ → ℝ := fun u => Real.exp (A u - L) with hy
  set Y : LInf ℝ := linfOfFun y with hYdef
  have hY : ⇑Y = y := funext (linfOfFun_apply (abs_exp_sub_le hA L))
  have hyc : Continuous y := (continuous_exp_sub_const L).comp hAc
  have hYreg : Y ∈ regLInf := by
    change IsRegulated _
    rw [hY]
    exact isRegulated_exp_sub hA hAc hL
  have key : ∀ u, Y u = 1 + stieltjesInt (Iic u) (leftLim ⇑Y) A := by
    intro u
    have hl : leftLim y = y :=
      funext fun v => (hyc.continuousAt (x := v)).continuousWithinAt.leftLim_eq
    have hcr : stieltjesInt (Iic u) y A = Real.exp (A u - L) - Real.exp (L - L) :=
      stieltjesInt_Iic_comp_eq_sub hA hAc (hasDerivAt_exp_sub_const L)
        (continuous_exp_sub_const L) hL u
    rw [hY, hl, hcr, sub_self, Real.exp_zero]
    ring
  rw [← eq_prodInt hA hYreg key, hY]

/-- `prodInt_eq_exp_of_continuous` with `L = limUnder atBot A`, without a limit hypothesis:
`φ(A)(t) = exp(A(t) − A(−∞))` for `A` continuous and of bounded variation. -/
theorem prodInt_eq_exp_limUnder_of_continuous {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ)
    (hAc : Continuous ⇑A) (t : ℝ) :
    prodInt A t = Real.exp (A t - limUnder atBot ⇑A) :=
  prodInt_eq_exp_of_continuous hA hAc hA.tendsto_atBot_limUnder t

end ContinuousCase

section JumpFormula

/-- Regulated functions are closed under pointwise products. -/
theorem IsRegulated.mul {f g : ℝ → ℝ} (hf : IsRegulated f) (hg : IsRegulated g) :
    IsRegulated (f * g) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hf.left x
    obtain ⟨b, hb⟩ := hg.left x
    exact ⟨a * b, ha.mul hb⟩
  · obtain ⟨a, ha⟩ := hf.right x
    obtain ⟨b, hb⟩ := hg.right x
    exact ⟨a * b, ha.mul hb⟩
  · obtain ⟨a, ha⟩ := hf.atBot
    obtain ⟨b, hb⟩ := hg.atBot
    exact ⟨a * b, ha.mul hb⟩
  · obtain ⟨a, ha⟩ := hf.atTop
    obtain ⟨b, hb⟩ := hg.atTop
    exact ⟨a * b, ha.mul hb⟩

/-- The Stieltjes vector measure is additive in the function: `d(D + D') = dD + dD'`. -/
theorem vectorMeasure_add {D D' : ℝ → ℝ} (hD : BoundedVariationOn D univ)
    (hD' : BoundedVariationOn D' univ) (h : BoundedVariationOn (D + D') univ) :
    h.vectorMeasure = hD.vectorMeasure + hD'.vectorMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
  rw [h.vectorMeasure_Icc hab, FunLike.coe_add, Pi.add_apply, hD.vectorMeasure_Icc hab,
    hD'.vectorMeasure_Icc hab,
    rightLim_add_of_exists ⟨_, hD.tendsto_rightLim b⟩ ⟨_, hD'.tendsto_rightLim b⟩,
    leftLim_add_of_exists ⟨_, hD.tendsto_leftLim a⟩ ⟨_, hD'.tendsto_leftLim a⟩]
  ring

/-- Additivity of the Stieltjes integral in the integrator (bounded measurable integrands). -/
theorem stieltjesInt_add_integrator {s : Set ℝ} (hs : MeasurableSet s) {g D D' : ℝ → ℝ}
    (hD : BoundedVariationOn D univ) (hD' : BoundedVariationOn D' univ) (hg : Measurable g)
    {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    stieltjesInt s g (D + D') = stieltjesInt s g D + stieltjesInt s g D' := by
  have h := boundedVariationOn_add hD hD'
  rw [stieltjesInt_of_bv h, stieltjesInt_of_bv hD, stieltjesInt_of_bv hD',
    vectorMeasure_add hD hD' h, VectorMeasure.restrict_add]
  exact VectorMeasure.integral_add_vectorMeasure (integrable_restrict_vectorMeasure hs hD hg hc)
    (integrable_restrict_vectorMeasure hs hD' hg hc)

/-- Integrands that agree on `s` have the same Stieltjes integral over `s`. -/
theorem stieltjesInt_congr_fun {s : Set ℝ} {g g' D : ℝ → ℝ} (h : EqOn g g' s) :
    stieltjesInt s g D = stieltjesInt s g' D := by
  by_cases hD : BoundedVariationOn D univ
  · rw [stieltjesInt_of_bv hD, stieltjesInt_of_bv hD]
    exact VectorMeasure.setIntegral_congr_fun h
  · simp [stieltjesInt, hD]

variable {Ac : ℝ → ℝ} {S : Finset ℝ} {j : ℝ → ℝ} {L : ℝ}

/-- **The product-integral formula** (van der Vaart and Wellner (2023), §3.10.5.5, p. 538):
if `A = A^c + Σ_{s ∈ S, s ≤ ·} j(s)` with `A^c` continuous and of bounded variation,
`A^c(t) → L` as `t → −∞`, a finite set `S` of jump points and jump sizes `j`, then
`φ(A)(t) = exp(A^c(t) − L) ∏_{s ∈ S, s ≤ t} (1 + j(s))`. The limit hypothesis always holds
with `L = limUnder atBot A^c` (`prodInt_eq_exp_limUnder_mul_prod`). -/
theorem prodInt_eq_exp_mul_prod {A : LInf ℝ} (hAc : BoundedVariationOn Ac univ)
    (hAcc : Continuous Ac) (hL : Tendsto Ac atBot (𝓝 L))
    (hA : ∀ t, A t = Ac t + ∑ s ∈ S with s ≤ t, j s) (t : ℝ) :
    prodInt A t = Real.exp (Ac t - L) * ∏ s ∈ S with s ≤ t, (1 + j s) := by
  classical
  set J : ℝ → ℝ := fun u => 0 + ∑ s ∈ S with s ≤ u, j s with hJ
  have hJe : ∀ u, J u = 0 + ∑ s ∈ S with s ≤ u, j s := fun _ => rfl
  have hJbv : BoundedVariationOn J univ := boundedVariationOn_pureJump S 0 j
  have hAe : ⇑A = Ac + J := funext fun u => by simp [hA u, hJ]
  have hAbv : BoundedVariationOn (⇑A) univ := by rw [hAe]; exact boundedVariationOn_add hAc hJbv
  set Φ : Finset ℝ → ℝ := fun T => ∏ s ∈ T, (1 + j s) with hΦ
  set E : ℝ → ℝ := fun u => Real.exp (Ac u - L) with hE
  set P : ℝ → ℝ := fun u => Φ (S.filter (· ≤ u)) with hP
  set Pm : ℝ → ℝ := fun u => Φ (S.filter (· < u)) with hPm
  have hEc : Continuous E := (continuous_exp_sub_const L).comp hAcc
  set ME := Real.exp (|Ac 0| + (eVariationOn Ac univ).toReal + |L|)
  have hEb : ∀ u, |E u| ≤ ME := abs_exp_sub_le hAc L
  set MP := ∑ T ∈ S.powerset, |Φ T|
  have hPb : ∀ u, |P u| ≤ MP := abs_finsetStep_le S Φ
  set y : ℝ → ℝ := fun u => E u * P u with hy
  have hyb : ∀ u, |y u| ≤ ME * MP := fun u => by
    rw [abs_mul]; exact mul_le_mul (hEb u) (hPb u) (abs_nonneg _) ((abs_nonneg _).trans (hEb u))
  set Y : LInf ℝ := linfOfFun y with hYdef
  have hY : ⇑Y = y := funext (linfOfFun_apply hyb)
  have hYreg : Y ∈ regLInf := by
    change IsRegulated _
    rw [hY]
    exact (isRegulated_exp_sub hAc hAcc hL).mul (isRegulated_finsetStep S Φ)
  set g : ℝ → ℝ := fun u => E u * Pm u with hg
  have hYl : leftLim ⇑Y = g := by
    rw [hY]
    funext u
    refine leftLim_eq_of_tendsto (((hEc.tendsto u).mono_left nhdsWithin_le_nhds).mul ?_)
    exact tendsto_const_nhds.congr'
      ((eventually_filter_le_nhdsLT S u).mono fun _ hu => (congrArg Φ hu).symm)
  have hgm : Measurable g := hYl ▸ measurable_leftLim_of_mem_regLInf hYreg
  have hgb : ∀ u, |g u| ≤ ME * MP := fun u => by
    rw [← hYl]; exact abs_leftLim_le (fun v => by rw [hY]; exact hyb v) u
  have hcr : ∀ a b, a ≤ b → stieltjesInt (Ioc a b) E Ac = E b - E a := fun a b hab =>
    stieltjesInt_Ioc_comp_eq_sub hAc hAcc (hasDerivAt_exp_sub_const L)
      (continuous_exp_sub_const L) hab
  set Ψ : ℝ → ℝ := fun u => y u - stieltjesInt (Iic u) g Ac - ∑ s ∈ S with s ≤ u, g s * j s
    with hΨ
  -- `Ψ` is constant across intervals `(x, z)` free of jump points
  have hstep : ∀ x z, x ≤ z → (∀ s ∈ S, x < s → z ≤ s) → Ψ z = Ψ x := by
    intro x z hxz hfree
    have hPm' : ∀ u ∈ Ioc x z, Pm u = P x := fun u hu => by
      simp only [hPm, hP]
      congr 1
      ext s
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hs
      constructor
      · intro hsu
        by_contra hsx
        exact absurd (hfree s hs (not_le.1 hsx)) (not_le.2 (hsu.trans_le hu.2))
      · intro hsx; exact hsx.trans_lt hu.1
    have hint : stieltjesInt (Ioc x z) g Ac = P x * (E z - E x) := by
      rw [stieltjesInt_congr_fun (g' := P x • E) fun u hu => by
        simp only [hg, Pi.smul_apply, smul_eq_mul, hPm' u hu]; ring, stieltjesInt_smul,
        hcr x z hxz]
    set T := S.filter fun s => x < s ∧ s ≤ z with hT
    have hunion : S.filter (· ≤ z) = S.filter (· ≤ x) ∪ T := by
      ext s
      simp only [hT, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hs, hsz⟩
        by_cases hsx : s ≤ x
        · exact Or.inl ⟨hs, hsx⟩
        · exact Or.inr ⟨hs, not_le.1 hsx, hsz⟩
      · rintro (⟨hs, hsx⟩ | ⟨hs, _, hsz⟩)
        · exact ⟨hs, hsx.trans hxz⟩
        · exact ⟨hs, hsz⟩
    have hdisj : Disjoint (S.filter (· ≤ x)) T := by
      rw [hT, Finset.disjoint_filter]
      intro s _ hsx h
      exact absurd hsx (not_le.2 h.1)
    have hTsub : T ⊆ {z} := fun s hs => by
      simp only [hT, Finset.mem_filter] at hs
      exact Finset.mem_singleton.2 (le_antisymm hs.2.2 (hfree s hs.1 hs.2.1))
    have hsum : ∑ s ∈ S with s ≤ z, g s * j s =
        ∑ s ∈ S with s ≤ x, g s * j s + ∑ s ∈ T, g s * j s := by
      rw [hunion, Finset.sum_union hdisj]
    have hprod : P z = P x * Φ T := by
      simp only [hP, hΦ]
      rw [hunion, Finset.prod_union hdisj]
    have hI := stieltjesInt_Iic_sub_Iic (D := Ac) hgm hgb hxz
    have hT' : E z * P x * (Φ T - 1) = ∑ s ∈ T, g s * j s := by
      rcases Finset.subset_singleton_iff.1 hTsub with h0 | h1
      · rw [h0]; simp [hΦ]
      · have hzT : z ∈ T := by rw [h1]; exact Finset.mem_singleton_self z
        have hxz' : x < z := (Finset.mem_filter.1 hzT).2.1
        rw [h1, Finset.sum_singleton]
        simp only [hΦ, Finset.prod_singleton, hg]
        rw [hPm' z ⟨hxz', le_rfl⟩]
        ring
    simp only [hΨ, hy]
    rw [hsum, hprod]
    linarith [hI, hint, hT']
  -- `Ψ` is constant on all of `ℝ`
  have hconst : ∀ n : ℕ, ∀ x z, x ≤ z → (S.filter fun s => x < s ∧ s < z).card < n →
      Ψ z = Ψ x := by
    intro n
    induction n with
    | zero => intro x z _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x z hxz hcard
      by_cases hne : (S.filter fun s => x < s ∧ s < z).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hne
        have hs₀' := Finset.mem_filter.1 hs₀
        have hlt1 : (S.filter fun s => s₀ < s ∧ s < z).card <
            (S.filter fun s => x < s ∧ s < z).card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter] at hs ⊢
            exact ⟨hs.1, hs₀'.2.1.trans hs.2.1, hs.2.2⟩
          · have := Finset.mem_filter.1 (hsub hs₀)
            exact lt_irrefl _ this.2.1
        have hlt2 : (S.filter fun s => x < s ∧ s < s₀).card <
            (S.filter fun s => x < s ∧ s < z).card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter] at hs ⊢
            exact ⟨hs.1, hs.2.1, hs.2.2.trans hs₀'.2.2⟩
          · have := Finset.mem_filter.1 (hsub hs₀)
            exact lt_irrefl _ this.2.2
        rw [ih s₀ z hs₀'.2.2.le (by omega), ih x s₀ hs₀'.2.1.le (by omega)]
      · refine hstep x z hxz fun s hs hxs => not_lt.1 fun hsz => hne ⟨s, ?_⟩
        exact Finset.mem_filter.2 ⟨hs, hxs, hsz⟩
  -- below all jump points, `Ψ = 1`
  have hbase : ∀ a, (∀ s ∈ S, a < s) → Ψ a = 1 := by
    intro a ha
    have hempty : S.filter (· ≤ a) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s hs => not_le.2 (ha s hs)
    have hgE : EqOn g E (Iic a) := fun u hu => by
      have : S.filter (· < u) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun s hs => not_lt.2 ((mem_Iic.1 hu).trans (ha s hs).le)
      simp only [hg, hPm, this, hΦ, Finset.prod_empty, mul_one]
    have hcrI : stieltjesInt (Iic a) E Ac = E a - Real.exp (L - L) :=
      stieltjesInt_Iic_comp_eq_sub hAc hAcc (hasDerivAt_exp_sub_const L)
        (continuous_exp_sub_const L) hL a
    simp only [hΨ, hy, hP]
    rw [stieltjesInt_congr_fun hgE, hcrI, hempty, Finset.sum_empty]
    simp only [hΦ, Finset.prod_empty, sub_self, Real.exp_zero]
    ring
  have hΨ1 : ∀ u, Ψ u = 1 := fun u => by
    obtain ⟨a, ha, hau⟩ := (((Filter.eventually_all_finset S).2 fun s _ =>
      eventually_lt_atBot s).and (eventually_le_atBot u)).exists
    rw [hconst _ a u hau (Nat.lt_succ_self _), hbase a ha]
  have key : ∀ u, Y u = 1 + stieltjesInt (Iic u) (leftLim ⇑Y) A := by
    intro u
    rw [hYl, hAe, stieltjesInt_add_integrator measurableSet_Iic hAc hJbv hgm hgb,
      stieltjesInt_pureJump hJe measurableSet_Iic, hY]
    have := hΨ1 u
    simp only [hΨ] at this
    simp only [mem_Iic]
    linarith
  rw [← eq_prodInt hAbv hYreg key, hY]

/-- **The product-integral formula** in terms of the jumps `ΔA(s) = A(s) − A(s−)` (p. 538):
under the hypotheses of `prodInt_eq_exp_mul_prod`,
`φ(A)(t) = exp(A^c(t) − L) ∏_{s ∈ S, s ≤ t} (1 + ΔA(s))`. -/
theorem prodInt_eq_exp_mul_prod_jump {A : LInf ℝ} (hAc : BoundedVariationOn Ac univ)
    (hAcc : Continuous Ac) (hL : Tendsto Ac atBot (𝓝 L))
    (hA : ∀ t, A t = Ac t + ∑ s ∈ S with s ≤ t, j s) (t : ℝ) :
    prodInt A t = Real.exp (Ac t - L) * ∏ s ∈ S with s ≤ t, (1 + (A s - leftLim (⇑A) s)) := by
  classical
  rw [prodInt_eq_exp_mul_prod hAc hAcc hL hA]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  set J : ℝ → ℝ := fun u => 0 + ∑ s ∈ S with s ≤ u, j s with hJ
  have hJe : ∀ u, J u = 0 + ∑ s ∈ S with s ≤ u, j s := fun _ => rfl
  have hAe : ⇑A = Ac + J := funext fun u => by simp [hA u, hJ]
  have hJbv : BoundedVariationOn J univ := boundedVariationOn_pureJump S 0 j
  rw [hAe, leftLim_add_of_exists ⟨_, (hAcc.tendsto s).mono_left nhdsWithin_le_nhds⟩
    ⟨_, hJbv.tendsto_leftLim s⟩, Pi.add_apply,
    (hAcc.continuousAt (x := s)).continuousWithinAt.leftLim_eq]
  have := sub_leftLim_pureJump hJe (Finset.mem_filter.1 hs).1
  linarith

/-- `prodInt_eq_exp_mul_prod` with `L = limUnder atBot A^c`, without a limit hypothesis. -/
theorem prodInt_eq_exp_limUnder_mul_prod {A : LInf ℝ} (hAc : BoundedVariationOn Ac univ)
    (hAcc : Continuous Ac) (hA : ∀ t, A t = Ac t + ∑ s ∈ S with s ≤ t, j s) (t : ℝ) :
    prodInt A t = Real.exp (Ac t - limUnder atBot Ac) * ∏ s ∈ S with s ≤ t, (1 + j s) :=
  prodInt_eq_exp_mul_prod hAc hAcc hAc.tendsto_atBot_limUnder hA t

/-- `prodInt_eq_exp_mul_prod_jump` with `L = limUnder atBot A^c`, without a limit hypothesis. -/
theorem prodInt_eq_exp_limUnder_mul_prod_jump {A : LInf ℝ} (hAc : BoundedVariationOn Ac univ)
    (hAcc : Continuous Ac) (hA : ∀ t, A t = Ac t + ∑ s ∈ S with s ≤ t, j s) (t : ℝ) :
    prodInt A t =
      Real.exp (Ac t - limUnder atBot Ac) * ∏ s ∈ S with s ≤ t, (1 + (A s - leftLim (⇑A) s)) :=
  prodInt_eq_exp_mul_prod_jump hAc hAcc hAc.tendsto_atBot_limUnder hA t

end JumpFormula

/-! ### Non-vacuity -/

section NonVacuity

/-- The clamp `t ↦ max 0 (min t 1)` is of bounded variation. -/
private theorem boundedVariationOn_clamp :
    BoundedVariationOn (fun t : ℝ => max 0 (min t 1)) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone (c := 0) (d := 1)
    (fun _ _ hxy => max_le_max le_rfl (min_le_min_right 1 hxy)) (fun _ => le_max_left _ _)
    (fun _ => max_le zero_le_one (min_le_right _ _)))

/-- The scaled clamp is continuous. -/
private theorem continuous_clamp (c : ℝ) : Continuous fun t : ℝ => c * max 0 (min t 1) :=
  continuous_const.mul (continuous_const.max (continuous_id.min continuous_const))

/-- The scaled clamp is bounded by `|c|`. -/
private theorem abs_clamp_le (c t : ℝ) : |c * max 0 (min t 1)| ≤ |c| := by
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg c) ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

/-- The scaled clamp vanishes near `−∞`. -/
private theorem tendsto_clamp_atBot (c : ℝ) :
    Tendsto (fun t : ℝ => c * max 0 (min t 1)) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [min_eq_left (ht.trans zero_le_one), max_eq_left ht, mul_zero]

/-- A continuous integrator: for `A(t) = c · max(0, min(t, 1))`, `φ(A)(1) = e^c`. -/
example (c : ℝ) : prodInt (linfOfFun fun t => c * max 0 (min t 1)) 1 = Real.exp c := by
  have hA : ⇑(linfOfFun fun t => c * max 0 (min t 1)) = fun t => c * max 0 (min t 1) :=
    funext (linfOfFun_apply (abs_clamp_le c))
  rw [prodInt_eq_exp_of_continuous (L := 0)
    (by rw [hA]; exact boundedVariationOn_const_mul c boundedVariationOn_clamp)
    (by rw [hA]; exact continuous_clamp c) (by rw [hA]; exact tendsto_clamp_atBot c), hA]
  norm_num

/-- A mixed integrator: for `A(t) = c · max(0, min(t, 1)) + j 1{t ≥ 1/2}`,
`φ(A)(1) = e^c (1 + j)`. -/
example (c j : ℝ) : prodInt (linfOfFun fun t =>
    c * max 0 (min t 1) + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, j) 1 =
      Real.exp c * (1 + j) := by
  have hb : ∀ t, |c * max 0 (min t 1) + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, j| ≤
      |c| + |j| := fun t => by
    refine (abs_add_le _ _).trans (add_le_add (abs_clamp_le c t) ?_)
    rw [Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> simp
  rw [prodInt_eq_exp_mul_prod (Ac := fun t => c * max 0 (min t 1)) (L := 0)
    (boundedVariationOn_const_mul c boundedVariationOn_clamp) (continuous_clamp c)
    (tendsto_clamp_atBot c) (linfOfFun_apply hb)]
  norm_num [Finset.filter_singleton]

/-- A nonzero limit at `−∞`: for `A(t) = 1 + c · max(0, min(t, 1)) + j 1{t ≥ 1/2}` (so
`A^c(−∞) = 1`), `φ(A)(1) = e^c (1 + j)`. -/
example (c j : ℝ) : prodInt (linfOfFun fun t =>
    (1 + c * max 0 (min t 1)) + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, j) 1 =
      Real.exp c * (1 + j) := by
  have hb : ∀ t, |(1 + c * max 0 (min t 1)) + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, j| ≤
      1 + |c| + |j| := fun t => by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (by norm_num) (abs_clamp_le c t))) ?_)
    rw [Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> simp
  have hL : Tendsto (fun t : ℝ => 1 + c * max 0 (min t 1)) atBot (𝓝 1) := by
    simpa using (tendsto_clamp_atBot c).const_add 1
  rw [prodInt_eq_exp_mul_prod (Ac := fun t => 1 + c * max 0 (min t 1)) (L := 1)
    (boundedVariationOn_add (boundedVariationOn_const 1)
      (boundedVariationOn_const_mul c boundedVariationOn_clamp))
    (continuous_const.add (continuous_clamp c)) hL (linfOfFun_apply hb)]
  norm_num [Finset.filter_singleton]

end NonVacuity

end EmpiricalProcess
