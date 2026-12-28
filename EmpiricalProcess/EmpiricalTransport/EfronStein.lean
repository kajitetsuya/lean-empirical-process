/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.RademacherLimsup
import Mathlib.Probability.Independence.InfinitePi

/-!
# The one-sided Efron–Stein inequality for square-integrable statistics

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use the Efron–Stein inequality in the form
(p. 938)
`Var Z ≤ ½ ∑ᵢ E(Z − Zᵢ)² = ∑ᵢ E(Z − Zᵢ)²₊`,
where `Z = f(X₁, …, Xₙ)` and `Zᵢ` is `f` evaluated with `Xᵢ` replaced by an independent copy
`Xᵢ'`. The library's `efronStein` (`EmpiricalProcess.Bootstrap.RademacherLimsup`) is the
form `Var f ≤ ∑ᵢ E(f − gᵢ)²` for bounded `f` and bounded `gᵢ` free of the `i`-th coordinate.
This file derives the paper's form for independent coordinates and square-integrable `f`.

## Setting

`X₀, X₁, …` are independent random elements of `𝒳`, and `f : (ℕ → 𝒳) → ℝ` depends only on
the coordinates `< n`. The coordinate `X_{n+i}` serves as the independent copy of `Xᵢ`: it is
assumed to have the law of `Xᵢ` (`hcopy`), and `Zᵢ = f(X with Xᵢ replaced by X_{n+i})`. The
coordinates `X₀, …, X_{n-1}` need not be identically distributed (this is used for the
two-sample statistic of Theorem 3.3).

## Main declarations

* `map_sample_perm`, `integral_comp_perm` — the law of an independent sequence is invariant
  under every permutation of the indices that preserves the marginal laws (`map_swap_copy`:
  the exchange of `i` and `n + i`).
* `integral_sq_sub_avgAt` — for bounded `f`, `2 E(f − Eᵢ f)² = E(f − fᵢ)²`, where `Eᵢ f`
  integrates out the `i`-th coordinate (the library's `avgAt`).
* `variance_le_half_sum` — the symmetric form `Var Z ≤ ½ ∑_{i<n} E(Z − Zᵢ)²`, bounded `f`.
* `variance_le_sum_posPart_of_bounded` and `variance_le_sum_posPart` — the one-sided form
  `Var Z ≤ ∑_{i<n} E(Zᵢ − Z)²₊` for bounded `f`, and for `f` with `E Z² < ∞`. The paper writes
  `(Z − Zᵢ)₊`; the two forms are equal by the exchange of `Xᵢ` and its copy.

`f` is not assumed symmetric; the paper's (7), `Var Z ≤ n E(Z − Z')²₊` for symmetric `f`, is
the special case in which all summands are equal.
-/

namespace EmpiricalProcess.EmpiricalTransport

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-! ### Permutation invariance of the law of an independent sequence -/

omit [IsProbabilityMeasure μ] in
/-- The law of an independent sequence is invariant under a permutation `σ` of the indices
that preserves the marginal laws. -/
theorem map_sample_perm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (σ : Equiv.Perm ℕ) (hσ : ∀ k, μ.map (X (σ k)) = μ.map (X k)) :
    μ.map (fun ω k => X (σ k) ω) = μ.map (fun ω k => X k ω) := by
  rw [(hX.precomp σ.injective).map_fun_eq_infinitePi_map (fun k => hXm (σ k)),
    hX.map_fun_eq_infinitePi_map hXm]
  congr 1
  funext k
  exact hσ k

omit [IsProbabilityMeasure μ] in
theorem integral_comp_perm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (σ : Equiv.Perm ℕ) (hσ : ∀ k, μ.map (X (σ k)) = μ.map (X k)) {Φ : (ℕ → 𝒳) → ℝ}
    (hΦ : Measurable Φ) :
    ∫ ω, Φ (fun k => X (σ k) ω) ∂μ = ∫ ω, Φ (fun k => X k ω) ∂μ := by
  have h1 : Measurable fun ω k => X (σ k) ω := measurable_pi_iff.2 fun k => hXm (σ k)
  have h2 : Measurable fun ω k => X k ω := measurable_pi_iff.2 hXm
  rw [← integral_map h1.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map h2.aemeasurable hΦ.aestronglyMeasurable, map_sample_perm hXm hX σ hσ]

omit [IsProbabilityMeasure μ] in
theorem integrable_comp_perm_iff (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (σ : Equiv.Perm ℕ) (hσ : ∀ k, μ.map (X (σ k)) = μ.map (X k)) {Φ : (ℕ → 𝒳) → ℝ}
    (hΦ : Measurable Φ) :
    Integrable (fun ω => Φ (fun k => X (σ k) ω)) μ ↔
      Integrable (fun ω => Φ (fun k => X k ω)) μ := by
  have h1 : Measurable fun ω k => X (σ k) ω := measurable_pi_iff.2 fun k => hXm (σ k)
  have h2 : Measurable fun ω k => X k ω := measurable_pi_iff.2 hXm
  have e1 := integrable_map_measure (μ := μ) hΦ.aestronglyMeasurable h1.aemeasurable
  have e2 := integrable_map_measure (μ := μ) hΦ.aestronglyMeasurable h2.aemeasurable
  rw [map_sample_perm hXm hX σ hσ] at e1
  exact e1.symm.trans e2

omit [IsProbabilityMeasure μ] in
theorem map_swap_copy {n i : ℕ} (hc : μ.map (X (n + i)) = μ.map (X i)) :
    ∀ k, μ.map (X (Equiv.swap i (n + i) k)) = μ.map (X k) := by
  intro k
  rcases eq_or_ne k i with rfl | hki
  · rw [Equiv.swap_apply_left, hc]
  rcases eq_or_ne k (n + i) with rfl | hkn
  · rw [Equiv.swap_apply_right, hc]
  · rw [Equiv.swap_apply_of_ne_of_ne hki hkn]

/-! ### The coordinate replacement and the swap -/

omit [MeasurableSpace 𝒳] in
/-- For `f` depending on the coordinates `< n` and `i < n`, evaluating at the sample with the
coordinates `i` and `n + i` exchanged is evaluating with `xᵢ` replaced by `x_{n+i}`. -/
theorem apply_swap_eq_update {n i : ℕ} (hi : i < n) {f : (ℕ → 𝒳) → ℝ}
    (hfd : DependsOn f (range n : Set ℕ)) (x : ℕ → 𝒳) :
    f (fun k => x (Equiv.swap i (n + i) k)) = f (Function.update x i (x (n + i))) := by
  refine hfd fun k hk => ?_
  have hk' : k < n := by simpa using hk
  rcases eq_or_ne k i with rfl | hki
  · simp
  · rw [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki (by omega)]

omit [MeasurableSpace 𝒳] in
theorem update_swap_eq {n i : ℕ} (hi : i < n) {f : (ℕ → 𝒳) → ℝ}
    (hfd : DependsOn f (range n : Set ℕ)) (x : ℕ → 𝒳) :
    f (Function.update (fun k => x (Equiv.swap i (n + i) k)) i
      (x (Equiv.swap i (n + i) (n + i)))) = f x := by
  refine hfd fun k hk => ?_
  have hk' : k < n := by simpa using hk
  rcases eq_or_ne k i with rfl | hki
  · simp
  · rw [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki (by omega)]

omit [MeasurableSpace 𝒳] in
theorem dependsOn_update_self_eq {n i : ℕ} (hi : i < n) {f : (ℕ → 𝒳) → ℝ}
    (hfd : DependsOn f (range n : Set ℕ)) (x : ℕ → 𝒳) (z : 𝒳) :
    f (Function.update (Function.update x (n + i) z) i z) = f (Function.update x i z) := by
  refine hfd fun k hk => ?_
  have hk' : k < n := by simpa using hk
  rcases eq_or_ne k i with rfl | hki
  · simp
  · rw [Function.update_of_ne hki, Function.update_of_ne hki,
      Function.update_of_ne (by omega : k ≠ n + i)]

theorem measurable_update_copy (n i : ℕ) :
    Measurable fun x : ℕ → 𝒳 => Function.update x i (x (n + i)) :=
  (measurable_update' (a := i)).comp (measurable_id.prodMk (measurable_pi_apply (n + i)))

/-! ### The symmetric Efron–Stein inequality for bounded statistics -/

/-- For bounded `f` of the coordinates `< n` and `i < n`,
`2 E(f − Eᵢ f)² = E(f − fᵢ)²`, where `Eᵢ f = avgAt μ X i f` integrates out the `i`-th
coordinate and `fᵢ` is `f` with `xᵢ` replaced by `x_{n+i}`. -/
theorem integral_sq_sub_avgAt (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n i : ℕ} (hi : i < n) (hc : μ.map (X (n + i)) = μ.map (X i))
    {f : (ℕ → 𝒳) → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    (hfd : DependsOn f (range n : Set ℕ)) :
    2 * ∫ ω, (f (fun k => X k ω) - avgAt μ X i f (fun k => X k ω)) ^ 2 ∂μ =
      ∫ ω, (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) ^ 2
        ∂μ := by
  classical
  set g := avgAt μ X i f with hg_def
  set fi : (ℕ → 𝒳) → ℝ := fun x => f (Function.update x i (x (n + i))) with hfi_def
  have hν : μ.map (X (n + i)) = μ.map (X i) :=
    hc
  have hgm : Measurable g := measurable_avgAt hf
  have hgC : ∀ x, |g x| ≤ C := abs_avgAt_le hfC
  have hfim : Measurable fi := hf.comp (measurable_update_copy n i)
  have hfiC : ∀ x, |fi x| ≤ C := fun x => hfC _
  have hgd : DependsOn g ((range n).erase i : Set ℕ) :=
    avgAt_dependsOn (hfd.mono (by
      intro k hk
      by_cases h : k = i
      · simp [h]
      · simp only [Set.mem_insert_iff, coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        exact Or.inr ⟨hk, h⟩))
  have hgu : ∀ x z, g (Function.update x (n + i) z) = g x := fun x z =>
    dependsOn_update_eq hgd (by simp) x z
  have hfu : ∀ x z, f (Function.update x (n + i) z) = f x := fun x z =>
    dependsOn_update_eq hfd (by simp) x z
  have hfiu : ∀ x z, fi (Function.update x (n + i) z) = f (Function.update x i z) := by
    intro x z
    simp only [fi, Function.update_self]
    exact dependsOn_update_self_eq hi hfd x z
  have hdep : ∀ Φ : (ℕ → 𝒳) → ℝ, (∀ x y, (∀ k < n + i + 1, x k = y k) → Φ x = Φ y) →
      DependsOn Φ (range (n + i + 1) : Set ℕ) := fun Φ h x y hxy =>
    h x y fun k hk => hxy k (by simpa using hk)
  have hfdep : ∀ x y : ℕ → 𝒳, (∀ k < n + i + 1, x k = y k) → f x = f y := fun x y h =>
    hfd fun k hk => h k (by simp at hk; omega)
  have hgdep : ∀ x y : ℕ → 𝒳, (∀ k < n + i + 1, x k = y k) → g x = g y := fun x y h =>
    hgd fun k hk => h k (by simp at hk; omega)
  have hfidep : ∀ x y : ℕ → 𝒳, (∀ k < n + i + 1, x k = y k) → fi x = fi y := by
    intro x y h
    simp only [fi]
    rw [h (n + i) (by omega)]
    exact hfd fun k hk => by
      have hk' : k < n := by simpa using hk
      rcases eq_or_ne k i with rfl | hki
      · simp
      · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        exact h k (by omega)
  -- the function `Φ = (f − fᵢ)²` and its average over coordinate `n + i`
  set Φ : (ℕ → 𝒳) → ℝ := fun x => (f x - fi x) ^ 2 with hΦ_def
  set Ψ : (ℕ → 𝒳) → ℝ := fun x => (fi x - g x) ^ 2 with hΨ_def
  have hΦm : Measurable Φ := (hf.sub hfim).pow_const 2
  have hΨm : Measurable Ψ := (hfim.sub hgm).pow_const 2
  have hΦC : ∀ x, |Φ x| ≤ (C + C) ^ 2 := fun x =>
    abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hfiC x))
  have hΨC : ∀ x, |Ψ x| ≤ (C + C) ^ 2 := fun x =>
    abs_sq_le_of_le (abs_sub_le_add_of_le (hfiC x) (hgC x))
  have hΦd : DependsOn Φ (range (n + i + 1) : Set ℕ) := hdep Φ fun x y h => by
    simp only [Φ, hfdep x y h, hfidep x y h]
  have hΨd : DependsOn Ψ (range (n + i + 1) : Set ℕ) := hdep Ψ fun x y h => by
    simp only [Ψ, hgdep x y h, hfidep x y h]
  have hA := integral_eq_integral_avgAt hXm hX hΦm hΦC hΦd
  have hB := integral_eq_integral_avgAt hXm hX hΨm hΨC hΨd
  -- pointwise decomposition of the average of `Φ`
  have hpt : ∀ x, avgAt μ X (n + i) Φ x = avgAt μ X (n + i) Ψ x + (g x - f x) ^ 2 := by
    intro x
    have hφm : Measurable fun z => f (Function.update x i z) := hf.comp (measurable_update x)
    have h1 : avgAt μ X (n + i) Φ x =
        ∫ z, (f (Function.update x i z) - f x) ^ 2 ∂(μ.map (X i)) := by
      simp only [avgAt, Φ, hfu, hfiu, hν]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    have h2 : avgAt μ X (n + i) Ψ x =
        ∫ z, (f (Function.update x i z) - g x) ^ 2 ∂(μ.map (X i)) := by
      simp only [avgAt, Ψ, hgu, hfiu, hν]
    have hgx : g x = ∫ z, f (Function.update x i z) ∂(μ.map (X i)) := rfl
    rw [h1, h2, integral_sub_sq_eq hφm (fun z => hfC _) (f x), ← hgx]
  have hsplit : ∫ ω, Φ (fun k => X k ω) ∂μ =
      ∫ ω, Ψ (fun k => X k ω) ∂μ + ∫ ω, (g (fun k => X k ω) - f (fun k => X k ω)) ^ 2 ∂μ := by
    rw [hA, hB, ← integral_add]
    · exact integral_congr_ae (Eventually.of_forall fun ω => hpt _)
    · exact integrable_comp_sample hXm (measurable_avgAt hΨm) (abs_avgAt_le hΨC)
    · exact integrable_comp_sample hXm ((hgm.sub hf).pow_const 2) fun x =>
        abs_sq_le_of_le (abs_sub_le_add_of_le (hgC x) (hfC x))
  -- the swap of `i` and `n + i`
  have hswap : ∫ ω, Ψ (fun k => X k ω) ∂μ =
      ∫ ω, (f (fun k => X k ω) - g (fun k => X k ω)) ^ 2 ∂μ := by
    rw [← integral_comp_perm hXm hX (Equiv.swap i (n + i)) (map_swap_copy hc) hΨm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Ψ, fi]
    rw [update_swap_eq hi hfd (fun k => X k ω)]
    congr 2
    exact hgd fun k hk => by
      simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio,
        Set.mem_singleton_iff] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.2 (by omega)]
  have hΦeq : ∫ ω, Φ (fun k => X k ω) ∂μ =
      ∫ ω, (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) ^ 2
        ∂μ := rfl
  rw [← hΦeq, hsplit, hswap]
  have : ∀ ω, (g (fun k => X k ω) - f (fun k => X k ω)) ^ 2 =
      (f (fun k => X k ω) - g (fun k => X k ω)) ^ 2 := fun ω => by ring
  simp_rw [this]
  ring

/-- **Efron–Stein inequality, symmetric form** (del Barrio and Loubes (2019), p. 938, first
display): for independent `X₀, X₁, …` with `X_{n+i}` distributed as `Xᵢ` (`i < n`) and
bounded measurable `f` of the coordinates `< n`,
`Var f(X) ≤ ½ ∑_{i<n} E(f(X) − f(X with Xᵢ replaced by X_{n+i}))²`. -/
theorem variance_le_half_sum (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n : ℕ} (hcopy : ∀ i < n, μ.map (X (n + i)) = μ.map (X i)) {f : (ℕ → 𝒳) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hfd : DependsOn f (range n : Set ℕ)) :
    ∫ ω, (f (fun k => X k ω) - ∫ ω', f (fun k => X k ω') ∂μ) ^ 2 ∂μ ≤
      2⁻¹ * ∑ i ∈ range n,
        ∫ ω, (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) ^ 2
          ∂μ := by
  have hES := efronStein hXm hX n f (fun i => avgAt μ X i f) C hf hfC hfd
    (fun i => measurable_avgAt hf) (fun i => abs_avgAt_le hfC) (fun i hi =>
      avgAt_dependsOn (hfd.mono (by
        intro k hk
        by_cases h : k = i
        · simp [h]
        · simp only [Set.mem_insert_iff, coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
          exact Or.inr ⟨hk, h⟩)))
  refine hES.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← integral_sq_sub_avgAt hXm hX (mem_range.1 hi) (hcopy i (mem_range.1 hi)) hf hfC hfd]
  ring

/-! ### The one-sided form -/

theorem sq_eq_sq_max_add_sq_max (a : ℝ) : a ^ 2 = max a 0 ^ 2 + max (-a) 0 ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

omit [IsProbabilityMeasure μ] in
/-- The square of the positive part of `fᵢ − f` and of `f − fᵢ` have equal expectations. -/
theorem integral_sq_max_sub_comm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n i : ℕ} (hi : i < n) (hc : μ.map (X (n + i)) = μ.map (X i))
    {f : (ℕ → 𝒳) → ℝ} (hf : Measurable f) (hfd : DependsOn f (range n : Set ℕ)) :
    ∫ ω, max (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) 0 ^ 2
      ∂μ =
    ∫ ω, max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2
      ∂μ := by
  have hfim : Measurable fun x : ℕ → 𝒳 => f (Function.update x i (x (n + i))) :=
    hf.comp (measurable_update_copy n i)
  have hm : Measurable fun x : ℕ → 𝒳 =>
      max (f (Function.update x i (x (n + i))) - f x) 0 ^ 2 :=
    ((hfim.sub hf).max measurable_const).pow_const 2
  rw [← integral_comp_perm hXm hX (Equiv.swap i (n + i)) (map_swap_copy hc) hm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [update_swap_eq hi hfd (fun k => X k ω), apply_swap_eq_update hi hfd (fun k => X k ω)]

/-- **Efron–Stein inequality, one-sided form, bounded `f`**:
`Var f(X) ≤ ∑_{i<n} E(f(X with Xᵢ replaced by X_{n+i}) − f(X))²₊`. -/
theorem variance_le_sum_posPart_of_bounded (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n : ℕ} (hcopy : ∀ i < n, μ.map (X (n + i)) = μ.map (X i)) {f : (ℕ → 𝒳) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hfd : DependsOn f (range n : Set ℕ)) :
    ∫ ω, (f (fun k => X k ω) - ∫ ω', f (fun k => X k ω') ∂μ) ^ 2 ∂μ ≤
      ∑ i ∈ range n, ∫ ω,
        max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2
          ∂μ := by
  refine (variance_le_half_sum hXm hX hcopy hf hfC hfd).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have hfim : Measurable fun x : ℕ → 𝒳 => f (Function.update x i (x (n + i))) :=
    hf.comp (measurable_update_copy n i)
  have hb : ∀ x : ℕ → 𝒳, |f (Function.update x i (x (n + i))) - f x| ≤ C + C := fun x =>
    abs_sub_le_add_of_le (hfC _) (hfC _)
  have i1 : Integrable (fun ω => max (f (fun k => X k ω) -
      f (Function.update (fun k => X k ω) i (X (n + i) ω))) 0 ^ 2) μ :=
    integrable_comp_sample (Φ := fun x => max (f x - f (Function.update x i (x (n + i)))) 0 ^ 2)
      hXm (((hf.sub hfim).max measurable_const).pow_const 2) (C := (C + C) ^ 2) fun x => by
        refine abs_sq_le_of_le ?_
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ((le_abs_self _).trans ?_) (by linarith [abs_nonneg (f x), hfC x])
        rw [abs_sub_comm]
        exact hb x
  have i2 : Integrable (fun ω => max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) -
      f (fun k => X k ω)) 0 ^ 2) μ :=
    integrable_comp_sample (Φ := fun x => max (f (Function.update x i (x (n + i))) - f x) 0 ^ 2)
      hXm (((hfim.sub hf).max measurable_const).pow_const 2) (C := (C + C) ^ 2) fun x => by
        refine abs_sq_le_of_le ?_
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hb x)) (by linarith [abs_nonneg (f x), hfC x])
  have hsplit : ∀ ω, (f (fun k => X k ω) -
      f (Function.update (fun k => X k ω) i (X (n + i) ω))) ^ 2 =
      max (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) 0 ^ 2 +
      max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2 :=
    fun ω => by rw [sq_eq_sq_max_add_sq_max, neg_sub]
  simp_rw [hsplit]
  rw [integral_add i1 i2, integral_sq_max_sub_comm hXm hX hi' (hcopy i hi') hf hfd]
  ring

/-! ### Extension to square-integrable statistics by truncation -/

/-- Symmetric truncation `max (−M) (min a M)` (library's own). -/
def symmClamp (M a : ℝ) : ℝ := max (-M) (min a M)

theorem abs_symmClamp_le {M : ℝ} (hM : 0 ≤ M) (a : ℝ) : |symmClamp M a| ≤ M := by
  simp only [symmClamp, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem abs_symmClamp_le_abs {M : ℝ} (hM : 0 ≤ M) (a : ℝ) : |symmClamp M a| ≤ |a| := by
  simp only [symmClamp, abs_le]
  constructor
  · exact le_max_of_le_right (le_min (neg_abs_le a) (by linarith [abs_nonneg a]))
  · exact max_le (by linarith [abs_nonneg a]) ((min_le_left _ _).trans (le_abs_self a))

theorem symmClamp_eq_self {M a : ℝ} (h : |a| ≤ M) : symmClamp M a = a := by
  rw [abs_le] at h
  simp only [symmClamp, min_eq_left h.2, max_eq_right h.1]

theorem symmClamp_mono (M : ℝ) : Monotone (symmClamp M) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem symmClamp_sub_le (M : ℝ) {a b : ℝ} (h : a ≤ b) :
    symmClamp M b - symmClamp M a ≤ b - a := by
  simp only [symmClamp, max_def, min_def]
  split_ifs <;> linarith

theorem max_symmClamp_sub_le (M a b : ℝ) :
    max (symmClamp M b - symmClamp M a) 0 ≤ max (b - a) 0 := by
  rcases le_total a b with h | h
  · exact max_le_max (symmClamp_sub_le M h) le_rfl
  · have : symmClamp M b - symmClamp M a ≤ 0 := by linarith [symmClamp_mono M h]
    rw [max_eq_right this]
    exact le_max_right _ _

theorem measurable_symmClamp (M : ℝ) : Measurable (symmClamp M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `∫ (u − ∫ u)² = ∫ u² − (∫ u)²` for square-integrable `u`. -/
theorem integral_sub_integral_sq_eq {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    ∫ ω, (u ω - ∫ ω', u ω' ∂μ) ^ 2 ∂μ = ∫ ω, u ω ^ 2 ∂μ - (∫ ω, u ω ∂μ) ^ 2 := by
  rw [← variance_eq_integral hu.aestronglyMeasurable.aemeasurable, variance_eq_sub hu]
  simp [Pi.pow_apply]

/-- Truncation is continuous for the variance: for square-integrable `u`,
`Var(symmClamp M u) → Var u` as `M → ∞`. -/
theorem tendsto_variance_symmClamp {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    Tendsto (fun M : ℕ => ∫ ω, (symmClamp M (u ω) - ∫ ω', symmClamp M (u ω') ∂μ) ^ 2 ∂μ)
      atTop (𝓝 (∫ ω, (u ω - ∫ ω', u ω' ∂μ) ^ 2 ∂μ)) := by
  have hum := hu.aestronglyMeasurable
  have hcm : ∀ M : ℕ, AEStronglyMeasurable (fun ω => symmClamp M (u ω)) μ := fun M =>
    (measurable_symmClamp _).comp_aemeasurable hum.aemeasurable |>.aestronglyMeasurable
  have hcL : ∀ M : ℕ, MemLp (fun ω => symmClamp M (u ω)) 2 μ := fun M =>
    MemLp.of_bound (hcm M) M (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_symmClamp_le (Nat.cast_nonneg M) (u ω))
  simp_rw [integral_sub_integral_sq_eq (hcL _), integral_sub_integral_sq_eq hu]
  have hlim : ∀ ω, Tendsto (fun M : ℕ => symmClamp M (u ω)) atTop (𝓝 (u ω)) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|u ω|⌉₊] with M hM
    exact (symmClamp_eq_self ((Nat.le_ceil _).trans (by exact_mod_cast hM))).symm
  have h1 : Tendsto (fun M : ℕ => ∫ ω, symmClamp M (u ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, u ω ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => u ω ^ 2)
      (fun M => (hcm M).pow 2) hu.integrable_sq (fun M => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => (hlim ω).pow 2)
    rw [Real.norm_eq_abs, abs_pow, ← sq_abs (u ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_symmClamp_le_abs (Nat.cast_nonneg M) _) 2
  have h2 : Tendsto (fun M : ℕ => ∫ ω, symmClamp M (u ω) ∂μ) atTop (𝓝 (∫ ω, u ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |u ω|)
      hcm (hu.integrable one_le_two).abs (fun M => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall hlim)
    rw [Real.norm_eq_abs]
    exact abs_symmClamp_le_abs (Nat.cast_nonneg M) _
  exact h1.sub (h2.pow 2)

omit [IsProbabilityMeasure μ] in
/-- For `E f(X)² < ∞`, the squared positive part of `f(X with Xᵢ replaced by X_{n+i}) − f(X)` is
integrable. -/
theorem integrable_sq_max_update_sub (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n i : ℕ} (hi' : i < n) (hc : μ.map (X (n + i)) = μ.map (X i)) {f : (ℕ → 𝒳) → ℝ}
    (hf : Measurable f) (hfd : DependsOn f (range n : Set ℕ))
    (hf2 : Integrable (fun ω => f (fun k => X k ω) ^ 2) μ) :
    Integrable (fun ω => max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) -
      f (fun k => X k ω)) 0 ^ 2) μ := by
  have hsample : Measurable fun ω k => X k ω := measurable_pi_iff.2 hXm
  have hfim : Measurable fun x : ℕ → 𝒳 => f (Function.update x i (x (n + i))) :=
    hf.comp (measurable_update_copy n i)
  have hfi2 : Integrable (fun ω => f (Function.update (fun k => X k ω) i (X (n + i) ω)) ^ 2)
      μ := by
    have := (integrable_comp_perm_iff hXm hX (Equiv.swap i (n + i)) (map_swap_copy hc)
      (hf.pow_const 2)).2 hf2
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [apply_swap_eq_update hi' hfd (fun k => X k ω)]
  refine ((hfi2.add hf2).const_mul 2).mono'
    (((hfim.sub hf).max measurable_const).pow_const 2 |>.comp hsample).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  set a := f (Function.update (fun k => X k ω) i (X (n + i) ω))
  set b := f (fun k => X k ω)
  simp only [Real.norm_eq_abs, abs_pow, sq_abs, Pi.add_apply]
  show max (a - b) 0 ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)
  have h0 : max (a - b) 0 ^ 2 ≤ (a - b) ^ 2 := by
    rcases le_total 0 (a - b) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      nlinarith
  nlinarith [sq_nonneg (a + b)]

/-- **Efron–Stein inequality, one-sided form** (del Barrio and Loubes (2019), p. 938, first
display, in the form `Var Z ≤ ∑ᵢ E(Zᵢ − Z)²₊`): for independent `X₀, X₁, …` with `X_{n+i}`
distributed as `Xᵢ` (`i < n`) and measurable `f` of the coordinates `< n` with `E f(X)² < ∞`,
`Var f(X) ≤ ∑_{i<n} E(f(X with Xᵢ replaced by X_{n+i}) − f(X))²₊`.
The right side is finite: each summand is at most `4 E f(X)²`. -/
theorem variance_le_sum_posPart (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n : ℕ} (hcopy : ∀ i < n, μ.map (X (n + i)) = μ.map (X i)) {f : (ℕ → 𝒳) → ℝ}
    (hf : Measurable f) (hfd : DependsOn f (range n : Set ℕ))
    (hf2 : Integrable (fun ω => f (fun k => X k ω) ^ 2) μ) :
    ∫ ω, (f (fun k => X k ω) - ∫ ω', f (fun k => X k ω') ∂μ) ^ 2 ∂μ ≤
      ∑ i ∈ range n, ∫ ω,
        max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2
          ∂μ := by
  have hsample : Measurable fun ω k => X k ω := measurable_pi_iff.2 hXm
  have hfL : MemLp (fun ω => f (fun k => X k ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (hf.comp hsample).aestronglyMeasurable).2 hf2
  have hRi : ∀ i ∈ range n, Integrable (fun ω => max (f (Function.update (fun k => X k ω) i
      (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2) μ := fun i hi =>
    integrable_sq_max_update_sub hXm hX (mem_range.1 hi) (hcopy i (mem_range.1 hi)) hf hfd hf2
  -- the truncated statistics
  have hM : ∀ M : ℕ, ∫ ω, (symmClamp M (f (fun k => X k ω)) -
      ∫ ω', symmClamp M (f (fun k => X k ω')) ∂μ) ^ 2 ∂μ ≤
      ∑ i ∈ range n, ∫ ω,
        max (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) 0 ^ 2
          ∂μ := by
    intro M
    have h := variance_le_sum_posPart_of_bounded hXm hX hcopy
      (f := fun x => symmClamp M (f x)) ((measurable_symmClamp _).comp hf) (C := M)
      (fun x => abs_symmClamp_le (Nat.cast_nonneg M) _)
      (fun x y hxy => by simp only [hfd hxy])
    refine h.trans (sum_le_sum fun i hi => integral_mono ?_ (hRi i hi) fun ω => ?_)
    · refine integrable_comp_sample hXm (Φ := fun x => max (symmClamp M
        (f (Function.update x i (x (n + i)))) - symmClamp M (f x)) 0 ^ 2) ?_ (C := (M + M) ^ 2)
        fun x => ?_
      · exact ((((measurable_symmClamp _).comp (hf.comp (measurable_update_copy n i))).sub
          ((measurable_symmClamp _).comp hf)).max measurable_const).pow_const 2
      · refine abs_sq_le_of_le ?_
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ((le_abs_self _).trans (abs_sub_le_add_of_le
          (abs_symmClamp_le (Nat.cast_nonneg M) _) (abs_symmClamp_le (Nat.cast_nonneg M) _)))
          (by positivity)
    · exact pow_le_pow_left₀ (le_max_right _ _) (max_symmClamp_sub_le _ _ _) 2
  exact le_of_tendsto' (tendsto_variance_symmClamp hfL) hM

end EmpiricalProcess.EmpiricalTransport
