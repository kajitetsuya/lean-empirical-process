/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyMethod
import EmpiricalProcess.Statistics.ModelSelection
import EmpiricalProcess.Bracketing.Mgf

/-!
# Talagrand's inequality (Theorem 2.15.5) from Proposition 2.15.12

van der Vaart and Wellner (2023), §2.15.2, Theorem 2.15.5 and its proof (printed pp. 366–367).

## Main results

* `selfBoundingHyp_finite`: the verification, in the proof of **Theorem 2.15.5**, that
  `T = maxₖ ∑ᵢ gₖ(Xᵢ)`, `Tᵢ = maxₖ ∑_{j ≠ i} gₖ(Xⱼ)` and `Sᵢ = g_{k(i)}(Xᵢ)` (`k(i)` the first
  maximizer in `Tᵢ`, chosen measurably through `argmaxIdx`) satisfy the hypotheses of
  Proposition 2.15.12 with `u = 1`, for a finite class of bounded functions with `Pg = 0`,
  `g ≤ 1`.
* `measureReal_iSup_empProc_ge_le_finite`: Theorem 2.15.5 for finite classes of bounded
  functions; `measure_iSup_empProc_ge_le_finite`: for finite classes in `L₂(P)`, by truncation
  from below (`max(f, −M)` keeps `f − Pf ≤ b` and does not increase the variance) and
  dominated convergence.
* `measure_iSup_empProc_ge_le`: **Theorem 2.15.5** for countable classes in `L₂(P)`, with a
  general range bound `b > 0` (book: `b = 1`) and any `w ≥ w_n`, `w > 0`:
  `Pⁿ(sup_F 𝔾ₙ f − E sup_F 𝔾ₙ f ≥ t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))`.
* `measure_iSup_abs_empProc_ge_le`: the second assertion of Theorem 2.15.5 (`‖𝔾ₙ‖_F`, when
  `|f − Pf| ≤ b`), via `F ∪ (−F)`.
* `measure_iSup_empProc_ge_le_of_pointwiseSeparable`: an extension of Theorem 2.15.5 (stated in
  the book for countable classes) to classes that are pointwise separable (§2.3.3) through a
  countable subclass, with the possibly nonmeasurable event measured by the outer measure.
* `bousquetBound`: the hypothesis `Talagrand.BousquetBound P n` holds for every `P` and `n`;
  `talagrandSimplifiedBound`: so does `ModelSelection.TalagrandSimplifiedBound P n` (Lemma
  2.15.10). Every result of the library stated under either hypothesis is therefore
  unconditional.

## Proof of the reduction steps

The book reduces to finite classes and to `Pf = 0` (p. 366). Here: centering and scaling
`gₖ = (fₖ − Pfₖ)/b`; the suprema over initial segments of an enumeration of a countable class
increase to the full supremum (monotone convergence for the means; the bound for the segments
holds with the same `w`, since the means increase); the event `{sup − E sup ≥ t}` is contained
in the `liminf` of the events for the segments at any level `s < t`, and `s ↑ t` by continuity of
the bound. Members unbounded below are truncated at `−M` and `M → ∞`, with `w` replaced by
`max(w, w_n(M)) → w`.

## Not formalized

The `ψ` form of the bound is in `EmpiricalProcess.Probability.TalagrandForms`. The book states
Theorem 2.15.5 for countable classes only; the extension to pointwise separable classes here
goes beyond it.
-/

namespace EmpiricalProcess.TalagrandProof

open MeasureTheory ProbabilityTheory Real Set Filter Topology EntropyMethod

/-! ### A measurable argmax over a finite index set -/

section Argmax

variable {K : ℕ}

/-- The smallest index in `Fin (K + 1)` at which `a` attains its maximum. -/
noncomputable def argmaxIdx (a : Fin (K + 1) → ℝ) : Fin (K + 1) :=
  (Finset.univ.filter fun k => ∀ j, a j ≤ a k).min' (by
    obtain ⟨k, hk⟩ := Finite.exists_max a
    exact ⟨k, by simp [hk]⟩)

/-- `argmaxIdx a` attains the maximum of `a`. -/
theorem le_argmaxIdx (a : Fin (K + 1) → ℝ) (j : Fin (K + 1)) : a j ≤ a (argmaxIdx a) := by
  have h := Finset.min'_mem (Finset.univ.filter fun k => ∀ j, a j ≤ a k) (by
    obtain ⟨k, hk⟩ := Finite.exists_max a
    exact ⟨k, by simp [hk]⟩)
  exact (Finset.mem_filter.1 h).2 j

/-- Characterization of `argmaxIdx a` as the first maximizer. -/
theorem argmaxIdx_eq_iff (a : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    argmaxIdx a = k ↔ (∀ j, a j ≤ a k) ∧ ∀ k', k' < k → ∃ j, a k' < a j := by
  constructor
  · rintro rfl
    refine ⟨le_argmaxIdx a, fun k' hk' => ?_⟩
    by_contra hcon
    push Not at hcon
    have : argmaxIdx a ≤ k' := Finset.min'_le _ _ (by simp [hcon])
    exact absurd hk' (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp [h1])
    · by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := h2 _ hlt
      exact absurd (le_argmaxIdx a j) (not_le.2 hj)

/-- The first maximizer of finitely many measurable functions is measurable. -/
theorem measurable_argmaxIdx {Ω : Type*} [MeasurableSpace Ω] {a : Fin (K + 1) → Ω → ℝ}
    (ha : ∀ k, Measurable (a k)) : Measurable fun ω => argmaxIdx fun k => a k ω := by
  refine measurable_to_countable' fun k => ?_
  have : (fun ω => argmaxIdx fun k => a k ω) ⁻¹' {k} =
      {ω | (∀ j, a j ω ≤ a k ω) ∧ ∀ k', k' < k → ∃ j, a k' ω < a j ω} := by
    ext ω; simp [argmaxIdx_eq_iff]
  rw [this]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.forall fun j => measurableSet_setOfPred.1 (measurableSet_le (ha j) (ha k))
  · refine Measurable.forall fun k' => Measurable.imp measurable_const ?_
    exact Measurable.exists fun j => measurableSet_setOfPred.1 (measurableSet_lt (ha k') (ha j))

end Argmax

/-- `|⨆ₖ aₖ| ≤ B` when every `|aₖ| ≤ B` (finite nonempty index). -/
theorem abs_iSup_le {ι : Type*} [Finite ι] [Nonempty ι] {a : ι → ℝ} {B : ℝ}
    (h : ∀ k, |a k| ≤ B) : |⨆ k, a k| ≤ B := by
  obtain ⟨k0, hk0⟩ := exists_eq_ciSup_of_finite (f := a)
  rw [← hk0]; exact h k0

/-- Changing one coordinate of a tuple changes its sum by the difference. -/
theorem sum_update_eq_sum_sub_add {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (b : ℝ) :
    ∑ j, Function.update f i b j = ∑ j, f j - f i + b := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  ring

/-! ### Theorem 2.15.5 for finite classes -/

section Finite

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n K : ℕ}

/-- The verification of the hypotheses of Proposition 2.15.12 in the proof of
**Theorem 2.15.5** (pp. 366–367): for a finite class `g₀, …, g_K` of measurable bounded functions
with `P gₖ = 0`, `gₖ ≤ 1` and `P gₖ² ≤ s²`, the variables `T = maxₖ ∑ᵢ gₖ(Xᵢ)`,
`Tᵢ = maxₖ ∑_{j ≠ i} gₖ(Xⱼ)`, `Sᵢ = g_{k(i)}(Xᵢ)` (`k(i)` the first maximizer in `Tᵢ`) satisfy
`SelfBoundingHyp` with `u = 1` and `σ² = n s²`. -/
theorem selfBoundingHyp_finite {g : Fin (K + 1) → 𝒳 → ℝ} (hgm : ∀ k, Measurable (g k))
    {C : ℝ} (hgC : ∀ k x, |g k x| ≤ C) (hg0 : ∀ k, ∫ x, g k x ∂P = 0) (hg1 : ∀ k x, g k x ≤ 1)
    {s2 : ℝ} (hgs : ∀ k, ∫ x, g k x ^ 2 ∂P ≤ s2) :
    SelfBoundingHyp (fun _ : Fin n => P) (fun y => ⨆ k, ∑ i, g k (y i))
      (fun i y => ⨆ k, (∑ j, g k (y j) - g k (y i)))
      (fun i y => g (argmaxIdx fun k => ∑ j, g k (y j) - g k (y i)) (y i)) 1 (n * s2) := by
  classical
  set a : Fin n → Fin (K + 1) → (Fin n → 𝒳) → ℝ := fun i k y => ∑ j, g k (y j) - g k (y i)
    with ha
  have ham : ∀ i k, Measurable (a i k) := fun i k =>
    (Finset.measurable_sum _ fun j _ => (hgm k).comp (measurable_pi_apply j)).sub
      ((hgm k).comp (measurable_pi_apply i))
  have hsm : ∀ k, Measurable fun y : Fin n → 𝒳 => ∑ i, g k (y i) := fun k =>
    Finset.measurable_sum _ fun j _ => (hgm k).comp (measurable_pi_apply j)
  have hsum_abs : ∀ k (y : Fin n → 𝒳), |∑ i, g k (y i)| ≤ n * C := fun k y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |g k (y i)| ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => hgC k _
      _ = n * C := by simp
  have ha_abs : ∀ i k y, |a i k y| ≤ n * C + C := fun i k y =>
    (abs_sub _ _).trans (add_le_add (hsum_abs k y) (hgC k _))
  -- invariance under changing the `i`-th coordinate
  have ha_upd : ∀ i k y b, a i k (Function.update y i b) = a i k y := fun i k y b => by
    simp only [ha, Function.update_self]
    have : (fun j => g k (Function.update y i b j)) = Function.update (fun j => g k (y j)) i
        (g k b) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this, sum_update_eq_sum_sub_add]
    ring
  set idx : Fin n → (Fin n → 𝒳) → Fin (K + 1) := fun i y => argmaxIdx fun k => a i k y
    with hidx
  have hidx_upd : ∀ i y b, idx i (Function.update y i b) = idx i y := fun i y b => by
    simp only [hidx, ha_upd]
  have hidx_m : ∀ i, Measurable (idx i) := fun i => measurable_argmaxIdx (ham i)
  have hTi_eq : ∀ i y, (⨆ k, a i k y) = a i (idx i y) y := fun i y =>
    le_antisymm (ciSup_le fun k => le_argmaxIdx (fun k => a i k y) k)
      (le_ciSup (Finite.bddAbove_range fun k => a i k y) (idx i y))
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure P
  have hgC0 : 0 ≤ C := (abs_nonneg _).trans (hgC 0 (Classical.arbitrary 𝒳))
  have hgg : Measurable fun p : Fin (K + 1) × 𝒳 => g p.1 p.2 :=
    measurable_from_prod_countable_right fun k => hgm k
  refine
    { bm_T := ⟨Measurable.iSup hsm, n * C, fun y => abs_iSup_le fun k => hsum_abs k y⟩
      bm_Ti := fun i => ⟨Measurable.iSup (ham i), n * C + C, fun y =>
        abs_iSup_le fun k => ha_abs i k y⟩
      bm_S := fun i => ⟨hgg.comp ((hidx_m i).prodMk (measurable_pi_apply i)), C,
        fun y => hgC _ _⟩
      Ti_update := fun i y b => ?_
      S_le := fun i y => ?_
      sub_le_one := fun i y => ?_
      coordInt_S_nonneg := fun i y => ?_
      S_le_u := fun i y => hg1 _ _
      u_nonneg := zero_le_one
      sum_le := fun y => ?_
      sum_coordInt_sq_le := fun y => ?_ }
  · show (⨆ k, a i k (Function.update y i b)) = ⨆ k, a i k y
    simp only [ha_upd]
  · show g (idx i y) (y i) ≤ (⨆ k, ∑ j, g k (y j)) - ⨆ k, a i k y
    rw [hTi_eq]
    have := le_ciSup (Finite.bddAbove_range fun k => ∑ j, g k (y j)) (idx i y)
    simp only [ha]
    linarith
  · show (⨆ k, ∑ j, g k (y j)) - (⨆ k, a i k y) ≤ 1
    obtain ⟨k0, hk0⟩ := exists_eq_ciSup_of_finite (f := fun k => ∑ j, g k (y j))
    have := le_ciSup (Finite.bddAbove_range fun k => a i k y) k0
    rw [← hk0]
    simp only [ha] at this
    linarith [hg1 k0 (y i)]
  · show 0 ≤ ∫ b, g (idx i (Function.update y i b)) (Function.update y i b i) ∂P
    simp only [hidx_upd, Function.update_self, hg0, le_refl]
  · show ∑ i, ((⨆ k, ∑ j, g k (y j)) - ⨆ k, a i k y) ≤ ⨆ k, ∑ j, g k (y j)
    obtain ⟨k0, hk0⟩ := exists_eq_ciSup_of_finite (f := fun k => ∑ j, g k (y j))
    have h1 : ∀ i, (∑ j, g k0 (y j)) - g k0 (y i) ≤ ⨆ k, a i k y := fun i =>
      le_ciSup (Finite.bddAbove_range fun k => a i k y) k0
    rw [← hk0]
    calc ∑ i, ((∑ j, g k0 (y j)) - ⨆ k, a i k y) ≤ ∑ i, g k0 (y i) :=
          Finset.sum_le_sum fun i _ => by linarith [h1 i]
      _ = _ := rfl
  · show ∑ i, ∫ b, g (idx i (Function.update y i b)) (Function.update y i b i) ^ 2 ∂P ≤ n * s2
    simp only [hidx_upd, Function.update_self]
    calc ∑ i, ∫ b, g (idx i y) b ^ 2 ∂P ≤ ∑ _i : Fin n, s2 :=
          Finset.sum_le_sum fun i _ => hgs _
      _ = n * s2 := by simp

/-- **Theorem 2.15.5** (Bousquet–Talagrand inequality, p. 366) for a finite class of bounded
measurable functions `f₀, …, f_K`, with a general range bound `b > 0` (book: `b = 1`) and any
`w ≥ w_n = σ² + 2b n^{−1/2} E supₖ 𝔾ₙ fₖ` (`w > 0`): for `n ≥ 1` and `t ≥ 0`,
`Pⁿ(supₖ 𝔾ₙ fₖ ≥ E supₖ 𝔾ₙ fₖ + t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))`. Proof as in the book:
Proposition 2.15.12 applied to `T = maxₖ ∑ᵢ (fₖ(Xᵢ) − Pfₖ)/b` with `u = 1`. -/
theorem measureReal_iSup_empProc_ge_le_finite {f : Fin (K + 1) → 𝒳 → ℝ}
    (hfm : ∀ k, Measurable (f k)) {C : ℝ} (hfC : ∀ k x, |f k x| ≤ C) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ k x, f k x - ∫ z, f k z ∂P ≤ b) (hvar : ∀ k, variance (f k) P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ k, empProc P (f k) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real
      {y | (∫ y', (⨆ k, empProc P (f k) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ k, empProc P (f k) y} ≤
      exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w))) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  set sn := √(n : ℝ) with hsn_def
  set g : Fin (K + 1) → 𝒳 → ℝ := fun k x => (f k x - ∫ z, f k z ∂P) / b with hg
  have hfi : ∀ k, Integrable (f k) P := fun k => integrable_of_measurable_abs_le (hfm k) (hfC k)
  have hPf : ∀ k, |∫ z, f k z ∂P| ≤ C := fun k => by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := C) (f := f k)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfC k x)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have hgm : ∀ k, Measurable (g k) := fun k => ((hfm k).sub measurable_const).div_const b
  have hgC : ∀ k x, |g k x| ≤ (C + C) / b := fun k x => by
    simp only [hg, abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hfC k x) (hPf k)))
      hb.le
  have hg0 : ∀ k, ∫ x, g k x ∂P = 0 := fun k => by
    simp only [hg]
    rw [integral_div, integral_sub (hfi k) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, zero_div]
  have hg1 : ∀ k x, g k x ≤ 1 := fun k x => by
    simp only [hg]; rw [div_le_one hb]; exact hFb k x
  have hgs : ∀ k, ∫ x, g k x ^ 2 ∂P ≤ σ2 / b ^ 2 := fun k => by
    simp only [hg, div_pow]
    rw [integral_div, ← variance_eq_integral (hfm k).aemeasurable]
    exact div_le_div_of_nonneg_right (hvar k) (by positivity)
  have h := selfBoundingHyp_finite (n := n) hgm hgC hg0 hg1 hgs
  -- `T = (√n/b) supₖ 𝔾ₙ fₖ`
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ k, empProc P (f k) y with hZ
  have hsum : ∀ k (y : Fin n → 𝒳), ∑ i, g k (y i) = √n / b * empProc P (f k) y := fun k y => by
    simp only [hg, empProc, ← Finset.sum_div]
    field_simp
  have hT : ∀ y : Fin n → 𝒳, (⨆ k, ∑ i, g k (y i)) = √n / b * Z y := fun y => by
    simp only [hsum, hZ]
    rw [Real.mul_iSup_of_nonneg (by positivity)]
  set T : (Fin n → 𝒳) → ℝ := fun y => ⨆ k, ∑ i, g k (y i) with hTdef
  have hTZ : T = fun y => √n / b * Z y := funext hT
  have hET : ∫ y, T y ∂μ = √n / b * ∫ y, Z y ∂μ := by rw [hTZ, integral_const_mul]
  set m := ∫ y, Z y ∂μ with hm
  -- the Laplace transform bound with `v ≤ V = nw/b²`
  set V := n * w / b ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hvV : (1 + 1) * ∫ y, T y ∂μ + n * (σ2 / b ^ 2) ≤ V := by
    rw [hET, hV]
    have : (1 + 1) * (√n / b * m) + n * (σ2 / b ^ 2) =
        n / b ^ 2 * (σ2 + 2 * b * (√n)⁻¹ * m) := by
      field_simp
      rw [← hsn2, Real.sqrt_sq hsn.le]
      ring
    rw [this, show (n : ℝ) * w / b ^ 2 = n / b ^ 2 * w by ring]
    exact mul_le_mul_of_nonneg_left hwn (by positivity)
  have hmgf : ∀ θ, 0 ≤ θ → mgf (fun y => T y - ∫ y', T y' ∂μ) μ θ ≤
      exp (V * (exp θ - 1 - θ)) := fun θ hθ => by
    refine (h.mgf_le hθ).trans (exp_le_exp.2 ?_)
    have hψ : 0 ≤ exp θ - 1 - θ := by have := Real.add_one_le_exp θ; linarith
    exact mul_le_mul_of_nonneg_right hvV hψ
  have hint : ∀ θ, Integrable (fun y => exp (θ * (T y - ∫ y', T y' ∂μ))) μ := fun θ =>
    (((IsBoundedMeasurable.const θ).mul (h.bm_T.sub (IsBoundedMeasurable.const _))).exp).integrable
  have hs : 0 ≤ √n / b * t := by positivity
  have key := measureReal_ge_le_of_mgf_le hint hV0 hmgf hs
  have hset : {y | m + t ≤ Z y} = {y | √n / b * t ≤ T y - ∫ y', T y' ∂μ} := by
    ext y
    simp only [mem_ofPred_eq, hET]
    rw [hTZ]
    simp only
    rw [← mul_sub, mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < sn / b)]
    constructor <;> intro hy <;> linarith
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 3
  rw [hV]
  field_simp
  rw [← hsn2, Real.sqrt_sq hsn.le]
  ring

end Finite

/-! ### Theorem 2.15.5 for countable classes of bounded functions -/

section Countable

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- If `f − Pf ≤ b`, then `𝔾ₙ f ≤ √n b`. -/
theorem empProc_le_of_sub_le {f : 𝒳 → ℝ} {b : ℝ} (hf : ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (y : Fin n → 𝒳) : empProc P f y ≤ √n * b := by
  unfold empProc
  have h1 : ∑ i, (f (y i) - ∫ z, f z ∂P) ≤ n * b := by
    calc ∑ i, (f (y i) - ∫ z, f z ∂P) ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => hf _
      _ = n * b := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [inv_mul_le_iff₀ hsn]
  calc _ ≤ (n : ℝ) * b := h1
    _ = √n * (√n * b) := by rw [← mul_assoc, hsn2]

/-- The function `t ↦ exp(−c h(1 + at))` is continuous on `t ≥ 0` for `a ≥ 0`. -/
theorem continuousAt_exp_bennettH {c a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ContinuousAt (fun s => exp (-c * Talagrand.bennettH (1 + a * s))) t := by
  have h1 : (1 + a * t) ≠ 0 := by have : 0 ≤ a * t := mul_nonneg ha ht; linarith
  unfold Talagrand.bennettH
  have hlin : ContinuousAt (fun s => 1 + a * s) t := by fun_prop
  have hlog := hlin.log h1
  have hin : ContinuousAt (fun s => -c * ((1 + a * s) * (log (1 + a * s) - 1) + 1)) t :=
    continuousAt_const.mul ((hlin.mul (hlog.sub continuousAt_const)).add continuousAt_const)
  exact Real.continuous_exp.continuousAt.comp hin

end Countable

/-! ### Truncation from below -/

section Truncation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A bound for the truncation `max(f, −M)` when `f − Pf ≤ b`. -/
theorem abs_max_neg_le {f : 𝒳 → ℝ} {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hFb : ∀ x, f x - ∫ z, f z ∂P ≤ b) (x : 𝒳) :
    |max (f x) (-M)| ≤ |∫ z, f z ∂P| + b + M := by
  have h1 := hFb x
  have h2 := le_abs_self (∫ z, f z ∂P)
  rw [abs_le]; constructor
  · have := le_max_right (f x) (-M); have := abs_nonneg (∫ z, f z ∂P); linarith
  · exact max_le (by linarith) (by have := abs_nonneg (∫ z, f z ∂P); linarith)

/-- Truncation from below preserves `f − Pf ≤ b`. -/
theorem max_neg_sub_integral_le {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : Integrable f P)
    {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hFb : ∀ x, f x - ∫ z, f z ∂P ≤ b) (x : 𝒳) :
    max (f x) (-M) - ∫ z, max (f z) (-M) ∂P ≤ b := by
  have hgi : Integrable (fun z => max (f z) (-M)) P :=
    integrable_of_measurable_abs_le (hfm.max measurable_const) (abs_max_neg_le hb hM hFb)
  have h1 : ∫ z, f z ∂P ≤ ∫ z, max (f z) (-M) ∂P :=
    integral_mono hf hgi fun z => le_max_left _ _
  have h2 : -M ≤ ∫ z, max (f z) (-M) ∂P := by
    calc -M = ∫ _z, -M ∂P := by simp
      _ ≤ _ := integral_mono (integrable_const _) hgi fun z => le_max_right _ _
  have h3 := hFb x
  rcases le_total (f x) (-M) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- Truncation from below does not increase the variance. -/
theorem variance_max_neg_le {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 P) {b M : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hFb : ∀ x, f x - ∫ z, f z ∂P ≤ b) :
    variance (fun x => max (f x) (-M)) P ≤ variance f P := by
  set c := max (∫ z, f z ∂P) (-M)
  have hgm : Measurable fun x => max (f x) (-M) := hfm.max measurable_const
  rw [← variance_sub_const hgm.aestronglyMeasurable c, variance_eq_integral hfm.aemeasurable]
  refine (variance_le_expectation_sq
    (hgm.sub measurable_const).aestronglyMeasurable).trans ?_
  have hsq : Integrable (fun x => (f x - ∫ z, f z ∂P) ^ 2) P :=
    (hf.sub (memLp_const _)).integrable_sq
  have hb2 : ∀ x, |max (f x) (-M) - c| ≤ |∫ z, f z ∂P| + b + M + (|∫ z, f z ∂P| + M) :=
    fun x => (abs_sub _ _).trans (add_le_add (abs_max_neg_le hb hM hFb x) (by
      rw [abs_le]; constructor
      · have := le_max_right (∫ z, f z ∂P) (-M); have := abs_nonneg (∫ z, f z ∂P); linarith
      · exact max_le (by have := le_abs_self (∫ z, f z ∂P); linarith)
          (by have := abs_nonneg (∫ z, f z ∂P); linarith)))
  refine integral_mono (integrable_of_measurable_abs_le ((hgm.sub measurable_const).pow_const 2)
    (C := (|∫ z, f z ∂P| + b + M + (|∫ z, f z ∂P| + M)) ^ 2) fun x => by
      simp only [Pi.pow_apply]
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb2 x) 2) hsq fun x => ?_
  simp only [Pi.pow_apply]
  exact sq_le_sq.2 (abs_max_sub_max_le_abs _ _ _)

omit [IsProbabilityMeasure P] in
/-- The integral of `max(f, −M)` tends to `Pf` as `M → ∞`. -/
theorem tendsto_integral_max_neg {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : Integrable f P) :
    Tendsto (fun M : ℕ => ∫ x, max (f x) (-(M : ℝ)) ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun M => (hfm.max measurable_const).aestronglyMeasurable) hf.abs
    (fun M => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]
    rcases le_total (f x) (-(M : ℝ)) with h | h
    · rw [max_eq_right h, abs_neg, Nat.abs_cast]
      have := neg_le_abs (f x); linarith
    · rw [max_eq_left h]
  · obtain ⟨N, hN⟩ := exists_nat_ge (-f x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
    rw [max_eq_left]
    have : (N : ℝ) ≤ M := by exact_mod_cast hM
    linarith

end Truncation

/-! ### Theorem 2.15.5 for finite classes in `L₂(P)` -/

section FiniteL2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n K : ℕ}

omit [IsProbabilityMeasure P] in
/-- A pointwise bound for `|𝔾ₙ f|` by an integrable function. -/
theorem abs_empProc_le_sum_abs {f : 𝒳 → ℝ} (y : Fin n → 𝒳) :
    |empProc P f y| ≤ (√n)⁻¹ * ∑ i, (|f (y i)| + |∫ z, f z ∂P|) := by
  unfold empProc
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_sub _ _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- `𝔾ₙ f` is integrable under `Pⁿ` for `f ∈ L₁(P)`. -/
theorem integrable_empProc {f : 𝒳 → ℝ} (hf : Integrable f P) :
    Integrable (empProc P f : (Fin n → 𝒳) → ℝ) (Measure.pi fun _ => P) := by
  unfold empProc
  exact (integrable_finsetSum _ fun i _ =>
    (integrable_comp_eval (μ := fun _ : Fin n => P) (i := i) hf).sub
      (integrable_const _)).const_mul _

/-- `|max(a, −M)| ≤ |a|` for `M ≥ 0`. -/
theorem abs_max_neg_le_abs {a M : ℝ} (hM : 0 ≤ M) : |max a (-M)| ≤ |a| := by
  rcases le_total a (-M) with h | h
  · rw [max_eq_right h, abs_neg, abs_of_nonneg hM]
    have := neg_le_abs a; linarith
  · rw [max_eq_left h]

/-- **Theorem 2.15.5** (p. 366) for a finite class of measurable functions in `L₂(P)` (no
boundedness), with general `b > 0` and `w ≥ w_n`, `w > 0`, `n ≥ 1`. The members are truncated
from below at `−M` (which preserves `f − Pf ≤ b` and does not increase the variance), the bounded
case is applied, and `M → ∞` (dominated convergence for the means and suprema). -/
theorem measure_iSup_empProc_ge_le_finite {f : Fin (K + 1) → 𝒳 → ℝ}
    (hfm : ∀ k, Measurable (f k)) (hfL2 : ∀ k, MemLp (f k) 2 P) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ k x, f k x - ∫ z, f k z ∂P ≤ b) (hvar : ∀ k, variance (f k) P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ k, empProc P (f k) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ k, empProc P (f k) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ k, empProc P (f k) y} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b / (√n * w) * t))) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set Bf : ℝ → ℝ → ℝ := fun w s =>
    exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b / (√n * w) * s)) with hBf
  show μ _ ≤ ENNReal.ofReal (Bf w t)
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ k, empProc P (f k) y with hZ
  set m := ∫ y, Z y ∂μ with hm
  have hle1 : μ {y | m + t ≤ Z y} ≤ 1 := prob_le_one
  rcases ht.eq_or_lt with rfl | ht
  · have : Bf w 0 = 1 := by simp [hBf, Talagrand.bennettH]
    rw [this, ENNReal.ofReal_one]; exact hle1
  have hfi : ∀ k, Integrable (f k) P := fun k => (hfL2 k).integrable one_le_two
  -- the truncations
  set fM : ℕ → Fin (K + 1) → 𝒳 → ℝ := fun M k x => max (f k x) (-(M : ℝ)) with hfM
  set ZM : ℕ → (Fin n → 𝒳) → ℝ := fun M y => ⨆ k, empProc P (fM M k) y with hZM
  set mM : ℕ → ℝ := fun M => ∫ y, ZM M y ∂μ with hmM
  have hfMm : ∀ M k, Measurable (fM M k) := fun M k => (hfm k).max measurable_const
  -- pointwise convergence of the suprema
  have hZtend : ∀ y, Tendsto (fun M => ZM M y) atTop (𝓝 (Z y)) := fun y => by
    have hk : ∀ k, Tendsto (fun M => empProc P (fM M k) y) atTop (𝓝 (empProc P (f k) y)) :=
      fun k => by
        unfold empProc
        refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => Tendsto.sub ?_
          (tendsto_integral_max_neg (hfm k) (hfi k)))
        obtain ⟨N, hN⟩ := exists_nat_ge (-f k (y i))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
        simp only [hfM]
        rw [max_eq_left]
        have : (N : ℝ) ≤ M := by exact_mod_cast hM
        linarith
    have := Tendsto.finset_sup'_nhds_apply (s := Finset.univ) Finset.univ_nonempty
      (f := fun k M => empProc P (fM M k) y) (g := fun k => empProc P (f k) y)
      fun k _ => hk k
    simp only [Finset.sup'_univ_eq_ciSup] at this
    exact this
  -- domination
  set G : (Fin n → 𝒳) → ℝ := fun y =>
    ∑ k, (√n)⁻¹ * ∑ i, (|f k (y i)| + ∫ z, |f k z| ∂P) with hG
  have hGi : Integrable G μ := integrable_finsetSum _ fun k _ =>
    (integrable_finsetSum _ fun i _ =>
      (integrable_comp_eval (μ := fun _ : Fin n => P) (i := i) (hfi k)).abs.add
        (integrable_const _)).const_mul _
  have hempM : ∀ M k y, |empProc P (fM M k) y| ≤ (√n)⁻¹ * ∑ i, (|f k (y i)| +
      ∫ z, |f k z| ∂P) := fun M k y => by
    refine (abs_empProc_le_sum_abs y).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      add_le_add (abs_max_neg_le_abs (Nat.cast_nonneg M)) ?_)
      (inv_nonneg.2 (Real.sqrt_nonneg _)))
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_ (hfi k).abs fun z =>
      abs_max_neg_le_abs (Nat.cast_nonneg M))
    exact ((hfi k).abs.mono' ((hfMm M k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_max_neg_le_abs (Nat.cast_nonneg M))).abs
  have hempG : ∀ M y, |ZM M y| ≤ G y := fun M y =>
    abs_iSup_le fun k => (hempM M k y).trans (Finset.single_le_sum (f := fun k =>
      (√n)⁻¹ * ∑ i, (|f k (y i)| + ∫ z, |f k z| ∂P)) (fun k _ => mul_nonneg
        (inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun i _ =>
          add_nonneg (abs_nonneg _) (integral_nonneg fun z => abs_nonneg _)))
      (Finset.mem_univ k))
  have hZMm : ∀ M, Measurable (ZM M) := fun M =>
    Measurable.iSup fun k => measurable_empProc P (hfMm M k) n
  have hmtend : Tendsto mM atTop (𝓝 m) :=
    tendsto_integral_of_dominated_convergence G (fun M => (hZMm M).aestronglyMeasurable) hGi
      (fun M => Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hempG M y)
      (Filter.Eventually.of_forall hZtend)
  -- the adjusted `w`
  set wM : ℕ → ℝ := fun M => max w (σ2 + 2 * b * (√n)⁻¹ * mM M) with hwM
  have hwtend : Tendsto wM atTop (𝓝 w) := by
    have h1 : Tendsto (fun M => σ2 + 2 * b * (√n)⁻¹ * mM M) atTop
        (𝓝 (σ2 + 2 * b * (√n)⁻¹ * m)) := tendsto_const_nhds.add (hmtend.const_mul _)
    have h2 := (tendsto_const_nhds (x := w)).max h1
    rwa [max_eq_left hwn] at h2
  have hwM0 : ∀ M, 0 < wM M := fun M => lt_max_of_lt_left hw
  -- the bounded case for each truncation level
  have hfin : ∀ M s, 0 ≤ s → μ {y | mM M + s ≤ ZM M y} ≤ ENNReal.ofReal (Bf (wM M) s) := by
    intro M s hs
    have hC : ∀ k x, |fM M k x| ≤ ∑ j, |∫ z, f j z ∂P| + b + M := fun k x =>
      (abs_max_neg_le hb.le (Nat.cast_nonneg M) (hFb k) x).trans (by
        have := Finset.single_le_sum (f := fun j => |∫ z, f j z ∂P|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        linarith)
    have := measureReal_iSup_empProc_ge_le_finite (P := P) (n := n) (f := fM M) (hfMm M) hC hb
      (fun k x => max_neg_sub_integral_le (hfm k) (hfi k) hb.le (Nat.cast_nonneg M) (hFb k) x)
      (fun k => (variance_max_neg_le (hfm k) (hfL2 k) hb.le (Nat.cast_nonneg M)
        (hFb k)).trans (hvar k)) hn (hwM0 M) (le_max_right _ _) hs
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
    simp only [hBf]; ring_nf
  -- continuity of the bound in `w`
  have hcontw : ∀ s, 0 ≤ s → Tendsto (fun M => ENNReal.ofReal (Bf (wM M) s)) atTop
      (𝓝 (ENNReal.ofReal (Bf w s))) := fun s hs => by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hcont : ContinuousAt (fun w' => Bf w' s) w := by
      have hw' : √n * w ≠ 0 := by positivity
      have hlin : ContinuousAt (fun w' => 1 + b / (√n * w') * s) w := by
        have : ContinuousAt (fun w' : ℝ => √n * w') w := by fun_prop
        exact continuousAt_const.add ((continuousAt_const.div this hw').mul continuousAt_const)
      have hpos : 1 + b / (√n * w) * s ≠ 0 := by
        have : 0 ≤ b / (√n * w) * s := by positivity
        linarith
      have hlog := hlin.log hpos
      have hin : ContinuousAt (fun w' => -(n * w' / b ^ 2) * ((1 + b / (√n * w') * s) *
          (log (1 + b / (√n * w') * s) - 1) + 1)) w := by
        have : ContinuousAt (fun w' : ℝ => -(n * w' / b ^ 2)) w := by fun_prop
        exact this.mul ((hlin.mul (hlog.sub continuousAt_const)).add continuousAt_const)
      exact Real.continuous_exp.continuousAt.comp hin
    exact hcont.tendsto.comp hwtend
  -- the limit in the truncation level
  have hA : ∀ s, 0 < s → s < t → μ {y | m + t ≤ Z y} ≤ ENNReal.ofReal (Bf w s) := by
    intro s hs hst
    set C : ℕ → Set (Fin n → 𝒳) := fun K => ⋂ M ≥ K, {y | mM M + s ≤ ZM M y} with hC
    have hCmono : Monotone C := fun K L hKL => by
      simp only [hC]
      intro y hy
      simp only [mem_iInter] at hy ⊢
      exact fun k hk => hy k (le_trans hKL hk)
    have hsub : {y | m + t ≤ Z y} ⊆ ⋃ K, C K := by
      intro y hy
      have htend : Tendsto (fun M => ZM M y - mM M) atTop (𝓝 (Z y - m)) :=
        (hZtend y).sub hmtend
      have hev := htend.eventually (lt_mem_nhds (show s < Z y - m by
        simp only [mem_ofPred_eq] at hy; linarith))
      obtain ⟨K, hK⟩ := eventually_atTop.1 hev
      refine mem_iUnion.2 ⟨K, mem_iInter₂.2 fun k hk => ?_⟩
      have := hK k hk
      simp only [mem_ofPred_eq]; linarith
    calc μ {y | m + t ≤ Z y} ≤ μ (⋃ K, C K) := measure_mono hsub
      _ = ⨆ K, μ (C K) := hCmono.measure_iUnion
      _ ≤ ENNReal.ofReal (Bf w s) := iSup_le fun K => by
          refine ge_of_tendsto (hcontw s hs.le) ?_
          filter_upwards [eventually_ge_atTop K] with M hM
          refine le_trans (measure_mono ?_) (hfin M s hs.le)
          intro y hy
          simp only [hC, mem_iInter] at hy
          exact hy M hM
  -- let `s ↑ t`
  have hcont : ContinuousAt (fun s => ENNReal.ofReal (Bf w s)) t :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_exp_bennettH (by positivity) ht.le)
  have hlim : Tendsto (fun s => ENNReal.ofReal (Bf w s)) (𝓝[<] t)
      (𝓝 (ENNReal.ofReal (Bf w t))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hA s hs.1 hs.2

end FiniteL2

/-! ### Theorem 2.15.5 for countable classes -/

section CountableL2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

private lemma measure_upper_tail_of_convergent {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Zk : ℕ → X → ℝ) (Z : X → ℝ) (B : ℝ → ℝ) (m t : ℝ)
    (hZk_tend : ∀ y, Tendsto (fun k => Zk k y) atTop (𝓝 (Z y)))
    (hmk : Tendsto (fun k => ∫ y, Zk k y ∂μ) atTop (𝓝 m))
    (hfin : ∀ k s, 0 ≤ s → μ {y | (∫ y', Zk k y' ∂μ) + s ≤ Zk k y} ≤ ENNReal.ofReal (B s)) :
    ∀ s, 0 < s → s < t → μ {y | m + t ≤ Z y} ≤ ENNReal.ofReal (B s) := fun s hs hst => by
  set C : ℕ → Set X := fun K => ⋂ k ≥ K, {y | (∫ y', Zk k y' ∂μ) + s ≤ Zk k y}
    with hC
  have hCmono : Monotone C := fun K L hKL => by
    simp only [hC]
    intro y hy
    simp only [mem_iInter] at hy ⊢
    exact fun k hk => hy k (le_trans hKL hk)
  have hsub : {y | m + t ≤ Z y} ⊆ ⋃ K, C K := by
    intro y hy
    have htend : Tendsto (fun k => Zk k y - ∫ y', Zk k y' ∂μ) atTop (𝓝 (Z y - m)) :=
      (hZk_tend y).sub hmk
    have hev := htend.eventually (lt_mem_nhds (show s < Z y - m by
      simp only [mem_ofPred_eq] at hy; linarith))
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    refine mem_iUnion.2 ⟨K, mem_iInter₂.2 fun k hk => ?_⟩
    have := hK k hk
    simp only [mem_ofPred_eq]; linarith
  calc μ {y | m + t ≤ Z y} ≤ μ (⋃ K, C K) := measure_mono hsub
    _ = ⨆ K, μ (C K) := hCmono.measure_iUnion
    _ ≤ ENNReal.ofReal (B s) := iSup_le fun K =>
        le_trans (measure_mono (by
        intro y hy
        simp only [hC, mem_iInter] at hy
        exact hy K le_rfl)) (hfin K s hs.le)

/-- **Theorem 2.15.5** (Bousquet–Talagrand inequality, p. 366) for a countable class of
measurable functions in `L₂(P)`, in the form of the hypothesis `Talagrand.BousquetBound`: for
`b > 0` (book: `b = 1`), `f − Pf ≤ b` on `F`, `σ² ≥ sup_F Var f`, `w > 0` with
`w ≥ σ² + 2b n^{−1/2} E sup_F 𝔾ₙ f` (the supremum integrable) and `t ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f ≥ E sup_F 𝔾ₙ f + t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))`. The book reduces to
finite classes (p. 366); the passage to the countable class is by monotone convergence of the
suprema over initial segments of an enumeration, and members unbounded below are handled by
truncation (`measure_iSup_empProc_ge_le_finite`). -/
theorem measure_iSup_empProc_ge_le (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hFL2 : ∀ f ∈ F, MemLp f 2 P) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
      (Measure.pi fun _ : Fin n => P)) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w)))) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hZ
  set m := ∫ y, Z y ∂μ with hm
  set B : ℝ → ℝ := fun s => exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b / (√n * w) * s))
    with hB
  have hBeq : B t = exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w))) := by
    simp only [hB]; ring_nf
  rw [← hBeq]
  have hle1 : μ {y | m + t ≤ Z y} ≤ 1 := prob_le_one
  -- trivial cases
  rcases ht.eq_or_lt with rfl | ht
  · have : B 0 = 1 := by simp [hB, Talagrand.bennettH]
    rw [this, ENNReal.ofReal_one]; exact hle1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : B t = 1 := by simp [hB]
    rw [this, ENNReal.ofReal_one]; exact hle1
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have : ∀ y, Z y = 0 := fun y => by simp [hZ]
    have hset : {y | m + t ≤ Z y} = ∅ := by
      ext y; simp only [this, hm, integral_zero, zero_add, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_le]; exact ht
    rw [hset, measure_empty]; simp
  -- enumerate `F`
  obtain ⟨e, he⟩ := hF.exists_eq_range hFne
  have heF : ∀ j, e j ∈ F := fun j => he ▸ mem_range_self j
  have : Nonempty F := hFne.to_subtype
  have hbdd : ∀ y, BddAbove (range fun g : F => empProc P (g : 𝒳 → ℝ) y) := fun y =>
    ⟨√n * b, by rintro _ ⟨g, rfl⟩; exact empProc_le_of_sub_le (hFb g g.2) y⟩
  have hbddN : ∀ y, BddAbove (range fun j => empProc P (e j) y) := fun y =>
    ⟨√n * b, by rintro _ ⟨j, rfl⟩; exact empProc_le_of_sub_le (hFb _ (heF j)) y⟩
  have hZe : ∀ y, Z y = ⨆ j, empProc P (e j) y := fun y => by
    apply le_antisymm
    · refine ciSup_le fun g => ?_
      obtain ⟨j, hj⟩ : (g : 𝒳 → ℝ) ∈ range e := he ▸ g.2
      rw [← hj]; exact le_ciSup (hbddN y) j
    · exact ciSup_le fun j => le_ciSup (hbdd y) ⟨e j, heF j⟩
  -- the initial segments
  set Zk : ℕ → (Fin n → 𝒳) → ℝ := fun k y => ⨆ j : Fin (k + 1), empProc P (e j) y with hZk
  have hZk_le : ∀ k y, Zk k y ≤ Z y := fun k y => by
    rw [hZe]; exact ciSup_le fun j => le_ciSup (hbddN y) (j : ℕ)
  have hZk_mono : ∀ y, Monotone fun k => Zk k y := fun y k l hkl =>
    ciSup_le fun j => (le_ciSup (Finite.bddAbove_range fun j : Fin (l + 1) => empProc P (e j) y)
      (Fin.castLE (by omega) j) : _)
  have hZk_tend : ∀ y, Tendsto (fun k => Zk k y) atTop (𝓝 (Z y)) := fun y => by
    have h1 := tendsto_atTop_ciSup (hZk_mono y) ⟨Z y, by rintro _ ⟨k, rfl⟩; exact hZk_le k y⟩
    convert h1 using 2
    apply le_antisymm
    · rw [hZe]
      refine ciSup_le fun j => ?_
      calc empProc P (e j) y ≤ Zk j y :=
            le_ciSup (Finite.bddAbove_range fun i : Fin (j + 1) => empProc P (e i) y)
              (Fin.last j)
        _ ≤ _ := le_ciSup (f := fun k => Zk k y) ⟨Z y, by rintro _ ⟨k, rfl⟩; exact hZk_le k y⟩ j
    · exact ciSup_le fun k => hZk_le k y
  have hZk_int : ∀ k, Integrable (Zk k) μ := fun k => by
    have hsumi : Integrable (fun y => ∑ j : Fin (k + 1), |empProc P (e j) y|) μ :=
      integrable_finsetSum _ fun j _ => (integrable_empProc
        ((hFL2 _ (heF (j : ℕ))).integrable one_le_two)).abs
    refine hsumi.mono' (Measurable.iSup fun j : Fin (k + 1) =>
      measurable_empProc P (hFm _ (heF (j : ℕ))) n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    refine abs_iSup_le fun j => (le_abs_self _).trans ?_
    rw [abs_abs]
    exact Finset.single_le_sum (f := fun j : Fin (k + 1) => |empProc P (e j) y|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  -- `E Zₖ → E Z` and `E Zₖ ≤ E Z`
  have hmk : Tendsto (fun k => ∫ y, Zk k y ∂μ) atTop (𝓝 m) :=
    integral_tendsto_of_tendsto_of_monotone hZk_int hint
      (Filter.Eventually.of_forall hZk_mono) (Filter.Eventually.of_forall hZk_tend)
  have hmk_le : ∀ k, ∫ y, Zk k y ∂μ ≤ m := fun k =>
    integral_mono (hZk_int k) hint (hZk_le k)
  -- the finite-class bound for each segment
  have hfin : ∀ k s, 0 ≤ s → μ {y | (∫ y', Zk k y' ∂μ) + s ≤ Zk k y} ≤ ENNReal.ofReal (B s) :=
    fun k s hs => by
      have hwk : σ2 + 2 * b * (√n)⁻¹ * ∫ y, Zk k y ∂μ ≤ w := by
        refine le_trans ?_ hwn
        have := hmk_le k
        have : 0 ≤ 2 * b * (√n)⁻¹ := by positivity
        nlinarith
      exact measure_iSup_empProc_ge_le_finite (P := P) (n := n)
        (f := fun j : Fin (k + 1) => e j) (fun j => hFm _ (heF j)) (fun j => hFL2 _ (heF j)) hb
        (fun j => hFb _ (heF j)) (fun j => hvar _ (heF j)) hn hw hwk hs
  -- the limit
  have hA := measure_upper_tail_of_convergent μ Zk Z B m t hZk_tend hmk hfin
  -- let `s ↑ t`
  have hcont : ContinuousAt (fun s => ENNReal.ofReal (B s)) t :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_exp_bennettH (by positivity) ht.le)
  have hlim : Tendsto (fun s => ENNReal.ofReal (B s)) (𝓝[<] t) (𝓝 (ENNReal.ofReal (B t))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hA s hs.1 hs.2

end CountableL2

/-! ### The norm version and pointwise separable classes -/

section Extensions

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- `𝔾ₙ(−f) = −𝔾ₙ f`. -/
theorem empProc_neg (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    empProc P (fun x => -f x) y = -empProc P f y := by
  simp only [empProc, integral_neg]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

omit [IsProbabilityMeasure P] in
/-- The supremum of `𝔾ₙ` over `F ∪ (−F)` is `‖𝔾ₙ‖_F` when `|f − Pf| ≤ b` on `F`. -/
theorem iSup_union_neg_eq {F : Set (𝒳 → ℝ)} {b : ℝ}
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (y : Fin n → 𝒳) :
    (⨆ g : ↥(F ∪ (fun f x => -f x) '' F), empProc P (g : 𝒳 → ℝ) y) =
      ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty F := hne.to_subtype
  have : Nonempty ↥(F ∪ (fun f x => -f x) '' F) :=
    (hne.mono subset_union_left).to_subtype
  have hb1 : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b := fun f hf x => (le_abs_self _).trans (hFb f hf x)
  have hb2 : ∀ f ∈ F, ∀ x, (-f x) - ∫ z, -f z ∂P ≤ b := fun f hf x => by
    rw [integral_neg]
    have := neg_abs_le (f x - ∫ z, f z ∂P); have := hFb f hf x; linarith
  have habs : ∀ f ∈ F, |empProc P f y| ≤ √n * b := fun f hf => by
    rw [abs_le]; constructor
    · have := empProc_le_of_sub_le (hb2 f hf) y
      rw [empProc_neg] at this; linarith
    · exact empProc_le_of_sub_le (hb1 f hf) y
  have hbddF : BddAbove (range fun f : F => |empProc P (f : 𝒳 → ℝ) y|) :=
    ⟨√n * b, by rintro _ ⟨f, rfl⟩; exact habs f f.2⟩
  have hbddG : BddAbove (range fun g : ↥(F ∪ (fun f x => -f x) '' F) =>
      empProc P (g : 𝒳 → ℝ) y) := ⟨√n * b, by
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    rcases hg with hg | ⟨f, hf, rfl⟩
    · exact (le_abs_self _).trans (habs g hg)
    · simp only; rw [empProc_neg]; exact (neg_le_abs _).trans (habs f hf)⟩
  apply le_antisymm
  · refine ciSup_le fun ⟨g, hg⟩ => ?_
    rcases hg with hg | ⟨f, hf, rfl⟩
    · exact (le_abs_self _).trans (le_ciSup hbddF ⟨g, hg⟩)
    · simp only; rw [empProc_neg]; exact (neg_le_abs _).trans (le_ciSup hbddF ⟨f, hf⟩)
  · refine ciSup_le fun ⟨f, hf⟩ => ?_
    simp only
    rcases abs_cases (empProc P f y) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_ciSup hbddG ⟨f, Or.inl hf⟩
    · rw [h, ← empProc_neg]
      exact le_ciSup hbddG ⟨fun x => -f x, Or.inr ⟨f, hf, rfl⟩⟩

/-- **Theorem 2.15.5**, second assertion (p. 366): if `|f − Pf| ≤ b` on the countable class `F`,
the Bousquet–Talagrand bound holds with `sup_F 𝔾ₙ f` replaced by `‖𝔾ₙ‖_F = sup_F |𝔾ₙ f|`
throughout (book: `b = 1`). Proof as in the book: apply the first assertion to `F ∪ (−F)`. -/
theorem measure_iSup_abs_empProc_ge_le (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hFL2 : ∀ f ∈ F, MemLp f 2 P) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|)
      (Measure.pi fun _ : Fin n => P)) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w)))) := by
  classical
  set G := F ∪ (fun f x => -f x) '' F with hG
  have hZ := iSup_union_neg_eq (P := P) (n := n) hFb
  have hGc : G.Countable := hF.union (hF.image _)
  have hGm : ∀ g ∈ G, Measurable g := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hFm g hg
    · exact (hFm f hf).neg
  have hGL2 : ∀ g ∈ G, MemLp g 2 P := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hFL2 g hg
    · exact (hFL2 f hf).neg
  have hGb : ∀ g ∈ G, ∀ x, g x - ∫ z, g z ∂P ≤ b := by
    rintro g (hg | ⟨f, hf, rfl⟩) x
    · exact (le_abs_self _).trans (hFb g hg x)
    · simp only; rw [integral_neg]
      have := neg_abs_le (f x - ∫ z, f z ∂P); have := hFb f hf x; linarith
  have hGv : ∀ g ∈ G, variance g P ≤ σ2 := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hvar g hg
    · rw [variance_fun_neg]; exact hvar f hf
  have hZ' : ∀ y : Fin n → 𝒳, (⨆ g : G, empProc P (g : 𝒳 → ℝ) y) =
      ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| := hZ
  have := measure_iSup_empProc_ge_le (n := n) G hGc hGm hGL2 hb hGb hGv
    (by simp only [hZ']; exact hint)
    hw (by simp only [hZ']; exact hwn) ht
  simpa only [hZ'] using this

/-- **Theorem 2.15.5** for a class `F` that is pointwise separable (§2.3.3, p. 180) through a
countable `G ⊆ F` (the library's `IsPointwiseSeparable`): the suprema over `F` and `G` agree
`Pⁿ`-almost surely, so the bound for `G` transfers to `F` (with `Pⁿ` acting as an outer measure
on the possibly nonmeasurable event). The book states Theorem 2.15.5 for countable classes only;
this extension to uncountable pointwise separable classes is the library's own. -/
theorem measure_iSup_empProc_ge_le_of_pointwiseSeparable (F G : Set (𝒳 → ℝ))
    (hFG : IsPointwiseSeparable P F G)
    (hFm : ∀ f ∈ F, Measurable f) (hFL2 : ∀ f ∈ F, MemLp f 2 P) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ g : G, empProc P (g : 𝒳 → ℝ) y)
      (Measure.pi fun _ : Fin n => P)) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, empProc P (f : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, empProc P (f : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ f : F, empProc P (f : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w)))) := by
  classical
  obtain ⟨hGF, hGc, hN⟩ := hFG
  obtain ⟨N, hN0, hNy⟩ := hN n
  set μ := Measure.pi fun _ : Fin n => P with hμ
  -- the suprema agree off `N`
  have hagree : ∀ y ∉ N, (⨆ f : F, empProc P (f : 𝒳 → ℝ) y) =
      ⨆ g : G, empProc P (g : 𝒳 → ℝ) y := by
    intro y hy
    rcases G.eq_empty_or_nonempty with hGe | hGne
    · rcases F.eq_empty_or_nonempty with hFe | ⟨f, hf⟩
      · subst hFe hGe; simp
      · obtain ⟨g, hg, -⟩ := hNy y hy f hf
        exact absurd (hg 0) (by rw [hGe]; exact notMem_empty _)
    have : Nonempty G := hGne.to_subtype
    have : Nonempty F := (hGne.mono hGF).to_subtype
    have hbddF : BddAbove (range fun f : F => empProc P (f : 𝒳 → ℝ) y) :=
      ⟨√n * b, by rintro _ ⟨f, rfl⟩; exact empProc_le_of_sub_le (hFb f f.2) y⟩
    have hbddG : BddAbove (range fun g : G => empProc P (g : 𝒳 → ℝ) y) :=
      ⟨√n * b, by rintro _ ⟨g, rfl⟩; exact empProc_le_of_sub_le (hFb g (hGF g.2)) y⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨f, hf⟩ => ?_
      obtain ⟨g, hgG, hL2, hpt⟩ := hNy y hy f hf
      -- `𝔾ₙ gₘ(y) → 𝔾ₙ f(y)`
      have hint_conv : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
        tendsto_integral_of_eLpNorm_two (fun m => hFL2 _ (hGF (hgG m))) (hFL2 f hf) hL2
      have hconv : Tendsto (fun m => empProc P (g m) y) atTop (𝓝 (empProc P f y)) := by
        unfold empProc
        exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => (hpt i).sub hint_conv)
      exact le_of_tendsto' hconv fun m => le_ciSup hbddG ⟨g m, hgG m⟩
    · exact ciSup_le fun g => le_ciSup hbddF ⟨g, hGF g.2⟩
  have hae : (fun y => ⨆ f : F, empProc P (f : 𝒳 → ℝ) y) =ᵐ[μ]
      fun y => ⨆ g : G, empProc P (g : 𝒳 → ℝ) y :=
    measure_mono_null (fun y hy => by_contra fun h => hy (hagree y h)) hN0
  have hm : ∫ y, (⨆ f : F, empProc P (f : 𝒳 → ℝ) y) ∂μ =
      ∫ y, (⨆ g : G, empProc P (g : 𝒳 → ℝ) y) ∂μ := integral_congr_ae hae
  have hG := measure_iSup_empProc_ge_le G hGc (fun g hg => hFm g (hGF hg))
    (fun g hg => hFL2 g (hGF hg)) hb (fun g hg => hFb g (hGF hg))
    (fun g hg => hvar g (hGF hg)) hint hw (by rw [← hm]; exact hwn) ht
  rw [hm]
  calc μ {y | (∫ y', (⨆ g : G, empProc P (g : 𝒳 → ℝ) y') ∂μ) + t ≤
        ⨆ f : F, empProc P (f : 𝒳 → ℝ) y}
      ≤ μ ({y | (∫ y', (⨆ g : G, empProc P (g : 𝒳 → ℝ) y') ∂μ) + t ≤
          ⨆ g : G, empProc P (g : 𝒳 → ℝ) y} ∪ N) := by
        refine measure_mono fun y hy => ?_
        by_cases hyN : y ∈ N
        · exact Or.inr hyN
        · left; simp only [mem_ofPred_eq] at hy ⊢; rwa [← hagree y hyN]
    _ ≤ _ + μ N := measure_union_le _ _
    _ = _ := by rw [hN0, add_zero]
    _ ≤ _ := hG

end Extensions

/-! ### The hypothesis `BousquetBound` is a theorem -/

section Discharge

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Theorem 2.15.5** (Bousquet–Talagrand inequality, p. 366): the library's hypothesis
`Talagrand.BousquetBound P n` holds for every probability measure `P` and every `n`. -/
theorem bousquetBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    Talagrand.BousquetBound P n :=
  fun F _b _σ2 _w _t hF hFm hL2 hb hFb hvar hint hw hwn ht =>
    measure_iSup_empProc_ge_le F hF hFm hL2 hb hFb hvar hint hw hwn ht

/-- **Lemma 2.15.10** (p. 368) without hypotheses: the hypothesis
`ModelSelection.TalagrandSimplifiedBound P n` of the model-selection theorems of §3.5 holds. -/
theorem talagrandSimplifiedBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    ModelSelection.TalagrandSimplifiedBound P n :=
  fun F M σ t hF hm hM hσ ht hFM hF2 =>
    Talagrand.talagrand_simplified (bousquetBound P n) F M σ t hF hm hM hσ ht hFM hF2

end Discharge

end EmpiricalProcess.TalagrandProof
