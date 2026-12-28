/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.HoffmannJorgensen
import EmpiricalProcess.Symmetrization.Desymmetrization
import EmpiricalProcess.Bracketing.Defs

/-!
# Hoffmann-Jørgensen's inequality for mean-zero processes and Lemma 2.3.11

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.:

* Proposition A.1.5 (p. 598), last sentence: the moment inequality for **mean-zero**
  independent processes, `p ≥ 1`, by symmetrization and desymmetrization, with the constants of
  Problems and Complements A.1.1 (p. 601), `K_p = 4 · 6^p`, `v_p = 1 − 3^{-p}/16`
  (`lintegral_supNorm_rpow_le_of_meanZero'`; the proof gives `2 · 6^p`,
  `lintegral_supNorm_rpow_le_of_meanZero`; `p = 1`: `lintegral_supNorm_le_of_meanZero`);
* Problem 2.3.3 (i) (p. 183) in the special case of identically distributed variables with a
  finite second moment: `E max_{k ≤ n} V_k / √n → 0` (`tendsto_lintegral_sup_div_sqrt`; the
  weak-moment form is `tendsto_lintegral_sup_div_sqrt_of_weak` in `WeakSecondMoment`);
* Lemma 2.3.11 (p. 178), the implication (ii) ⇒ (iii) — asymptotic equicontinuity of the
  empirical process in probability implies it in mean, the step behind (2.3.8), p. 177 — for
  countable classes with a maximal term dominated by a square-integrable `W`
  (`exists_eventually_lintegral_empProcSup_le`), through Hoffmann-Jørgensen's inequality for the
  empirical process (`lintegral_empProcSup_le_of_measure`). The pointwise measurable version,
  with the library's asymptotic equicontinuity hypothesis, and its use for the bootstrap are in
  `EmpiricalProcess.Bootstrap.Donsker`.

## Setting and conventions (the library's own)

* As in `EmpiricalProcess.Probability.HoffmannJorgensen`, processes are measurable maps
  `X i : Ω → (T → ℝ)` with `T` countable, `‖·‖ = supNorm` (values in `[0, ∞]`), `X 0` is unused
  and `S_n = X 1 + ⋯ + X n`. "Mean zero" is: every coordinate `X i · t` is integrable with mean
  `0`. The book's arbitrary index set `T` and outer expectations are not formalized.
* The independent copy `T_n` of the book's proof lives on `(Fin 2 → Ω, μ ⊗ μ)`: `copyDiff X i`
  is `X_i(ω₀) − X_i(ω₁)`; its independence (`iIndepFun_pair_pi`) and symmetry
  (`identDistrib_copyDiff`) are proved here.
* The quantile `G^{-1}(v_p)` is replaced by any `τ` with `P(‖S_n‖ > τ) ≤ 1 − v_p`, in the
  multiplied-out form `3^p · 16 · P(‖S_n‖ > τ) ≤ 1`.
* The empirical process `𝔾ₙ h = n^{-1/2} ∑_{i<n} (h(Xᵢ) − P h)` is `empProc`, with
  `‖𝔾ₙ‖_𝓗 = empProcSup`; the processes of Lemma 2.3.11 are `Zᵢ(h) = h(Xᵢ) − P h`
  (`centeredEval`, p. 178: "set `Zᵢ(f) = f(Xᵢ) − Pf`").

## Deviations and gaps

* Lemma 2.3.11 is proved only in the direction (ii) ⇒ (iii), for the empirical process and in
  the `ε`-`δ` form (for every `ε` there is `δ` with `E‖𝔾ₙ‖_{𝓗_δ} ≤ ε` eventually) instead of
  "for every `δₙ ↓ 0`". Total boundedness of `(𝓕, ρ)` and the equivalence with (i) (weak
  convergence, "clear from the general results … in Chapter 1.5") are not restated here, nor is
  the final assertion about moments of order `r < 2` (a version for the empirical process, with
  `P G^p < ∞`, `p ≥ 2`, is in `EmpiricalProcess.Symmetrization.MomentConvergence`).
* The book obtains `E* max_{i ≤ n} ‖Zᵢ‖_𝓕/√n → 0` from the weak second moment
  `P*(‖Z₁‖_𝓕 > x) = o(x⁻²)` of **Lemma 2.3.9** (p. 177) and Problem 2.3.3. In this file the
  maximal term is assumed dominated by an identically distributed `W` with `E W² < ∞`, which
  holds under a square-integrable envelope (the hypothesis of the library's bootstrap theorems).
  The second assertion of Lemma 2.3.9, display (2.3.10) (with the Gaussian moment bound of
  Proposition A.2.3 as a hypothesis), Problem 2.3.2, Problem 2.3.3 (i) in weak-moment form and
  the corresponding Lemma 2.3.11 under an integrable envelope are in
  `EmpiricalProcess.Symmetrization.WeakSecondMoment`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace EmpiricalProcess

/-! ### Two independent copies -/

section Copy

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] {X : ℕ → Ω → E}

theorem map_eval_pi_fin_two (j : Fin 2) :
    (Measure.pi fun _ : Fin 2 => μ).map (fun ω => ω j) = μ :=
  (measurePreserving_eval (μ := fun _ : Fin 2 => μ) j).map_eq

/-- On the product `(Ω, μ)² = (Fin 2 → Ω, μ ⊗ μ)` of two copies, the pairs
`(X_i(ω₀), X_i(ω₁))` of an independent sequence are independent. -/
theorem iIndepFun_pair_pi (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) :
    iIndepFun (fun i (ω : Fin 2 → Ω) (j : Fin 2) => X i (ω j)) (Measure.pi fun _ => μ) := by
  set Q := Measure.pi fun _ : Fin 2 => μ
  have hV : Measurable fun ω i => X i ω := measurable_pi_iff.2 hXm
  have hmarg : ∀ i (j : Fin 2), Q.map (fun ω => X i (ω j)) = μ.map (X i) := by
    intro i j
    rw [← map_eval_pi_fin_two (μ := μ) j, Measure.map_map (hXm i) (measurable_pi_apply j)]
    rfl
  have h1 : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Ω) => fun i => X i (ω j)) Q :=
    iIndepFun_pi (X := fun _ => fun ω i => X i ω) fun _ => hV.aemeasurable
  have h2 : ∀ j : Fin 2, iIndepFun (fun i (ω : Fin 2 → Ω) => X i (ω j)) Q := by
    intro j
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i (ω : Fin 2 → Ω) => X i (ω j))
      (fun i => (hXm i).comp (measurable_pi_apply j))]
    have : Q.map (fun ω i => X i (ω j)) = μ.map (fun ω i => X i ω) := by
      rw [← map_eval_pi_fin_two (μ := μ) j, Measure.map_map hV (measurable_pi_apply j)]
      rfl
    rw [this, hX.map_fun_eq_infinitePi_map hXm]
    simp_rw [hmarg _ j]
  have h3 := iIndepFun_uncurry' (X := fun (j : Fin 2) (i : ℕ) (ω : Fin 2 → Ω) => X i (ω j))
    (fun j i => (hXm i).comp (measurable_pi_apply j)) h1 h2
  have h4 : iIndepFun (fun (q : ℕ × Fin 2) (ω : Fin 2 → Ω) => X q.1 (ω q.2)) Q :=
    h3.precomp Prod.swap_injective
  have hlaw4 := h4.map_fun_eq_infinitePi_map
    (fun (q : ℕ × Fin 2) => (hXm q.1).comp (measurable_pi_apply q.2))
  replace hlaw4 : Q.map (fun ω (q : ℕ × Fin 2) => X q.1 (ω q.2)) =
      Measure.infinitePi fun q : ℕ × Fin 2 => μ.map (X q.1) := by
    refine hlaw4.trans ?_
    congr 1
    funext q
    exact hmarg q.1 q.2
  have hW4m : Measurable fun (ω : Fin 2 → Ω) (q : ℕ × Fin 2) => X q.1 (ω q.2) :=
    measurable_pi_iff.2 fun q => (hXm q.1).comp (measurable_pi_apply q.2)
  have hW : Q.map (fun ω i j => X i (ω j)) =
      Measure.infinitePi fun i => Measure.infinitePi fun _ : Fin 2 => μ.map (X i) := by
    rw [← Measure.infinitePi_map_curry (fun (i : ℕ) (_ : Fin 2) => μ.map (X i)), ← hlaw4,
      Measure.map_map (MeasurableEquiv.measurable _) hW4m]
    rfl
  have hWm : ∀ i, Measurable fun (ω : Fin 2 → Ω) (j : Fin 2) => X i (ω j) := fun i =>
    measurable_pi_iff.2 fun j => (hXm i).comp (measurable_pi_apply j)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWm, hW]
  congr 1
  funext i
  rw [← Measure.infinitePi_map_eval (fun i => Measure.infinitePi fun _ : Fin 2 => μ.map (X i)) i,
    ← hW, Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 hWm)]
  rfl

end Copy

/-! ### Proposition A.1.5 for mean-zero processes -/

section MeanZero

/-- `t ↦ t ^ p` is nondecreasing and convex on `[0, ∞]` for `p ≥ 1`. -/
theorem isNondecConvex_rpow {p : ℝ} (hp : 1 ≤ p) : IsNondecConvex fun t : ℝ≥0∞ => t ^ p where
  mono _ _ h := ENNReal.rpow_le_rpow h (by linarith)
  continuous := ENNReal.continuous_rpow_const
  ne_top _ ht := ENNReal.rpow_ne_top_of_nonneg (by linarith) ht
  convex a b hab y z := ENNReal.rpow_arith_mean_le_arith_mean2_rpow a b y z hab hp

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable T] {X : ℕ → Ω → T → ℝ}

/-- The symmetrized processes `X_i(ω₀) − X_i(ω₁)` on the product `(Fin 2 → Ω, μ ⊗ μ)` of two
copies: `X_i − Y_i` with `Y` an independent copy of `X` (proof of Proposition A.1.5, p. 598). -/
def copyDiff (X : ℕ → Ω → T → ℝ) (i : ℕ) (ω : Fin 2 → Ω) : T → ℝ := X i (ω 0) - X i (ω 1)

omit mΩ [Countable T] in
theorem partialSum_copyDiff (n : ℕ) (ω : Fin 2 → Ω) :
    partialSum (copyDiff X) n ω = partialSum X n (ω 0) - partialSum X n (ω 1) := by
  simp [partialSum, seqSum, copyDiff, Finset.sum_sub_distrib]

omit [IsProbabilityMeasure μ] [Countable T] in
theorem measurable_copyDiff (hXm : ∀ i, Measurable (X i)) (i : ℕ) :
    Measurable (copyDiff X i) :=
  ((hXm i).comp (measurable_pi_apply 0)).sub ((hXm i).comp (measurable_pi_apply 1))

omit [Countable T] in
theorem iIndepFun_copyDiff (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) :
    iIndepFun (copyDiff X) (Measure.pi fun _ : Fin 2 => μ) :=
  (iIndepFun_pair_pi hXm hX).comp (fun _ v => v 0 - v 1)
    fun _ => (measurable_pi_apply 0).sub (measurable_pi_apply 1)

omit [Countable T] in
/-- `X_i − Y_i` is symmetric. -/
theorem identDistrib_copyDiff (hXm : ∀ i, Measurable (X i)) (i : ℕ) :
    IdentDistrib (copyDiff X i) (fun ω => -copyDiff X i ω) (Measure.pi fun _ : Fin 2 => μ)
      (Measure.pi fun _ : Fin 2 => μ) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => Ω
  have he : (Measure.pi fun _ : Fin 2 => μ).map e = μ.prod μ :=
    (measurePreserving_piFinTwo fun _ : Fin 2 => μ).map_eq
  set h : Ω × Ω → T → ℝ := fun q => X i q.1 - X i q.2
  have hh : Measurable h := ((hXm i).comp measurable_fst).sub ((hXm i).comp measurable_snd)
  have h1 : copyDiff X i = h ∘ e := rfl
  have h2 : (fun ω => -copyDiff X i ω) = (h ∘ Prod.swap) ∘ e := by
    funext ω
    simp [h, e, copyDiff]
  refine ⟨(measurable_copyDiff hXm i).aemeasurable, (measurable_copyDiff hXm i).neg.aemeasurable,
    ?_⟩
  rw [h2, h1, ← Measure.map_map hh e.measurable, ← Measure.map_map (hh.comp measurable_swap)
    e.measurable, he, ← Measure.map_map hh measurable_swap, Measure.prod_swap]

omit [IsProbabilityMeasure μ] [Countable T] in
/-- Jensen's inequality for the mean-zero case (p. 598): `‖S_n(ω₀)‖ ≤ E_{ω₁} ‖S_n(ω₀) − S_n(ω₁)‖`
when every coordinate of every `X_i` is integrable with mean zero. -/
theorem supNorm_partialSum_le_lintegral [IsProbabilityMeasure μ]
    (hint : ∀ i t, Integrable (fun ω => X i ω t) μ)
    (hmean : ∀ i t, ∫ ω, X i ω t ∂μ = 0) (n : ℕ) (ω₀ : Ω) :
    supNorm (partialSum X n ω₀) ≤
      ∫⁻ ω₁, supNorm (partialSum X n ω₀ - partialSum X n ω₁) ∂μ := by
  refine iSup_le fun t => ?_
  have hS : ∀ ω, partialSum X n ω t = ∑ i ∈ Ioc 0 n, X i ω t := fun ω => by
    simp [partialSum, seqSum, Finset.sum_apply]
  have hint' : Integrable (fun ω => partialSum X n ω t) μ := by
    simp_rw [hS]
    exact integrable_finsetSum _ fun i _ => hint i t
  have h0 : ∫ ω, partialSum X n ω t ∂μ = 0 := by
    simp_rw [hS]
    rw [integral_finsetSum _ fun i _ => hint i t]
    simp [hmean]
  have hkey : ∫ ω₁, (partialSum X n ω₀ t - partialSum X n ω₁ t) ∂μ = partialSum X n ω₀ t := by
    rw [integral_sub (integrable_const _) hint', h0, integral_const]
    simp
  calc ‖partialSum X n ω₀ t‖ₑ = ‖∫ ω₁, (partialSum X n ω₀ t - partialSum X n ω₁ t) ∂μ‖ₑ := by
        rw [hkey]
    _ ≤ ∫⁻ ω₁, ‖partialSum X n ω₀ t - partialSum X n ω₁ t‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono fun ω₁ =>
        le_iSup (fun t => ‖(partialSum X n ω₀ - partialSum X n ω₁) t‖ₑ) t

omit [Countable T] in
theorem lintegral_comp_eval_pi_fin_two (j : Fin 2) {F : Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω j) ∂(Measure.pi fun _ : Fin 2 => μ) = ∫⁻ ω, F ω ∂μ := by
  rw [← lintegral_map hF (measurable_pi_apply j), map_eval_pi_fin_two]

/-- **Hoffmann-Jørgensen's inequality for moments of mean-zero processes**, van der Vaart and
Wellner (2023), Proposition A.1.5, p. 598, last sentence, with the constants of the library's
proof: for independent processes `X_1, …, X_n` indexed by a countable set `T`, every coordinate
integrable with mean zero, `1 ≤ p < ∞` and any `τ` with `3^p · 16 · P(‖S_n‖ > τ) ≤ 1`,
`E ‖S_n‖^p ≤ 2 · 6^p (τ^p + E max_{k ≤ n} ‖X_k‖^p)`.

The proof is the book's: by Jensen's inequality `E ‖S_n‖^p ≤ E ‖S_n − T_n‖^p` for an independent
copy `T_n` (built on `(Fin 2 → Ω, μ ⊗ μ)`, `copyDiff`), and the symmetric case
(`hoffmannJorgensen_moment_symm`) applies to `S_n − T_n` with threshold `2τ`, since
`P(‖S_n − T_n‖ > 2τ) ≤ 2 P(‖S_n‖ > τ)` and `max_k ‖X_k − Y_k‖ ≤ max_k ‖X_k‖ + max_k ‖Y_k‖`. The
hypothesis on `τ` is the book's `τ ≥ G^{-1}(v_p)` with `v_p = 1 − 3^{-p}/16` (Problems and
Complements A.1.1, p. 601); the constant `2 · 6^p` is half the book's `K_p = 4 · 6^p` (see
`lintegral_supNorm_rpow_le_of_meanZero'`). The book's processes indexed by an arbitrary `T` are
replaced by countable `T` (`supNorm`), so all suprema are measurable. -/
theorem lintegral_supNorm_rpow_le_of_meanZero (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hint : ∀ i t, Integrable (fun ω => X i ω t) μ) (hmean : ∀ i t, ∫ ω, X i ω t ∂μ = 0)
    (n : ℕ) {p : ℝ} (hp : 1 ≤ p) {τ : ℝ≥0∞}
    (hτ : 3 ^ p * 16 * μ {ω | τ < supNorm (partialSum X n ω)} ≤ 1) :
    ∫⁻ ω, supNorm (partialSum X n ω) ^ p ∂μ ≤
      2 * 6 ^ p * (τ ^ p + ∫⁻ ω, maxTerm supNorm X n ω ^ p ∂μ) := by
  set Q := Measure.pi fun _ : Fin 2 => μ
  set S := partialSum X n
  set M := maxTerm supNorm X n
  have hp0 : 0 ≤ p := by linarith
  have hN := isSupNormLike_supNorm (T := T)
  have hSm : Measurable S := measurable_partialSum hXm n
  have hMm : Measurable M := measurable_maxTerm hN hXm n
  -- Jensen
  have hJ : ∫⁻ ω, supNorm (S ω) ^ p ∂μ ≤
      ∫⁻ ω, supNorm (partialSum (copyDiff X) n ω) ^ p ∂Q := by
    have hDm : Measurable fun q : Ω × Ω => supNorm (S q.1 - S q.2) ^ p :=
      (hN.measurable.comp ((hSm.comp measurable_fst).sub (hSm.comp measurable_snd))).pow_const p
    calc ∫⁻ ω, supNorm (S ω) ^ p ∂μ ≤ ∫⁻ ω₀, ∫⁻ ω₁, supNorm (S ω₀ - S ω₁) ^ p ∂μ ∂μ :=
          lintegral_mono fun ω₀ => (ENNReal.rpow_le_rpow
            (supNorm_partialSum_le_lintegral hint hmean n ω₀) hp0).trans
            ((isNondecConvex_rpow hp).map_lintegral_le
              (hN.measurable.comp (measurable_const.sub hSm)))
      _ = ∫⁻ q, supNorm (S q.1 - S q.2) ^ p ∂(μ.prod μ) :=
          (lintegral_prod _ hDm.aemeasurable).symm
      _ = ∫⁻ ω, supNorm (partialSum (copyDiff X) n ω) ^ p ∂Q := by
          rw [← (measurePreserving_piFinTwo fun _ : Fin 2 => μ).map_eq, lintegral_map_equiv]
          simp [partialSum_copyDiff, S, Q]
  -- the maximal term
  have hMY : ∀ ω, maxTerm supNorm (copyDiff X) n ω ≤ M (ω 0) + M (ω 1) := fun ω =>
    Finset.sup_le fun k hk => (hN.sub_le _ _).trans
      (add_le_add (le_sup (f := fun k => supNorm (X k (ω 0))) hk)
        (le_sup (f := fun k => supNorm (X k (ω 1))) hk))
  have hMp : Measurable fun ω => M ω ^ p := hMm.pow_const p
  have hMY' : ∫⁻ ω, maxTerm supNorm (copyDiff X) n ω ^ p ∂Q ≤ 2 ^ p * ∫⁻ ω, M ω ^ p ∂μ := by
    calc ∫⁻ ω, maxTerm supNorm (copyDiff X) n ω ^ p ∂Q
        ≤ ∫⁻ ω, (M (ω 0) + M (ω 1)) ^ p ∂Q :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hMY ω) hp0
      _ ≤ ∫⁻ ω, 2 ^ (p - 1) * (M (ω 0) ^ p + M (ω 1) ^ p) ∂Q :=
          lintegral_mono fun ω => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = 2 ^ (p - 1) * (∫⁻ ω, M (ω 0) ^ p ∂Q + ∫⁻ ω, M (ω 1) ^ p ∂Q) := by
          have h0 : Measurable fun ω : Fin 2 → Ω => M (ω 0) ^ p :=
            hMp.comp (measurable_pi_apply 0)
          have h1 : Measurable fun ω : Fin 2 → Ω => M (ω 1) ^ p :=
            hMp.comp (measurable_pi_apply 1)
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            ENNReal.ofNat_ne_top), lintegral_add_left h0]
      _ = 2 ^ (p - 1) * (2 * ∫⁻ ω, M ω ^ p ∂μ) := by
          rw [lintegral_comp_eval_pi_fin_two 0 hMp, lintegral_comp_eval_pi_fin_two 1 hMp,
            two_mul]
      _ = 2 ^ p * ∫⁻ ω, M ω ^ p ∂μ := by
          rw [← mul_assoc]
          congr 1
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  -- the tail
  set A := {ω | τ < supNorm (S ω)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hN.measurable.comp hSm)
  have htail : Q {ω | 2 * τ < supNorm (partialSum (copyDiff X) n ω)} ≤ 2 * μ A := by
    have hsub : {ω | 2 * τ < supNorm (partialSum (copyDiff X) n ω)} ⊆
        (fun ω : Fin 2 → Ω => ω 0) ⁻¹' A ∪ (fun ω : Fin 2 → Ω => ω 1) ⁻¹' A := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_preimage, not_or, A, Set.mem_ofPred_eq, not_lt] at hc
      have hω' : 2 * τ < supNorm (partialSum (copyDiff X) n ω) := hω
      rw [partialSum_copyDiff] at hω'
      have := (hN.sub_le (S (ω 0)) (S (ω 1))).trans (add_le_add hc.1 hc.2)
      rw [← two_mul] at this
      exact absurd hω' (not_lt.2 this)
    calc Q {ω | 2 * τ < supNorm (partialSum (copyDiff X) n ω)}
        ≤ Q ((fun ω : Fin 2 → Ω => ω 0) ⁻¹' A ∪ (fun ω : Fin 2 → Ω => ω 1) ⁻¹' A) :=
          measure_mono hsub
      _ ≤ Q ((fun ω : Fin 2 → Ω => ω 0) ⁻¹' A) + Q ((fun ω : Fin 2 → Ω => ω 1) ⁻¹' A) :=
          measure_union_le _ _
      _ = μ A + μ A := by
          rw [← Measure.map_apply (measurable_pi_apply 0) hA,
            ← Measure.map_apply (measurable_pi_apply 1) hA, map_eval_pi_fin_two,
            map_eval_pi_fin_two]
      _ = 2 * μ A := (two_mul _).symm
  have h816 : (2 : ℝ≥0∞)⁻¹ * 16 = 8 := by
    rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hτ' : 3 ^ p * 4 * Q {ω | 2 * τ < supNorm (partialSum (copyDiff X) n ω)} ≤ 2⁻¹ := by
    calc 3 ^ p * 4 * Q {ω | 2 * τ < supNorm (partialSum (copyDiff X) n ω)}
        ≤ 3 ^ p * 4 * (2 * μ A) := by gcongr
      _ = 2⁻¹ * (3 ^ p * 16 * μ A) := by
          calc 3 ^ p * 4 * (2 * μ A) = 3 ^ p * 8 * μ A := by ring
            _ = 3 ^ p * (2⁻¹ * 16) * μ A := by rw [h816]
            _ = 2⁻¹ * (3 ^ p * 16 * μ A) := by ring
      _ ≤ 2⁻¹ * 1 := by gcongr
      _ = 2⁻¹ := mul_one _
  have hHJ := hoffmannJorgensen_moment_symm hN (measurable_copyDiff hXm)
    (iIndepFun_copyDiff hXm hX) (identDistrib_copyDiff hXm) n (by linarith : 0 < p) hτ'
  have h6 : (6 : ℝ≥0∞) ^ p = 3 ^ p * 2 ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    norm_num
  calc ∫⁻ ω, supNorm (S ω) ^ p ∂μ ≤ ∫⁻ ω, supNorm (partialSum (copyDiff X) n ω) ^ p ∂Q := hJ
    _ ≤ 2 * 3 ^ p * ((2 * τ) ^ p + ∫⁻ ω, maxTerm supNorm (copyDiff X) n ω ^ p ∂Q) := hHJ
    _ ≤ 2 * 3 ^ p * (2 ^ p * τ ^ p + 2 ^ p * ∫⁻ ω, M ω ^ p ∂μ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        gcongr
    _ = 2 * 6 ^ p * (τ ^ p + ∫⁻ ω, M ω ^ p ∂μ) := by
        rw [h6]
        ring

/-- Proposition A.1.5 (p. 598) for mean-zero processes with the book's constants
`K_p = 4 · 6^p` and `v_p = 1 − 3^{-p}/16` (Problems and Complements A.1.1, p. 601):
`E ‖S_n‖^p ≤ 4 · 6^p (E max_{k ≤ n} ‖X_k‖^p + τ^p)` whenever `P(‖S_n‖ > τ) ≤ 3^{-p}/16`. -/
theorem lintegral_supNorm_rpow_le_of_meanZero' (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hint : ∀ i t, Integrable (fun ω => X i ω t) μ)
    (hmean : ∀ i t, ∫ ω, X i ω t ∂μ = 0) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) {τ : ℝ≥0∞}
    (hτ : 3 ^ p * 16 * μ {ω | τ < supNorm (partialSum X n ω)} ≤ 1) :
    ∫⁻ ω, supNorm (partialSum X n ω) ^ p ∂μ ≤
      4 * 6 ^ p * (∫⁻ ω, maxTerm supNorm X n ω ^ p ∂μ + τ ^ p) := by
  rw [add_comm]
  refine (lintegral_supNorm_rpow_le_of_meanZero hXm hX hint hmean n hp hτ).trans ?_
  gcongr
  norm_num

/-- The case `p = 1` of `lintegral_supNorm_rpow_le_of_meanZero`, used in Lemma 2.3.11 (p. 178):
if `48 P(‖S_n‖ > τ) ≤ 1`, then `E ‖S_n‖ ≤ 12 (τ + E max_{k ≤ n} ‖X_k‖)`. -/
theorem lintegral_supNorm_le_of_meanZero (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hint : ∀ i t, Integrable (fun ω => X i ω t) μ) (hmean : ∀ i t, ∫ ω, X i ω t ∂μ = 0)
    (n : ℕ) {τ : ℝ≥0∞} (hτ : 48 * μ {ω | τ < supNorm (partialSum X n ω)} ≤ 1) :
    ∫⁻ ω, supNorm (partialSum X n ω) ∂μ ≤ 12 * (τ + ∫⁻ ω, maxTerm supNorm X n ω ∂μ) := by
  have h := lintegral_supNorm_rpow_le_of_meanZero hXm hX hint hmean n le_rfl
    (τ := τ) (by rw [ENNReal.rpow_one]; convert hτ using 2; norm_num)
  simp only [ENNReal.rpow_one] at h
  convert h using 2
  norm_num

end MeanZero

/-! ### The maximal term: Problem 2.3.3 -/

section MaxTerm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `v ≤ c + c⁻¹ v² 1{v > c}` for `c ≠ 0`. -/
theorem le_add_inv_mul_indicator_sq {c : ℝ≥0∞} (hc0 : c ≠ 0) (v : ℝ≥0∞) :
    v ≤ c + c⁻¹ * {x | c < x}.indicator (fun x => x ^ 2) v := by
  by_cases h : c < v
  · rw [Set.indicator_of_mem (show v ∈ {x | c < x} from h)]
    refine le_add_left ?_
    calc v = c⁻¹ * (c * v) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 (ne_top_of_lt h), one_mul]
      _ ≤ c⁻¹ * v ^ 2 := by
          rw [sq]
          gcongr
  · exact le_add_right (not_lt.1 h)

/-- **The maximal term is `o(√n)` in mean** (van der Vaart and Wellner (2023), Problem 2.3.3 (i),
p. 183, in the special case of identically distributed variables with a finite second moment,
which is the case used in Lemma 2.3.11, p. 178, under a square-integrable envelope): if
`V_1, V_2, …` are identically distributed with `E V² < ∞`, then
`E max_{1 ≤ k ≤ n} V_k / √n → 0`. No independence is needed. The book's Problem 2.3.3 (i) assumes
only `sup_{x > ε√n} n⁻¹ ∑ᵢ x² P(|X_{ni}| > x) → 0` (for arrays; for identically distributed
variables this is `sup_{x > ε√n} x² P(|X| > x) → 0`); this weaker hypothesis (which is what
Lemma 2.3.9 provides for a Donsker class) is `tendsto_lintegral_sup_div_sqrt_of_weak` in
`WeakSecondMoment`. The proof truncates at
`ε√n/2`: `max_k V_k ≤ c + c⁻¹ ∑_k V_k² 1{V_k > c}`. -/
theorem tendsto_lintegral_sup_div_sqrt [IsProbabilityMeasure μ] {V : ℕ → Ω → ℝ≥0∞}
    (hV : ∀ k, Measurable (V k))
    (hid : ∀ k, IdentDistrib (V k) (V 0) μ μ) (h2 : ∫⁻ ω, V 0 ω ^ 2 ∂μ ≠ ⊤) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set a := ε / 2 with ha
  have ha0 : a ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
  have h2a : 2 * a = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal √(n : ℝ) with hsdef
  have hs : Tendsto s atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have has : Tendsto (fun n => a * s n) atTop (𝓝 ⊤) := by
    have := ENNReal.Tendsto.const_mul (a := a) hs (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top ha0] at this
  set ind : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun c => {x | c < x}.indicator (fun x => x ^ 2) with hind
  have hindm : ∀ c, Measurable (ind c) := fun c =>
    (measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_id)
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ind (a * s n) (V 0 ω) ∂μ with hIdef
  have hI : Tendsto I atTop (𝓝 0) := by
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => ind (a * s n) (V 0 ω)) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top ((hV 0).pow_const 2) h2] with ω hω
      have hVt : V 0 ω < ⊤ := by
        by_contra hc
        rw [not_lt, top_le_iff] at hc
        rw [hc] at hω
        simp at hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [has.eventually (lt_mem_nhds hVt)] with n hn
      exact (Set.indicator_of_notMem (show V 0 ω ∉ {x | a * s n < x} from not_lt.2 hn.le) _).symm
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂μ := by simp
    rw [h0]
    exact tendsto_lintegral_of_dominated_convergence (fun ω => V 0 ω ^ 2)
      (fun n => (hindm _).comp (hV 0))
      (fun n => ae_of_all _ fun ω => Set.indicator_le_self _ _ _) h2 hlim
  have haa : (0 : ℝ≥0∞) < a * a := ENNReal.mul_pos ha0 ha0
  filter_upwards [hI.eventually (Iic_mem_nhds haa), eventually_ge_atTop 1] with n hn hn1
  have hsn0 : s n ≠ 0 := by
    simp only [hsdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hsnt : s n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hss : s n * s n = n := by
    simp only [hsdef]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  set c := a * s n with hc
  have hc0 : c ≠ 0 := mul_ne_zero ha0 hsn0
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top hat hsnt
  have hpt : ∀ ω, (Icc 1 n).sup (fun k => V k ω) ≤
      c + c⁻¹ * ∑ k ∈ Icc 1 n, ind c (V k ω) := fun ω =>
    Finset.sup_le fun k hk => (le_add_inv_mul_indicator_sq hc0 (V k ω)).trans (by
      gcongr
      exact Finset.single_le_sum (f := fun k => ind c (V k ω)) (fun _ _ => zero_le) hk)
  have hk : ∀ k, ∫⁻ ω, ind c (V k ω) ∂μ = I n := fun k =>
    ((hid k).comp (hindm c)).lintegral_eq
  have hint : ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ ≤ ε * s n := by
    calc ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ
        ≤ ∫⁻ ω, (c + c⁻¹ * ∑ k ∈ Icc 1 n, ind c (V k ω)) ∂μ := lintegral_mono hpt
      _ = c * μ Set.univ + c⁻¹ * ∑ k ∈ Icc 1 n, ∫⁻ ω, ind c (V k ω) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0),
            lintegral_finsetSum' (f := fun k ω => ind c (V k ω)) _
              fun k _ => ((hindm c).comp (hV k)).aemeasurable]
      _ ≤ c * 1 + c⁻¹ * (n * (a * a)) := by
          gcongr
          · exact prob_le_one
          · simp only [hk, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            gcongr
      _ = c + c⁻¹ * (c * c) := by
          rw [mul_one, ← hss, hc]
          ring
      _ = 2 * c := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, two_mul]
      _ = ε * s n := by rw [hc, ← mul_assoc, h2a]
  calc (s n)⁻¹ * ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ ≤ (s n)⁻¹ * (ε * s n) := by gcongr
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, ENNReal.inv_mul_cancel hsn0 hsnt, one_mul]

end MaxTerm

/-! ### Lemma 2.3.11 for countable classes -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

/-- The centered evaluations `Zᵢ(h) = h(Xᵢ) − P h`, `h ∈ 𝓗`: the processes of Lemma 2.3.11
(p. 178) that recover the empirical process ("set `Zᵢ(f) = f(Xᵢ) − Pf`"). -/
noncomputable def centeredEval (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) (X : ℕ → Ω → 𝒳) (i : ℕ)
    (ω : Ω) : 𝓗 → ℝ :=
  fun h => (h : 𝒳 → ℝ) (X i ω) - ∫ z, (h : 𝒳 → ℝ) z ∂P

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
theorem sum_Ioc_zero_eq_sum_fin {M : Type*} [AddCommMonoid M] (u : ℕ → M) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, u i = ∑ i : Fin n, u (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u (i + 1)) n]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, Finset.sum_range_succ]

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
/-- `‖𝔾ₙ‖_𝓗` at the observations `X₁, …, Xₙ` is `n^{-1/2} ‖∑_{i ≤ n} Zᵢ‖`. -/
theorem empProcSup_succ_eq (𝓗 : Set (𝒳 → ℝ)) (n : ℕ) (ω : Ω) :
    empProcSup P 𝓗 (fun i : Fin n => X (i + 1) ω) =
      ENNReal.ofReal (√(n : ℝ))⁻¹ * supNorm (partialSum (centeredEval P 𝓗 X) n ω) := by
  simp only [empProcSup, supNorm, ENNReal.mul_iSup, empProc]
  rw [iSup_subtype']
  refine iSup_congr fun h => ?_
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.eNorm_eq_ofReal_abs]
  congr 2
  simp only [partialSum, seqSum, Finset.sum_apply, centeredEval]
  rw [sum_Ioc_zero_eq_sum_fin (fun i => (h : 𝒳 → ℝ) (X i ω) - ∫ z, (h : 𝒳 → ℝ) z ∂P) n]

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem measurable_empProcSup {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => empProcSup P 𝓗 y :=
  Measurable.biSup _ hc fun h hh => by
    have hsum : Measurable fun y : Fin n → 𝒳 => ∑ i, (h (y i) - ∫ z, h z ∂P) :=
      Finset.measurable_fun_sum _ fun i _ =>
        ((hm h hh).comp (measurable_pi_apply i)).sub_const _
    exact (continuous_abs.measurable.comp (hsum.const_mul (√(n : ℝ))⁻¹)).ennreal_ofReal

/-- The observations `X₁, …, Xₙ` and `X₀, …, X_{n−1}` of an i.i.d. sequence have the same law. -/
theorem lintegral_sample_succ_eq (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {n : ℕ} {F : (Fin n → 𝒳) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (fun i : Fin n => X (i + 1) ω) ∂μ = ∫⁻ ω, F (fun i : Fin n => X i ω) ∂μ := by
  have h1 := map_sample_eq_pi (X := fun i => X (i + 1)) (fun i => hX (i + 1))
    (hind.precomp Nat.succ_injective) (fun i => hlaw (i + 1)) n
  have h0 := map_sample_eq_pi hX hind hlaw n
  rw [← lintegral_map hF (measurable_pi_iff.2 fun i => hX _),
    ← lintegral_map hF (measurable_pi_iff.2 fun i => hX _), h0]
  exact congrArg (fun ν => ∫⁻ y, F y ∂ν) h1

theorem measure_sample_succ_eq (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {n : ℕ} {F : (Fin n → 𝒳) → ℝ≥0∞} (hF : Measurable F)
    (τ : ℝ≥0∞) :
    μ {ω | τ < F (fun i : Fin n => X (i + 1) ω)} = μ {ω | τ < F (fun i : Fin n => X i ω)} := by
  have hs : MeasurableSet {y : Fin n → 𝒳 | τ < F y} := measurableSet_lt measurable_const hF
  have h1 := map_sample_eq_pi (X := fun i => X (i + 1)) (fun i => hX (i + 1))
    (hind.precomp Nat.succ_injective) (fun i => hlaw (i + 1)) n
  have h0 := map_sample_eq_pi hX hind hlaw n
  change μ ((fun ω (i : Fin n) => X (i + 1) ω) ⁻¹' {y | τ < F y}) =
    μ ((fun ω (i : Fin n) => X i ω) ⁻¹' {y | τ < F y})
  rw [← Measure.map_apply (measurable_pi_iff.2 fun i => hX _) hs,
    ← Measure.map_apply (measurable_pi_iff.2 fun i => hX _) hs, h0]
  exact congrArg (fun ν : Measure (Fin n → 𝒳) => ν {y | τ < F y}) h1

/-- **Hoffmann-Jørgensen's inequality for the empirical process** (Proposition A.1.5 with
`p = 1` applied to `Zᵢ(h) = h(Xᵢ) − P h`, as in the proof of Lemma 2.3.11, p. 178): for an
i.i.d. sequence with law `P`, a countable class `𝓗` of measurable `P`-integrable functions,
`n ≥ 1` and any `τ` with `48 P(‖𝔾ₙ‖_𝓗 > τ) ≤ 1`,
`E ‖𝔾ₙ‖_𝓗 ≤ 12 (τ + n^{-1/2} E max_{1 ≤ k ≤ n} ‖Zₖ‖_𝓗)`.
The sample of `𝔾ₙ` is `X₀, …, X_{n−1}`; the maximal term is written for `X₁, …, Xₙ`, which has
the same law. -/
theorem lintegral_empProcSup_le_of_measure (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (hi : ∀ h ∈ 𝓗, Integrable h P) {n : ℕ} (hn : 0 < n)
    {τ : ℝ≥0∞} (hτ : 48 * μ {ω | τ < empProcSup P 𝓗 (fun i : Fin n => X i ω)} ≤ 1) :
    ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ ≤
      12 * (τ + ENNReal.ofReal (√(n : ℝ))⁻¹ *
        ∫⁻ ω, (Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ∂μ) := by
  have : Countable 𝓗 := hc.to_subtype
  set Z := centeredEval P 𝓗 X
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun h => ((hm h h.2).comp (hX i)).sub_const _
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ z (h : 𝓗) => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P)
      fun _ => measurable_pi_iff.2 fun h => (hm h h.2).sub_const _
  have hcomp : ∀ i (h : 𝓗), Integrable (fun ω => (h : 𝒳 → ℝ) (X i ω)) μ := fun i h => by
    have := hi h h.2
    rw [← hlaw i] at this
    exact (integrable_map_measure (hm h h.2).aestronglyMeasurable (hX i).aemeasurable).1 this
  have hint : ∀ i (h : 𝓗), Integrable (fun ω => Z i ω h) μ := fun i h =>
    (hcomp i h).sub (integrable_const _)
  have hmean : ∀ i (h : 𝓗), ∫ ω, Z i ω h ∂μ = 0 := fun i h => by
    simp only [Z, centeredEval]
    rw [integral_sub (hcomp i h) (integrable_const _), integral_const, ← hlaw i,
      integral_map (hX i).aemeasurable (hm h h.2).aestronglyMeasurable]
    simp
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hFm := measurable_empProcSup (P := P) hc hm n
  have hSm : Measurable fun ω => supNorm (partialSum Z n ω) :=
    isSupNormLike_supNorm.measurable.comp (measurable_partialSum hZm n)
  have hτ' : 48 * μ {ω | τ / c < supNorm (partialSum Z n ω)} ≤ 1 := by
    have : {ω | τ / c < supNorm (partialSum Z n ω)} =
        {ω | τ < empProcSup P 𝓗 (fun i : Fin n => X (i + 1) ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empProcSup_succ_eq]
      rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm]
    rwa [this, measure_sample_succ_eq hX hind hlaw hFm]
  have hHJ := lintegral_supNorm_le_of_meanZero hZm hZind hint hmean n hτ'
  rw [← lintegral_sample_succ_eq hX hind hlaw hFm]
  simp_rw [empProcSup_succ_eq]
  calc ∫⁻ ω, c * supNorm (partialSum Z n ω) ∂μ = c * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ :=
        lintegral_const_mul _ hSm
    _ ≤ c * (12 * (τ / c + ∫⁻ ω, maxTerm supNorm Z n ω ∂μ)) := by gcongr
    _ = 12 * (c * (τ / c) + c * ∫⁻ ω, maxTerm supNorm Z n ω ∂μ) := by ring
    _ = _ := by
        rw [ENNReal.mul_div_cancel hc0 hct]
        rfl

/-- **Lemma 2.3.11, (ii) ⇒ (iii)** (van der Vaart and Wellner (2023), p. 178), for the empirical
process indexed by countable classes `𝓗 δ` of measurable `P`-integrable functions (in the book,
`𝓗 δ = 𝓕_δ = {f − g : ρ(f, g) < δ}`), under a dominated maximal term: if
`‖Zₖ‖_{𝓗 δ} ≤ Wₖ` for every `δ` with `W₁, W₂, …` identically distributed and `E W² < ∞`, and
`‖𝔾ₙ‖_{𝓗 δ} → 0` in probability in the asymptotic equicontinuity sense (for every `x, η > 0`
there is `δ > 0` with `P(‖𝔾ₙ‖_{𝓗 δ} > x) ≤ η` eventually), then the same holds in mean: for every
`ε > 0` there is `δ > 0` with `E ‖𝔾ₙ‖_{𝓗 δ} ≤ ε` eventually.

The proof is the book's: Hoffmann-Jørgensen's inequality (Proposition A.1.5 for mean-zero
processes, `p = 1`, `lintegral_empProcSup_le_of_measure`) with `τ = ε/24` (the book uses the
quantile, which tends to zero) and `E max_{k ≤ n} ‖Zₖ‖/√n → 0` (Problem 2.3.3,
`tendsto_lintegral_sup_div_sqrt`). Deviation: the book obtains the latter from the weak second
moment `P(‖Z₁‖ > x) = o(x⁻²)` supplied by Lemma 2.3.9 for a Donsker class; here a dominating
`W` with finite second moment is assumed instead (it holds under a square-integrable envelope);
the weak-moment version is `exists_eventually_lintegral_empProcSup_le_of_weak` in
`WeakSecondMoment`.
In the book this step uses (i) through Lemma 2.3.9; under the dominating `W`, (i) is not
needed. The book's sequences `δₙ ↓ 0` are replaced by the `ε`-`δ` form (equivalent to the
`δₙ` form when `𝓗 δ` increases in `δ`, as for `pairDiff`). -/
theorem exists_eventually_lintegral_empProcSup_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : ℝ → Set (𝒳 → ℝ)}
    (hc : ∀ δ, (𝓗 δ).Countable) (hm : ∀ δ, ∀ h ∈ 𝓗 δ, Measurable h)
    (hi : ∀ δ, ∀ h ∈ 𝓗 δ, Integrable h P) {W : ℕ → Ω → ℝ≥0∞} (hWm : ∀ k, Measurable (W k))
    (hWid : ∀ k, IdentDistrib (W k) (W 0) μ μ) (hW2 : ∫⁻ ω, W 0 ω ^ 2 ∂μ ≠ ⊤)
    (hW : ∀ δ k ω, supNorm (centeredEval P (𝓗 δ) X k ω) ≤ W k ω)
    (hprob : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ENNReal.ofReal x < empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hev⟩ := hprob (ε / 24) (by positivity) 48⁻¹ (by simp)
  refine ⟨δ, hδ, ?_⟩
  have hmax := (tendsto_lintegral_sup_div_sqrt hWm hWid hW2).eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 24)))
  filter_upwards [hev, hmax, eventually_ge_atTop 1] with n h1 h2 hn
  have hτ : 48 * μ {ω | ENNReal.ofReal (ε / 24) <
      empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ 1 := by
    calc _ ≤ 48 * 48⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ
      ≤ 12 * (ENNReal.ofReal (ε / 24) + ENNReal.ofReal (√(n : ℝ))⁻¹ *
          ∫⁻ ω, (Icc 1 n).sup (fun k => supNorm (centeredEval P (𝓗 δ) X k ω)) ∂μ) :=
        lintegral_empProcSup_le_of_measure hX hind hlaw (hc δ) (hm δ) (hi δ) hn hτ
    _ ≤ 12 * (ENNReal.ofReal (ε / 24) + (ENNReal.ofReal √(n : ℝ))⁻¹ *
          ∫⁻ ω, (Icc 1 n).sup (fun k => W k ω) ∂μ) := by
        rw [ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))]
        gcongr with ω
        exact hW δ k ω
    _ ≤ 12 * (ENNReal.ofReal (ε / 24) + ENNReal.ofReal (ε / 24)) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end EmpProc

end EmpiricalProcess
