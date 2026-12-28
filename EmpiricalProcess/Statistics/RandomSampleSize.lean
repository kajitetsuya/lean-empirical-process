/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Weak.EmpiricalDonsker
import EmpiricalProcess.Weak.AlmostSureRepresentation
import Mathlib.MeasureTheory.Function.Floor

/-!
# Random sample size

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1
"Random Sample Size", pp. 487–489: Theorem 3.6.1 (p. 487), Theorem 3.6.2 (p. 488), Corollary
3.6.3 and Theorem 3.6.4 (p. 489). At "time" `n` a random number `N_n` of observations from an
i.i.d. sequence is available; the empirical process `𝔾_{N_n}` converges whenever `𝔾_n` does, to
the same limit. (Le Cam's Poissonization lemma and the Kac process of §3.6.2 are in
`Statistics/Poissonization.lean`.)

## Main results

* `weakConv_empProcLInf_randomIndex`, `exists_weakConv_empProcLInf_randomIndex`:
  **Theorem 3.6.1** with a random limit: if `N_n / c_n → ν` in outer probability, `c_n → ∞`
  deterministic real and `ν` a random variable with `P(ν > 0) = 1`, then `𝔾_{N_n} ⇝ L`, the limit
  of `𝔾_n` (a tight Brownian bridge). Non-vacuity: `exists_weakConv_empProcLInf_randomIndex_of_vc`
  (VC-subgraph classes).
* `weakConv_empProcLInf_randomIndex_of_anscombe`: Theorem 3.6.1 for a constant `ν > 0`, under
  only Anscombe's condition and `𝔾_n ⇝ L` (any limit).
* `tendstoOuterProb_empProcLInf_sub`: **Theorem 3.6.4** (`N_n / n → 1` gives
  `𝔾_{N_n} − 𝔾_n → 0` in outer probability), from the general
  `distTendstoOuterProb_empProcLInf_of_anscombe` (`N_n / a_n → 1` for any deterministic
  `a_n → ∞`).
* `weakConv_cond_empProcLInf`: **Corollary 3.6.3** in the form of Rényi mixing: `𝔾_n ⇝ L` under
  `P(· | B)` for every event `B` with `P(B) > 0`. Its finite-dimensional core is
  `tendsto_setIntegral_coordVec_empProcLInf`, an instance of the abstract mixing lemma
  `tendsto_setIntegral_of_asymptoticIndep` (the martingale argument in the proof of
  Theorem 3.6.2).
* `AnscombeCondition`, `anscombeCondition_of_donsker`: uniform continuity in probability of
  `k ↦ 𝔾_k` on the relative scale, for Donsker classes; it rests on
  `exists_measure_blockOsc_le`, the block oscillations of the partial sums
  `∑_{i<k} (f(Xᵢ) − Pf)` uniformly in `f`.

## Conventions (the library's own)

* "Donsker" is the library's `L₂` form of the hypotheses of `exists_weakConv_empProcLInf`
  (measurable members in `L₂(P)` with an integrable envelope, finite `L₂(P)`-nets, asymptotic
  `L₂(P)`-equicontinuity), plus pointwise separability (`IsPointwiseSeparable`, p. 180), which
  the library's sequential empirical process (`Donsker/Sequential.lean`) needs for Ottaviani's
  inequality. These are stronger than the book's "Donsker class".
* The sample is `0`-indexed: `𝔾_k f = k^{-1/2} ∑_{i<k} (f(Xᵢ) − Pf)` (`empProc`), with
  `𝔾₀ = 0`. Outer probabilities are measures of arbitrary sets; `N_n / c_n → ν` in outer
  probability is `P*(|N_n / c_n − ν| > ε) → 0` for every `ε > 0`.

## Deviations from the book

* **Hypotheses dropped or weakened.** As in the book (the preamble of §3.6.1 allows any
  nonnegative integer-valued map on the probability space), the `N_n` may depend on the
  observations. Relative to the statements of Theorems 3.6.1 and 3.6.4 (positive
  integer-valued random variables `N_n`), positivity and measurability of `N_n` are dropped;
  `c_n` is any real sequence tending to infinity, and in Theorem 3.6.4 the comparison sequence
  `n` may be any deterministic `a_n → ∞`.
* **Route for Theorems 3.6.1 and 3.6.4.** The book applies the continuous mapping theorem to the
  sequential empirical process `ℤ_n` in `ℓ^∞([0, M] × 𝓕)` at the random time `N_n / n`, using
  the continuity of the paths of the Kiefer–Müller limit and, for random `ν`, Theorem 3.6.2 and
  the identity `ν^{-1/2} ℤ(ν, ·) =ᵈ 𝔾` for independent `ν`; for `c_n ≠ n` it relabels indices.
  Theorem 3.6.2 and that identity (in iterated-integral form) are in
  `Statistics/RandomSampleSizeKieferMullerLaw.lean`, but the path continuity of the
  Kiefer–Müller limit, which the continuous-mapping step at a random time needs, is not in the
  library. Instead, the block oscillations of the
  partial sums at a single scale (from the proof of Theorem 2.12.1) control `𝔾_p − 𝔾_q` for
  all `p, q` comparable to that scale; `ν` is discretized, and on each cell the deterministic
  sample size `⌈c_n t_j⌉` is handled by Rényi mixing.
* **Mixing.** The book's proof of Theorem 3.6.2 uses Doob's martingale convergence theorem for
  `P(ν ∈ B | X₁, …, X_k)`; here Lévy's upward theorem in `L₁` is applied to `E(1_B | ℱ_k)` for
  the natural filtration of the sample, after replacing `1_B` by `E(1_B | ℱ_∞)`.

## Not formalized

* Theorem 3.6.2 and Corollary 3.6.3 as stable convergence are in
  `EmpiricalProcess.Statistics.RandomSampleSizeStable` (`stableConv_empProcLInf`,
  `weakConv_seqEmpProcLInfM_prodMk`); the identification of the `[0, M]` limit as the
  Kiefer–Müller law and real `M` are in
  `EmpiricalProcess.Statistics.RandomSampleSizeKieferMullerLaw`
  (`weakConv_seqEmpProcLInfReal_prodMk`). Theorems 3.6.1–3.6.4 for Donsker classes in the
  book's general sense (`IsDonsker`, no pointwise separability or envelope) are in
  `EmpiricalProcess.Statistics.RandomSampleSizeDonsker` (Theorem 3.6.2 there for `[0, 1]` and
  natural `M`).
  Still missing: continuity of the sample paths of the Kiefer–Müller limit in the time
  variable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Blocks of indices: deterministic facts -/

section Blocks

/-- Every index `k ≤ m` lies in one of the `K` blocks `[⌊mj/K⌋, min(m, ⌊m(j+1)/K⌋)]`. -/
theorem exists_mem_block {m K k : ℕ} (hK : 0 < K) (hm : 0 < m) (hk : k ≤ m) :
    ∃ j < K, k ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)) := by
  refine ⟨min (k * K / m) (K - 1), (min_le_right _ _).trans_lt (by omega), ?_, ?_⟩
  · have h1 : m * min (k * K / m) (K - 1) ≤ k * K :=
      (Nat.mul_le_mul_left m (min_le_left _ _)).trans (Nat.mul_div_le (k * K) m)
    exact (Nat.div_le_div_right h1).trans (by rw [Nat.mul_div_cancel k hK])
  · refine le_min hk ?_
    rcases le_total (k * K / m) (K - 1) with h | h
    · rw [min_eq_left h, Nat.le_div_iff_mul_le hK]
      exact (Nat.lt_mul_div_succ (k * K) hm).le
    · rw [min_eq_right h, Nat.sub_add_cancel hK, Nat.mul_div_cancel m hK]
      exact hk

theorem block_upper_le {m K j : ℕ} (hj : j < K) : m * (j + 1) / K ≤ m :=
  Nat.div_le_of_le_mul (by rw [mul_comm K m]; exact Nat.mul_le_mul_left m hj)

theorem left_mem_block {m K j : ℕ} (hj : j < K) :
    m * j / K ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)) :=
  ⟨le_rfl, le_min ((Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.le_succ j))).trans
    (block_upper_le hj)) (Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.le_succ j)))⟩

theorem right_mem_block {m K j : ℕ} (hj : j < K) :
    m * (j + 1) / K ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)) :=
  ⟨Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.le_succ j)),
    le_min (block_upper_le hj) le_rfl⟩

/-- **Increments within a window.** If a sequence oscillates by at most `y` on each of the `K`
blocks of `{0, …, m}`, then indices `p ≤ q ≤ m` with `q − p ≤ ⌊m/K⌋` (which lie in one block
or in two adjacent blocks) satisfy `|s p − s q| ≤ 2y`. -/
theorem abs_sub_le_two_mul_of_block {s : ℕ → ℝ} {m K : ℕ} {y : ℝ} (hK : 0 < K)
    (hb : ∀ j < K, ∀ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∀ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), |s p - s q| ≤ y)
    {p q : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) (hw : q ≤ p + m / K) : |s p - s q| ≤ 2 * y := by
  have hy : 0 ≤ y := (abs_nonneg _).trans (hb 0 hK 0 (by simp) 0 (by simp))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : p = 0 := by omega
    have : q = 0 := by omega
    subst p q; simp; linarith
  obtain ⟨j, hjK, hpj⟩ := exists_mem_block hK hm (hpq.trans hqm)
  by_cases hq : q ≤ min m (m * (j + 1) / K)
  · exact (hb j hjK p hpj q ⟨hpj.1.trans hpq, hq⟩).trans (by linarith)
  · push Not at hq
    have hr : min m (m * (j + 1) / K) = m * (j + 1) / K := min_eq_right (block_upper_le hjK)
    rw [hr] at hq hpj
    have hj1 : j + 1 < K := by
      by_contra hcon
      have : j + 1 = K := by omega
      rw [this, Nat.mul_div_cancel m hK] at hq
      omega
    set r := m * (j + 1) / K with hrdef
    have hrj : r ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)) := right_mem_block hjK
    have hqj : q ∈ Set.Icc (m * (j + 1) / K) (min m (m * (j + 1 + 1) / K)) := by
      refine ⟨hq.le, le_min hqm ?_⟩
      calc q ≤ p + m / K := hw
        _ ≤ m * (j + 1) / K + m / K := Nat.add_le_add_right hpj.2 _
        _ ≤ (m * (j + 1) + m) / K := Nat.div_add_div_le_add_div
        _ = m * (j + 1 + 1) / K := by ring_nf
    have h1 := hb j hjK p ⟨hpj.1, by rw [hr]; exact hpj.2⟩ r hrj
    have h2 := hb (j + 1) hj1 r (left_mem_block hj1) q hqj
    calc |s p - s q| = |(s p - s r) + (s r - s q)| := by ring_nf
      _ ≤ |s p - s r| + |s r - s q| := abs_add_le _ _
      _ ≤ 2 * y := by linarith

/-- **A bound from the block oscillations.** If `s 0 = 0` and `s` oscillates by at most `y` on
each of the `K` blocks of `{0, …, m}`, then `|s k| ≤ K y` for every `k ≤ m`. -/
theorem abs_le_mul_of_block {s : ℕ → ℝ} {m K : ℕ} {y : ℝ} (hK : 0 < K) (hs0 : s 0 = 0)
    (hb : ∀ j < K, ∀ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∀ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), |s p - s q| ≤ y)
    {k : ℕ} (hk : k ≤ m) : |s k| ≤ K * y := by
  have hy : 0 ≤ y := (abs_nonneg _).trans (hb 0 hK 0 (by simp) 0 (by simp))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : k = 0 := by omega
    subst k; rw [hs0, abs_zero]; positivity
  have hnode : ∀ j, j < K → |s (m * j / K)| ≤ j * y := by
    intro j
    induction j with
    | zero => intro _; simp [hs0]
    | succ j ih =>
      intro hj
      have hj' : j < K := Nat.lt_of_succ_lt hj
      have h1 := hb j hj' _ (left_mem_block hj') _ (right_mem_block hj')
      have h2 := ih hj'
      have h3 := abs_sub_abs_le_abs_sub (s (m * (j + 1) / K)) (s (m * j / K))
      rw [abs_sub_comm] at h1
      push_cast
      linarith
  obtain ⟨j, hjK, hkj⟩ := exists_mem_block hK hm hk
  have h1 := hb j hjK k hkj _ (left_mem_block hjK)
  have h2 := hnode j hjK
  have h3 := abs_sub_abs_le_abs_sub (s k) (s (m * j / K))
  have hjK' : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
  nlinarith

/-- **The normalization step of Anscombe's argument** (deterministic): if `|k − a| ≤ e a`,
`k ≥ a/2`, `|B − A| ≤ u` and `|B| ≤ v`, then `|B/√k − A/√a| ≤ (u + √2 e v)/√a`. -/
theorem abs_div_sqrt_sub_div_sqrt_le {A B a k u v e : ℝ} (ha : 0 < a) (hk : a / 2 ≤ k)
    (hka : |k - a| ≤ e * a) (hu : |B - A| ≤ u) (hv : |B| ≤ v) :
    |B / √k - A / √a| ≤ (u + √2 * e * v) / √a := by
  have hk0 : 0 < k := by linarith
  have hsa := Real.sqrt_pos.2 ha
  have hsk := Real.sqrt_pos.2 hk0
  have hsa2 : √a * √a = a := Real.mul_self_sqrt ha.le
  have hsk2 : √k * √k = k := Real.mul_self_sqrt hk0.le
  have he : 0 ≤ e := by
    have := (abs_nonneg _).trans hka
    exact nonneg_of_mul_nonneg_left this ha
  have hv0 : 0 ≤ v := (abs_nonneg _).trans hv
  have hdiff : |√a - √k| ≤ e * √a := by
    have h1 : |√a - √k| * (√a + √k) = |k - a| := by
      rw [← abs_of_pos (add_pos hsa hsk), ← abs_mul, abs_sub_comm k a]
      congr 1
      nlinarith [hsa2, hsk2]
    have h2 : |√a - √k| * √a ≤ e * √a * √a :=
      calc |√a - √k| * √a ≤ |√a - √k| * (√a + √k) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |k - a| := h1
        _ ≤ e * a := hka
        _ = e * √a * √a := by rw [mul_assoc, hsa2]
    exact le_of_mul_le_mul_right h2 hsa
  have hsk' : √a ≤ √2 * √k := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have heq : B / √k - A / √a = (B - A) / √a + B * (√a - √k) / (√k * √a) := by
    field_simp
    ring
  rw [heq]
  have h3 : |B| * |√a - √k| ≤ v * (e * √a) := mul_le_mul hv hdiff (abs_nonneg _) hv0
  have h4 : v * (e * √a) ≤ √2 * e * v * √k := by
    have : 0 ≤ v * e := mul_nonneg hv0 he
    nlinarith
  calc |(B - A) / √a + B * (√a - √k) / (√k * √a)|
      ≤ |(B - A) / √a| + |B * (√a - √k) / (√k * √a)| := abs_add_le _ _
    _ = |B - A| / √a + |B| * |√a - √k| / (√k * √a) := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hsa, abs_of_pos (mul_pos hsk hsa)]
    _ ≤ u / √a + √2 * e * v * √k / (√k * √a) :=
        add_le_add (div_le_div_of_nonneg_right hu hsa.le)
          (div_le_div_of_nonneg_right (h3.trans h4) (mul_pos hsk hsa).le)
    _ = (u + √2 * e * v) / √a := by
        field_simp

end Blocks

/-! ### The time modulus of the partial-sum process -/

section TimeModulus

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Uniform block oscillation of the partial sums over a Donsker class** (the time direction
of the sequential empirical process, proof of Theorem 2.12.1, (2.12.2), p. 318): under the
hypotheses of `exists_weakConv_seqEmpProcLInf`, for every `x, η > 0` there are `K ≥ 2` blocks
such that, eventually in `m`, with probability at least `1 − η` the partial sums
`S_k f = ∑_{i<k} (f(Xᵢ) − Pf)` oscillate by at most `x √m` on every block
`[⌊mj/K⌋, min(m, ⌊m(j+1)/K⌋)]`, uniformly in `f ∈ 𝓕`. This is the content of the partition
condition `partitionCondition_seqEmpProcLInf`, restated for all indices of a block (not only
those of the form `⌊ms⌋`). -/
theorem exists_measure_blockOsc_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ m : ℕ in atTop, μ {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => X i ω) p -
          centeredPartialSum P f (fun i => X i ω) q|} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨δ, hδ, hevA⟩ := eventually_measure_centeredPartialSum_le hX hind hlaw hFm hf2 hGi hG
    hsep haec (by positivity : 0 < x / 3) (by positivity : 0 < η / 2)
  obtain ⟨S, hS𝓕, hSnet⟩ := hnet δ hδ
  set η' : ℝ := η / (2 * (S.card + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hB : ∀ g ∈ S, ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → μ {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Set.Icc (n * j / K) (min n (n * (j + 1) / K)),
        x / 3 * √(n : ℝ) < |centeredPartialSum P g (fun i => X i ω) p -
          centeredPartialSum P g (fun i => X i ω) q|} ≤ ENNReal.ofReal η' := fun g hg => by
    simpa only [Finset.mem_Icc, Set.mem_Icc] using
      exists_blocks_centeredPartialSum hX hind hlaw (hFm g (hS𝓕 hg)) (hf2 g (hS𝓕 hg))
        (by positivity : 0 < x / 3) hη'
  choose! K₀ hK₀ using hB
  set K : ℕ := S.sup K₀ + 2 with hKdef
  have hKg : ∀ g ∈ S, K₀ g ≤ K := fun g hg => (Finset.le_sup hg).trans (by omega)
  refine ⟨K, by omega, ?_⟩
  filter_upwards [hevA, eventually_ge_atTop K] with m hmA hmK
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  have hincl : {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => X i ω) p -
          centeredPartialSum P f (fun i => X i ω) q|} ⊆
      {ω | ∃ k ≤ m, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x / 3 * √(m : ℝ) < |centeredPartialSum P (f - g) (fun i => X i ω) k|} ∪
      ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
        ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
          x / 3 * √(m : ℝ) < |centeredPartialSum P g (fun i => X i ω) p -
            centeredPartialSum P g (fun i => X i ω) q|} := by
    rintro ω ⟨j, hj, p, hp, q, hq, f, hf, hgt⟩
    obtain ⟨g, hgS, hfg⟩ := hSnet f hf
    have hg𝓕 : g ∈ 𝓕 := hS𝓕 hgS
    set y : ℕ → 𝒳 := fun i => X i ω
    have hdec : centeredPartialSum P f y p - centeredPartialSum P f y q =
        centeredPartialSum P (f - g) y p +
          (centeredPartialSum P g y p - centeredPartialSum P g y q) +
          -centeredPartialSum P (f - g) y q := by
      rw [centeredPartialSum_sub (hint f hf) (hint g hg𝓕),
        centeredPartialSum_sub (hint f hf) (hint g hg𝓕)]
      ring
    rw [hdec] at hgt
    have hpm : p ≤ m := hp.2.trans (min_le_left _ _)
    have hqm : q ≤ m := hq.2.trans (min_le_left _ _)
    rcases lt_abs_add_add hgt with h | h | h
    · rw [← div_mul_eq_mul_div] at h
      exact Or.inl ⟨p, hpm, f, hf, g, hg𝓕, hfg, h⟩
    · rw [← div_mul_eq_mul_div] at h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨g, hgS, j, hj, p, hp, q, hq, h⟩)
    · rw [← div_mul_eq_mul_div, abs_neg] at h
      exact Or.inl ⟨q, hqm, f, hf, g, hg𝓕, hfg, h⟩
  calc μ _ ≤ μ _ := measure_mono hincl
    _ ≤ ENNReal.ofReal (η / 2) + ∑ _g ∈ S, ENNReal.ofReal η' := by
        refine (measure_union_le _ _).trans (add_le_add hmA ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        exact ((hK₀ g hg) K (hKg g hg)).2 m hmK
    _ = ENNReal.ofReal (η / 2) + ENNReal.ofReal (S.card * η') := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        gcongr
        rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end TimeModulus

/-! ### Anscombe's condition -/

section Anscombe

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]

/-- **Anscombe's condition** for the empirical process (the library's name; the condition goes
back to Anscombe (1952) and Rényi (1957), and is what the proof of Theorem 3.6.4, p. 489,
extracts from the sequential empirical process): for every `x, η > 0` there is `ε > 0` such
that, eventually in `a`, `P*(∃ k, |k − a| ≤ εa, ‖𝔾_k − 𝔾_a‖_𝓕 > x) ≤ η`. The sample sizes `k`
range over all of `ℕ`; `𝔾_k f = k^{-1/2} ∑_{i<k} (f(Xᵢ) − Pf)` (`empProc`, with `𝔾₀ = 0`). -/
def AnscombeCondition (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    Prop :=
  ∀ x η : ℝ, 0 < x → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a : ℕ in atTop, μ {ω | ∃ k : ℕ,
    |(k : ℝ) - a| ≤ ε * a ∧ ∃ f ∈ 𝓕, x < |empProc P f (fun i : Fin k => X i ω) -
      empProc P f (fun i : Fin a => X i ω)|} ≤ ENNReal.ofReal η

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **Donsker classes satisfy Anscombe's condition** (the core of Theorems 3.6.1 and 3.6.4,
pp. 487–489). Under the hypotheses of `exists_weakConv_seqEmpProcLInf` (the library's `L₂`
form of "Donsker", plus pointwise separability), `k ↦ 𝔾_k` is uniformly continuous in
probability on the relative scale: `AnscombeCondition`.

The book obtains the same fact from the weak convergence of the sequential empirical process
in `ℓ^∞([0, M] × 𝓕)` and the continuity of the paths of the Kiefer–Müller limit. Here it is
read off directly from the block oscillations of the partial sums at scale `m = 2a`
(`exists_measure_blockOsc_le`): with `K` blocks and `ε = 1/K`, indices within `εa` of `a` lie in
one block or two adjacent ones, the partial sums are at most `K x √m` (chaining across the
blocks), and the normalization `k^{-1/2}` versus `a^{-1/2}` costs at most a constant factor
(`abs_div_sqrt_sub_div_sqrt_le`). No continuity of the limit paths is used. -/
theorem anscombeCondition_of_donsker (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    AnscombeCondition μ X P 𝓕 := by
  intro x η hx hη
  obtain ⟨K, hK2, hev⟩ := exists_measure_blockOsc_le hX hind hlaw hFm hf2 hGi hG hnet hsep haec
    (by positivity : 0 < x / 5) hη
  have hK0 : 0 < K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  refine ⟨1 / K, by positivity, ?_⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop (max K m0)] with a ha
  have haK : K ≤ a := (le_max_left _ _).trans ha
  refine (measure_mono ?_).trans (hm0 (2 * a) (by have := le_max_right K m0; omega))
  rintro ω ⟨k, hk, f, hf, hgt⟩
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  set s : ℕ → ℝ := fun n => centeredPartialSum P f (fun i => X i ω) n with hsdef
  have hb : ∀ j < K, ∀ p ∈ Set.Icc ((2 * a) * j / K) (min (2 * a) ((2 * a) * (j + 1) / K)),
      ∀ q ∈ Set.Icc ((2 * a) * j / K) (min (2 * a) ((2 * a) * (j + 1) / K)),
        |s p - s q| ≤ x / 5 * √((2 * a : ℕ) : ℝ) :=
    fun j hj p hp q hq => hnot j hj p hp q hq f hf
  have hs0 : s 0 = 0 := by simp [hsdef, centeredPartialSum]
  have har : (K : ℝ) ≤ a := by exact_mod_cast haK
  have ha0 : (0 : ℝ) < a := by linarith
  have hkK : |(k : ℝ) - a| ≤ a / K := by rw [div_eq_inv_mul, ← one_div]; exact hk
  have haK2 : (a : ℝ) / K ≤ a / 2 := div_le_div_of_nonneg_left ha0.le (by norm_num) hKr
  have hk2 : (a : ℝ) / 2 ≤ k := by
    have := (abs_le.1 (hkK.trans haK2)).1
    linarith
  have hkm : k ≤ 2 * a := by
    have := (abs_le.1 (hkK.trans haK2)).2
    have : (k : ℝ) ≤ 2 * a := by linarith
    exact_mod_cast this
  -- the window `⌊2a/K⌋` covers `|k − a| ≤ a/K`
  have hD : (a : ℝ) / K ≤ ((2 * a / K : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod (2 * a) K
    have h2 := Nat.mod_lt (2 * a) hK0
    have h3 : a ≤ K * (2 * a / K) := by
      generalize K * (2 * a / K) = M at h1
      omega
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < K)]
    have : (a : ℝ) ≤ K * ((2 * a / K : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hka : |s k - s a| ≤ 2 * (x / 5 * √((2 * a : ℕ) : ℝ)) := by
    rcases le_total k a with h | h
    · refine abs_sub_le_two_mul_of_block hK0 hb h (by omega) ?_
      have : (a : ℝ) ≤ k + ((2 * a / K : ℕ) : ℝ) := by
        have := (abs_le.1 hkK).1
        linarith
      exact_mod_cast this
    · rw [abs_sub_comm]
      refine abs_sub_le_two_mul_of_block hK0 hb h hkm ?_
      have : (k : ℝ) ≤ a + ((2 * a / K : ℕ) : ℝ) := by
        have := (abs_le.1 hkK).2
        linarith
      exact_mod_cast this
  have hkb : |s k| ≤ K * (x / 5 * √((2 * a : ℕ) : ℝ)) := abs_le_mul_of_block hK0 hs0 hb hkm
  have hmain := abs_div_sqrt_sub_div_sqrt_le (e := 1 / K) ha0 hk2
    (by rw [one_div_mul_eq_div]; exact hkK) hka hkb
  have e1 := empProc_eq_centeredPartialSum P f (fun i => X i ω) k
  have e2 := empProc_eq_centeredPartialSum P f (fun i => X i ω) a
  beta_reduce at e1 e2
  rw [e1, e2, inv_mul_eq_div, inv_mul_eq_div] at hgt
  have hs2 : √((2 * a : ℕ) : ℝ) = √2 * √(a : ℝ) := by
    push_cast
    exact Real.sqrt_mul (by norm_num) _
  have hsa := Real.sqrt_pos.2 ha0
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbound : (2 * (x / 5 * √((2 * a : ℕ) : ℝ)) + √2 * (1 / K) *
      (K * (x / 5 * √((2 * a : ℕ) : ℝ)))) / √(a : ℝ) = (2 * √2 + 2) * (x / 5) := by
    rw [hs2]
    field_simp
    nlinarith [hsq2]
  rw [hbound] at hmain
  have : (2 * √2 + 2) * (x / 5) < x := by nlinarith
  linarith

end Anscombe

/-! ### Theorem 3.6.4: random sample sizes with `N_n / a_n → 1` -/

section RandomIndex

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {P : Measure 𝒳}
  {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- A sup-distance in `ℓ^∞(T)` above `y > 0` is attained above `y` at some coordinate. -/
theorem exists_lt_abs_sub_of_lt_dist {T : Type*} {z w : LInf T} {y : ℝ} (hy : 0 < y)
    (h : y < dist z w) : ∃ t, y < |z t - w t| := by
  by_contra hcon
  push Not at hcon
  have : ‖z - w‖ ≤ y := lp.norm_le_of_forall_le hy.le fun t => by
    simpa [Real.norm_eq_abs] using hcon t
  rw [dist_eq_norm] at h
  linarith

/-- **Theorem 3.6.4, general form** (random sample size, p. 489). Suppose that the empirical
process satisfies Anscombe's condition (`AnscombeCondition`, which holds for Donsker classes by
`anscombeCondition_of_donsker`). Let `a_n → ∞` be deterministic sample sizes and `N_n`
arbitrary `ℕ`-valued maps with `N_n / a_n → 1` in outer probability, written as
`P*(|N_n − a_n| > ε a_n) → 0`. Then `‖𝔾_{N_n} − 𝔾_{a_n}‖_𝓕 → 0` in outer probability.

Generalizations of the book's statement (`a_n = n`, `tendstoOuterProb_empProcLInf_sub` below):
the `N_n` need not be measurable or positive (they may depend on the observations, as in the
book), and the comparison sequence `a_n` is any deterministic sequence tending to infinity.
The book's proof (continuous mapping applied to the sequential empirical process at
`(N_n/n, 1)`) is replaced by
Anscombe's condition, which is proved directly from the block oscillations of the partial
sums. -/
theorem distTendstoOuterProb_empProcLInf_of_anscombe {𝓕 : Set (𝒳 → ℝ)}
    (hA : AnscombeCondition μ X P 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ → Ω → ℕ}
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hN : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε * a n < |(N n ω : ℝ) - a n|}) atTop (𝓝 0)) :
    DistTendstoOuterProb (fun _ : ℕ => μ)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin (N n ω) => X i ω))
      (fun n ω => empProcLInf P hGi hG (fun i : Fin (a n) => X i ω)) atTop := by
  intro y hy
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  obtain ⟨e, he, hev⟩ := hA y (r / 2) hy (by positivity)
  have h2 := (ENNReal.tendsto_nhds_zero.1 (hN e he)) (ENNReal.ofReal (r / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [ha.eventually hev, h2] with n hn1 hn2
  have hincl : {ω | y < dist (empProcLInf P hGi hG (fun i : Fin (N n ω) => X i ω))
      (empProcLInf P hGi hG (fun i : Fin (a n) => X i ω))} ⊆
      {ω | e * a n < |(N n ω : ℝ) - a n|} ∪ {ω | ∃ k : ℕ, |(k : ℝ) - a n| ≤ e * a n ∧
        ∃ f ∈ 𝓕, y < |empProc P f (fun i : Fin k => X i ω) -
          empProc P f (fun i : Fin (a n) => X i ω)|} := by
    intro ω hω
    by_cases hNa : e * a n < |(N n ω : ℝ) - a n|
    · exact Or.inl hNa
    · refine Or.inr ⟨N n ω, not_lt.1 hNa, ?_⟩
      obtain ⟨f, hf⟩ := exists_lt_abs_sub_of_lt_dist hy hω
      exact ⟨f.1, f.2, hf⟩
  calc _ ≤ _ := measure_mono hincl
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
        (measure_union_le _ _).trans (add_le_add hn2 hn1)
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ε := hrε.le

/-- **Theorem 3.6.4** (Donsker random sample size, p. 489): for a Donsker class (in the
library's `L₂` form, with pointwise separability) and `ℕ`-valued maps `N_n` with
`N_n / n → 1` in outer probability, `𝔾_{N_n} − 𝔾_n → 0` in outer probability in `ℓ^∞(𝓕)`. The
book's positivity and measurability of `N_n` are not needed (`N_n = 0` gives `𝔾₀ = 0`). -/
theorem tendstoOuterProb_empProcLInf_sub [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {N : ℕ → Ω → ℕ}
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / n - 1|}) atTop (𝓝 0)) :
    TendstoOuterProb μ (fun n ω => empProcLInf P hGi hG (fun i : Fin (N n ω) => X i ω) -
      empProcLInf P hGi hG (fun i : Fin n => X i ω)) atTop (fun _ => 0) := by
  have hA := anscombeCondition_of_donsker hX hind hlaw hFm hf2 hGi hG hnet hsep haec
  have hN' : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε * (id n : ℕ) < |(N n ω : ℝ) - (id n : ℕ)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hN ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext ω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.mem_ofPred_eq, id]
    rw [show (N n ω : ℝ) / n - 1 = ((N n ω : ℝ) - n) / n by field_simp, abs_div,
      abs_of_pos hn', lt_div_iff₀ hn']
  have := distTendstoOuterProb_empProcLInf_of_anscombe hA hGi hG tendsto_id hN'
  intro ε hε
  refine (this ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp [dist_eq_norm]

end RandomIndex

/-! ### Theorem 3.6.1 for a deterministic limit `ν` -/

section ConstantLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {P : Measure 𝒳}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure μ] in
/-- `N_n / c_n → ν > 0` in outer probability, with `c_n → ∞`, gives `N_n / ⌈c_n ν⌉ → 1` in the
form required by `distTendstoOuterProb_empProcLInf_of_anscombe`. -/
theorem tendsto_measure_sub_ceil {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℝ} (hν : 0 < ν)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε * (⌈c n * ν⌉₊ : ℕ) < |(N n ω : ℝ) - (⌈c n * ν⌉₊ : ℕ)|}) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hN (ε * ν / 2) (by positivity)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc.eventually_ge_atTop (2 / (ε * ν)), hc.eventually_gt_atTop 0] with n hn hn0
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set A : ℝ := ((⌈c n * ν⌉₊ : ℕ) : ℝ)
  have hA1 : c n * ν ≤ A := Nat.le_ceil _
  have hA2 : A < c n * ν + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : |(N n ω : ℝ) - A| ≤ |(N n ω : ℝ) - c n * ν| + 1 := by
    have := abs_sub_le (N n ω : ℝ) (c n * ν) A
    have : |c n * ν - A| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have h2 : ε * ν * c n / 2 ≥ 1 := by
    have := (div_le_iff₀ (by positivity : 0 < ε * ν)).1 hn
    linarith
  have h3 : ε * ν / 2 * c n < |(N n ω : ℝ) - c n * ν| := by
    have : ε * (c n * ν) ≤ ε * A := mul_le_mul_of_nonneg_left hA1 hε.le
    nlinarith
  rw [show (N n ω : ℝ) / c n - ν = ((N n ω : ℝ) - c n * ν) / c n by field_simp, abs_div,
    abs_of_pos hn0, lt_div_iff₀ hn0]
  exact h3

/-- **Theorem 3.6.1 for a deterministic limit `ν`, general form** (random sample size, p. 487):
if `𝔾_n ⇝ L` in `ℓ^∞(𝓕)` and Anscombe's condition holds, then `𝔾_{N_n} ⇝ L` for every sequence of
`ℕ`-valued maps `N_n` with `N_n / c_n → ν` in outer probability, where `ν > 0` is a constant and
`c_n → ∞` is a deterministic real sequence. This is the book's assertion "`𝔾_{N_n}` converges in
distribution whenever `𝔾_n` does, to the same limit" (p. 487), for constant `ν`; the `N_n` need
not be measurable or independent of the observations. Proof: `𝔾_{⌈c_n ν⌉} ⇝ L` (a subsequence
in the sense of `⌈c_n ν⌉ → ∞`), and `𝔾_{N_n} − 𝔾_{⌈c_n ν⌉} → 0` in outer probability by
`distTendstoOuterProb_empProcLInf_of_anscombe`; conclude by Lemma 1.10.2 (i). -/
theorem weakConv_empProcLInf_randomIndex_of_anscombe {𝓕 : Set (𝒳 → ℝ)}
    (hA : AnscombeCondition μ X P 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin n => X i ω)) atTop L)
    {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν|}) atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin (N n ω) => X i ω)) atTop L := by
  have ha : Tendsto (fun n => ⌈c n * ν⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hc.atTop_mul_const hν)
  have hLa : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin ⌈c n * ν⌉₊ => X i ω)) atTop L :=
    fun f => (hL f).comp ha
  have hd := distTendstoOuterProb_empProcLInf_of_anscombe hA hGi hG ha
    (fun ε hε => tendsto_measure_sub_ceil hc hν hN hε)
  refine hLa.of_distTendstoOuterProb fun ε hε => (hd ε hε).congr fun n => ?_
  simp only [dist_comm]

end ConstantLimit

/-! ### Mixing: asymptotic independence from every fixed event -/

section Mixing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A mixing lemma** (Rényi's argument, as in the proof of Theorem 3.6.2, pp. 488–489, of
van der Vaart and Wellner (2023)). Let `ℱ` be a filtration and `Yₙ` bounded real variables,
measurable for `ℱ_∞ = ⨆ₖ ℱₖ`, with `E Yₙ → y`. Suppose that for each `k` there are bounded
`Y'_{k,n}`, measurable (for `n ≥ k`) for a σ-field `m'ₖ` independent of `ℱₖ`, with
`E|Yₙ − Y'_{k,n}| → 0` as `n → ∞`. Then `E[Yₙ 1_B] → P(B) y` for every measurable `B` (of the
ambient σ-field, not only of `ℱ_∞`).

The book applies Doob's martingale convergence theorem to `P(ν ∈ B | X₁, …, X_k)`; here Lévy's
upward theorem in `L₁` (`tendsto_eLpNorm_condExp`) is applied to `E(1_B | ℱₖ)`, after replacing
`1_B` by `E(1_B | ℱ_∞)`. -/
theorem tendsto_setIntegral_of_asymptoticIndep {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hYb : ∀ n ω, |Y n ω| ≤ C) (hYm : ∀ n, StronglyMeasurable[⨆ k, ℱ k] (Y n))
    {y : ℝ} (hY : Tendsto (fun n => ∫ ω, Y n ω ∂μ) atTop (𝓝 y))
    {m' : ℕ → MeasurableSpace Ω} (hm' : ∀ k, m' k ≤ mΩ) (hind : ∀ k, Indep (m' k) (ℱ k) μ)
    {Y' : ℕ → ℕ → Ω → ℝ} (hY'm : ∀ k n, k ≤ n → StronglyMeasurable[m' k] (Y' k n))
    (hY'b : ∀ k n ω, |Y' k n ω| ≤ C)
    (hclose : ∀ k, Tendsto (fun n => ∫ ω, |Y n ω - Y' k n ω| ∂μ) atTop (𝓝 0))
    {B : Set Ω} (hB : MeasurableSet B) :
    Tendsto (fun n => ∫ ω in B, Y n ω ∂μ) atTop (𝓝 (μ.real B * y)) := by
  have hℱ : (⨆ k, ℱ k) ≤ mΩ := iSup_le ℱ.le
  set ind : Ω → ℝ := B.indicator 1 with hinddef
  have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hB
  have hind_b : ∀ᵐ ω ∂μ, |ind ω| ≤ (1 : ℝ) := ae_of_all _ fun ω => by
    by_cases hω : ω ∈ B <;> simp [hinddef, hω]
  set g : Ω → ℝ := μ[ind | ⨆ k, ℱ k] with hgdef
  set gk : ℕ → Ω → ℝ := fun k => μ[ind | ℱ k] with hgkdef
  have hgk_b : ∀ k, ∀ᵐ ω ∂μ, |gk k ω| ≤ 1 := fun k => by
    simpa using ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ k) hind_b
  have hgk_int : ∀ k, Integrable (gk k) μ := fun k => integrable_condExp
  have hg_int : Integrable g μ := integrable_condExp
  have hYmeas : ∀ n, AEStronglyMeasurable (Y n) μ := fun n =>
    ((hYm n).mono hℱ).aestronglyMeasurable
  have hYint : ∀ n, Integrable (Y n) μ := fun n =>
    Integrable.of_bound (hYmeas n) C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hYb n ω)
  have hY'meas : ∀ k n, k ≤ n → AEStronglyMeasurable (Y' k n) μ := fun k n h =>
    ((hY'm k n h).mono (hm' k)).aestronglyMeasurable
  have hY'int : ∀ k n, k ≤ n → Integrable (Y' k n) μ := fun k n h =>
    Integrable.of_bound (hY'meas k n h) C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hY'b k n ω)
  -- Lévy's upward theorem in `L₁`
  have hL : Tendsto (fun k => ∫ ω, |gk k ω - g ω| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ) ind
    have e : ∀ k, ∫ ω, |gk k ω - g ω| ∂μ = (eLpNorm (gk k - g) 1 μ).toReal := fun k => by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hgk_int k).sub hg_int).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm ((hgk_int k).sub hg_int).aestronglyMeasurable]
      simp [Real.norm_eq_abs]
    simp_rw [e]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  -- (1) `E[Yₙ 1_B] = E[Yₙ E(1_B | ℱ_∞)]`
  have h1 : ∀ n, ∫ ω in B, Y n ω ∂μ = ∫ ω, Y n ω * g ω ∂μ := fun n => by
    have hprod : Integrable (Y n * ind) μ :=
      hind_int.bdd_mul (hYmeas n) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hYb n ω)
    have hce := condExp_mul_of_stronglyMeasurable_left (m := ⨆ k, ℱ k) (hYm n) hprod hind_int
    calc ∫ ω in B, Y n ω ∂μ = ∫ ω, (Y n * ind) ω ∂μ := by
          rw [← integral_indicator hB]
          congr 1; ext ω
          by_cases hω : ω ∈ B <;> simp [hinddef, hω]
      _ = ∫ ω, (μ[Y n * ind | ⨆ k, ℱ k]) ω ∂μ := (integral_condExp hℱ).symm
      _ = ∫ ω, Y n ω * g ω ∂μ := integral_congr_ae hce
  -- (2) independence: `E[Y'_{k,n} E(1_B | ℱₖ)] = E Y'_{k,n} P(B)`
  have h2 : ∀ k n, k ≤ n → ∫ ω, Y' k n ω * gk k ω ∂μ = (∫ ω, Y' k n ω ∂μ) * μ.real B := by
    intro k n hkn
    have hI : IndepFun (Y' k n) (gk k) μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hind k)
        (hY'm k n hkn).measurable.comap_le) stronglyMeasurable_condExp.measurable.comap_le
    rw [hI.integral_fun_mul_eq_mul_integral (hY'meas k n hkn) (hgk_int k).aestronglyMeasurable]
    congr 1
    change ∫ ω, (μ[ind | ℱ k]) ω ∂μ = _
    rw [integral_condExp (ℱ.le k), hinddef, integral_indicator_one hB]
  -- the estimate
  have hest : ∀ k n, k ≤ n → |∫ ω in B, Y n ω ∂μ - μ.real B * y| ≤
      C * ∫ ω, |gk k ω - g ω| ∂μ + 2 * ∫ ω, |Y n ω - Y' k n ω| ∂μ +
        |∫ ω, Y n ω ∂μ - y| := by
    intro k n hkn
    have hB1 : μ.real B ≤ 1 := measureReal_le_one
    have hB0 : 0 ≤ μ.real B := measureReal_nonneg
    have hYgk : Integrable (fun ω => Y n ω * gk k ω) μ :=
      (hgk_int k).bdd_mul (hYmeas n) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hYb n ω)
    have hYg : Integrable (fun ω => Y n ω * g ω) μ :=
      hg_int.bdd_mul (hYmeas n) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hYb n ω)
    have hY'gk : Integrable (fun ω => Y' k n ω * gk k ω) μ :=
      (hgk_int k).bdd_mul (hY'meas k n hkn) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hY'b k n ω)
    have hdiff_int : Integrable (fun ω => |Y n ω - Y' k n ω|) μ :=
      ((hYint n).sub (hY'int k n hkn)).abs
    have hgdiff_int : Integrable (fun ω => |gk k ω - g ω|) μ := ((hgk_int k).sub hg_int).abs
    have ha : |∫ ω, Y n ω * g ω ∂μ - ∫ ω, Y n ω * gk k ω ∂μ| ≤
        C * ∫ ω, |gk k ω - g ω| ∂μ := by
      rw [← integral_sub hYg hYgk, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) (hgdiff_int.const_mul C) (ae_of_all _ fun ω => ?_))
      show |Y n ω * g ω - Y n ω * gk k ω| ≤ C * |gk k ω - g ω|
      rw [← mul_sub, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hYb n ω) (abs_nonneg _)
    have hb : |∫ ω, Y n ω * gk k ω ∂μ - ∫ ω, Y' k n ω * gk k ω ∂μ| ≤
        ∫ ω, |Y n ω - Y' k n ω| ∂μ := by
      rw [← integral_sub hYgk hY'gk]
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        (hYgk.sub hY'gk).abs hdiff_int ?_)
      filter_upwards [hgk_b k] with ω hω
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans (by rw [mul_one])
    have hc : |∫ ω, Y' k n ω ∂μ - ∫ ω, Y n ω ∂μ| ≤ ∫ ω, |Y n ω - Y' k n ω| ∂μ := by
      rw [← integral_sub (hY'int k n hkn) (hYint n)]
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      congr 1; ext ω; rw [abs_sub_comm]
    rw [h1 n]
    have e : ∫ ω, Y n ω * g ω ∂μ - μ.real B * y =
        (∫ ω, Y n ω * g ω ∂μ - ∫ ω, Y n ω * gk k ω ∂μ) +
        (∫ ω, Y n ω * gk k ω ∂μ - ∫ ω, Y' k n ω * gk k ω ∂μ) +
        μ.real B * (∫ ω, Y' k n ω ∂μ - ∫ ω, Y n ω ∂μ) +
        μ.real B * (∫ ω, Y n ω ∂μ - y) := by
      rw [h2 k n hkn]; ring
    rw [e]
    have hd0 : 0 ≤ ∫ ω, |Y n ω - Y' k n ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have t1 := abs_add_le ((∫ ω, Y n ω * g ω ∂μ - ∫ ω, Y n ω * gk k ω ∂μ) +
        (∫ ω, Y n ω * gk k ω ∂μ - ∫ ω, Y' k n ω * gk k ω ∂μ) +
        μ.real B * (∫ ω, Y' k n ω ∂μ - ∫ ω, Y n ω ∂μ)) (μ.real B * (∫ ω, Y n ω ∂μ - y))
    have t2 := abs_add_le ((∫ ω, Y n ω * g ω ∂μ - ∫ ω, Y n ω * gk k ω ∂μ) +
        (∫ ω, Y n ω * gk k ω ∂μ - ∫ ω, Y' k n ω * gk k ω ∂μ))
        (μ.real B * (∫ ω, Y' k n ω ∂μ - ∫ ω, Y n ω ∂μ))
    have t3 := abs_add_le (∫ ω, Y n ω * g ω ∂μ - ∫ ω, Y n ω * gk k ω ∂μ)
        (∫ ω, Y n ω * gk k ω ∂μ - ∫ ω, Y' k n ω * gk k ω ∂μ)
    rw [abs_mul, abs_of_nonneg hB0] at t1 t2
    have t4 : μ.real B * |∫ ω, Y' k n ω ∂μ - ∫ ω, Y n ω ∂μ| ≤ ∫ ω, |Y n ω - Y' k n ω| ∂μ :=
      (mul_le_mul hB1 hc (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have t5 : μ.real B * |∫ ω, Y n ω ∂μ - y| ≤ |∫ ω, Y n ω ∂μ - y| :=
      (mul_le_mul_of_nonneg_right hB1 (abs_nonneg _)).trans (by rw [one_mul])
    linarith
  -- conclusion
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk := (hL.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε / 2 by rw [mul_zero]; positivity))
  obtain ⟨k, hk⟩ := hk.exists
  have hn1 := (hclose k).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  have hn2 := (tendsto_iff_dist_tendsto_zero.1 hY).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hn1.and hn2)
  refine ⟨max k n0, fun n hn => ?_⟩
  obtain ⟨ha, hb⟩ := hn0 n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at hb ⊢
  have := hest k n ((le_max_left _ _).trans hn)
  linarith

end Mixing

/-! ### Mixing of the finite-dimensional marginals of the empirical process -/

section MixingEmpirical

variable {𝒳 : Type*} [m𝒳 : MeasurableSpace 𝒳] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The natural filtration `ℱₖ = σ(X₀, …, X_{k−1})` of the sample. -/
noncomputable def sampleFiltration (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ i ∈ Set.Iio k, m𝒳.comap (X i)
  mono' _ _ hab := biSup_mono fun _ hi => lt_of_lt_of_le hi hab
  le' _ := iSup₂_le fun i _ => (hX i).comap_le

omit mΩ in
/-- The marginals of `𝔾ₙ` are measurable for any σ-field making `X₀, …, X_{n−1}` measurable. -/
theorem measurable_coordVec_empProcLInf_of_le {m : MeasurableSpace Ω} {P : Measure 𝒳} {n : ℕ}
    (hXm : ∀ i < n, Measurable[m] (X i)) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (φ : Fin k → 𝓕) :
    Measurable[m] fun ω => coordVec φ (empProcLInf P hGi hG (fun i : Fin n => X i ω)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
  simp only [empProcLInf_apply, empProc]
  exact (Finset.measurable_sum _ fun (i : Fin n) _ =>
    ((hFm _ (φ j).2).comp (hXm i i.2)).sub_const _).const_mul _

omit mΩ in
/-- The marginals of the centered sums over `k' ≤ i < n`, normalized by `n^{-1/2}`, are
measurable for any σ-field making `X_{k'}, …, X_{n−1}` measurable. -/
theorem measurable_toLp_sum_Ico {m : MeasurableSpace Ω} {k' n : ℕ}
    (hXm : ∀ i ∈ Finset.Ico k' n, Measurable[m] (X i)) {P : Measure 𝒳} {k : ℕ}
    (φ : Fin k → 𝒳 → ℝ) (hφ : ∀ j, Measurable (φ j)) :
    Measurable[m] fun ω => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ *
      ∑ i ∈ Finset.Ico k' n, (φ j (X i ω) - ∫ z, φ j z ∂P) : EuclideanSpace ℝ (Fin k)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
  exact (Finset.measurable_sum _ fun i hi => ((hφ j).comp (hXm i hi)).sub_const _).const_mul _

/-- **Mixing of the marginals of the empirical process** (the finite-dimensional content of
Theorem 3.6.2 and Corollary 3.6.3, pp. 488–489): for `f₁, …, f_k ∈ 𝓕`, a bounded Lipschitz `h`
on `ℝ^k` and any measurable event `B` (of the ambient σ-field),
`E[h(𝔾ₙ f₁, …, 𝔾ₙ f_k) 1_B] → P(B) ∫ h dN(0, Σ)`, with `Σ` the covariance of
`(f₁(X₀), …, f_k(X₀))`. The proof is `tendsto_setIntegral_of_asymptoticIndep` with `ℱ` the natural
filtration of the sample and `Y'_{k,n}` the marginals computed from `X_k, …, X_{n−1}` only. -/
theorem tendsto_setIntegral_coordVec_empProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0))) {k : ℕ}
    (φ : Fin k → 𝓕) (h : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) {Kh : ℝ≥0} (hh : LipschitzWith Kh h)
    {B : Set Ω} (hB : MeasurableSet B) :
    Tendsto (fun n => ∫ ω in B, h (coordVec φ
      (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω))) ∂μ) atTop
      (𝓝 (μ.real B * ∫ v, h v ∂(multivariateGaussian 0
        (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))))) := by
  set P := μ.map (X 0) with hPdef
  set ℱ := sampleFiltration X hX with hℱdef
  set V : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    coordVec φ (empProcLInf P hGi hG (fun i : Fin n => X i ω)) with hVdef
  set W : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun k' ω =>
    WithLp.toLp 2 fun j => centeredPartialSum P (φ j : 𝒳 → ℝ) (fun i => X i ω) k' with hWdef
  set U : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun k' n ω =>
    WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ *
      ∑ i ∈ Finset.Ico k' n, ((φ j : 𝒳 → ℝ) (X i ω) - ∫ z, (φ j : 𝒳 → ℝ) z ∂P) with hUdef
  set m' : ℕ → MeasurableSpace Ω := fun k' => ⨆ i ∈ Set.Ici k', m𝒳.comap (X i) with hm'def
  have hC : ∀ x, |h x| ≤ ‖h‖ := fun x => by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
  -- the decomposition `Vₙ = U_{k',n} + n^{-1/2} W_{k'}`
  have hdec : ∀ k' n, k' ≤ n → ∀ ω, V n ω - U k' n ω = (√(n : ℝ))⁻¹ • W k' ω := by
    intro k' n hkn ω
    ext j
    simp only [hVdef, hUdef, hWdef, coordVec, empProcLInf_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [empProc_eq_centeredPartialSum P _ (fun i => X i ω) n]
    simp only [centeredPartialSum]
    rw [← Finset.sum_range_add_sum_Ico _ hkn]
    ring
  have hVm : ∀ n, Measurable[ℱ n] (V n) := fun n =>
    measurable_coordVec_empProcLInf_of_le (fun i hi =>
      (comap_measurable (X i)).mono (le_biSup (fun i => m𝒳.comap (X i)) hi) le_rfl) hFm hGi hG φ
  have hVm' : ∀ n, Measurable (V n) := fun n => (hVm n).mono (ℱ.le n) le_rfl
  have hUm : ∀ k' n, Measurable[m' k'] (U k' n) := fun k' n =>
    measurable_toLp_sum_Ico (fun i hi => (comap_measurable (X i)).mono
      (le_biSup (fun i => m𝒳.comap (X i)) (show i ∈ Set.Ici k' from (Finset.mem_Ico.1 hi).1))
      le_rfl) (fun j => (φ j : 𝒳 → ℝ)) (fun j => hFm _ (φ j).2)
  have hm' : ∀ k', m' k' ≤ mΩ := fun k' => iSup₂_le fun i _ => (hX i).comap_le
  have hUm' : ∀ k' n, Measurable (U k' n) := fun k' n => (hUm k' n).mono (hm' k') le_rfl
  -- the limit of `E h(Vₙ)`
  have hlim : Tendsto (fun n => ∫ ω, h (V n ω) ∂μ) atTop (𝓝 (∫ v, h v ∂(multivariateGaussian 0
      (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))))) := by
    have hd := tendstoInDistribution_empProcLInf_marginal hX hind hid hFm hGi hG hf2 φ
    have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ)
      (fun n => measurable_coordVec_empProcLInf hX hFm hGi hG φ n) measurable_id).2 hd
    rw [Measure.map_id] at hw
    refine (hw h).congr fun n => ?_
    exact outerExp_eq_integral ⟨‖h‖, fun ω => hC _⟩ (h.continuous.measurable.comp (hVm' n))
  refine tendsto_setIntegral_of_asymptoticIndep (ℱ := ℱ) (C := ‖h‖)
    (Y := fun n ω => h (V n ω)) (fun n ω => hC _)
    (fun n => (h.continuous.measurable.comp ((hVm n).mono (le_iSup (fun k => ℱ k) n)
      le_rfl)).stronglyMeasurable) hlim (m' := m') hm' (fun k' => ?_)
    (Y' := fun k' n ω => h (U k' n ω))
    (fun k' n _ => (h.continuous.measurable.comp (hUm k' n)).stronglyMeasurable)
    (fun k' n ω => hC _) (fun k' => ?_) hB
  · -- independence of the future and the past
    have hiI := (iIndepFun_iff_iIndep (fun _ => m𝒳) X μ).1 hind
    exact indep_iSup_of_disjoint (fun i => (hX i).comap_le) hiI
      (Set.disjoint_left.2 fun i hi1 hi2 => absurd (Set.mem_Ici.1 hi1) (not_le.2 hi2))
  · -- the first `k'` observations are negligible
    have hbound : ∀ n, k' ≤ n → ∀ ω, |h (V n ω) - h (U k' n ω)| ≤
        Kh * ((√(n : ℝ))⁻¹ * ‖W k' ω‖) := by
      intro n hkn ω
      have := hh.dist_le_mul (V n ω) (U k' n ω)
      rw [Real.dist_eq, dist_eq_norm, hdec k' n hkn ω, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at this
      exact this
    have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hint := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n ω => |h (V n ω) - h (U k' n ω)|) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * ‖h‖)
      (fun n => (continuous_abs.measurable.comp ((h.continuous.measurable.comp (hVm' n)).sub
        (h.continuous.measurable.comp (hUm' k' n)))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := abs_sub (h (V n ω)) (h (U k' n ω))
        linarith [hC (V n ω), hC (U k' n ω)])
      (ae_of_all _ fun ω => by
        have hup : Tendsto (fun n : ℕ => (Kh : ℝ) * ((√(n : ℝ))⁻¹ * ‖W k' ω‖)) atTop
            (𝓝 0) := by
          simpa using (hsq.mul_const ‖W k' ω‖).const_mul (Kh : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun n => abs_nonneg _) ?_
        filter_upwards [eventually_ge_atTop k'] with n hn
        exact hbound n hn ω)
    simpa using hint

end MixingEmpirical

/-! ### Corollary 3.6.3 in conditional form: Rényi mixing in `ℓ^∞(𝓕)` -/

section RenyiMixing

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- Asymptotic tightness passes to the conditional measures `P(· | B)`, `P(B) > 0`. -/
theorem AsymptoticallyTight.cond {E : Type*} [PseudoMetricSpace E] {Y : ℕ → Ω → E}
    (h : AsymptoticallyTight (fun _ : ℕ => μ) Y atTop) {B : Set Ω} (hB : MeasurableSet B)
    (hB0 : μ B ≠ 0) : AsymptoticallyTight (fun _ : ℕ => ProbabilityTheory.cond μ B) Y atTop := by
  intro ε hε
  have hBr : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  obtain ⟨K, hK, hKδ⟩ := h (ε * μ.real B) (by positivity)
  refine ⟨K, hK, fun δ hδ => ?_⟩
  have hinv : (μ B)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hB0
  calc limsup (fun n => ProbabilityTheory.cond μ B {ω | Y n ω ∉ Metric.thickening δ K}) atTop
      ≤ limsup (fun n => (μ B)⁻¹ * μ {ω | Y n ω ∉ Metric.thickening δ K}) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        rw [ProbabilityTheory.cond_apply hB]
        exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
    _ = (μ B)⁻¹ * limsup (fun n => μ {ω | Y n ω ∉ Metric.thickening δ K}) atTop :=
        ENNReal.limsup_const_mul_of_ne_top hinv
    _ ≤ (μ B)⁻¹ * ENNReal.ofReal (ε * μ.real B) := mul_le_mul_right (hKδ δ hδ) _
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_mul hε.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          mul_comm, mul_assoc, ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), mul_one]

/-- **Rényi mixing of the empirical process in `ℓ^∞(𝓕)`** (Corollary 3.6.3, p. 489, in the form
of convergence under every conditional law): under the hypotheses of the library's
Donsker theorem `exists_weakConv_empProcLInf`, if `𝔾ₙ ⇝ L` (for a Borel probability measure
`L`, which is then the tight limit of that theorem by uniqueness of weak limits), then
`𝔾ₙ ⇝ L` under `P(· | B)` for every measurable `B` with `P(B) > 0`. The event `B` is arbitrary
in the ambient σ-field; it need not depend on the observations. In the language of §1.15, this
is the
statement that the convergence is mixing for indicators of events; the full stable-convergence
statement (`StableConv` with a product limit) for every bounded measurable `Z` is
`stableConv_empProcLInf` in `Statistics/RandomSampleSizeStable.lean`.

Proof: tightness transfers (`AsymptoticallyTight.cond`); the marginals converge under
`P(· | B)` by the mixing lemma `tendsto_setIntegral_coordVec_empProcLInf` and the Lipschitz
form of the portmanteau theorem; Theorem 1.5.4 gives a tight limit, which is `L` by Lemma 1.5.3
(`measure_eq_of_map_coordVec_eq_of_isTight`). -/
theorem weakConv_cond_empProcLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop L)
    {B : Set Ω} (hB : MeasurableSet B) (hB0 : μ B ≠ 0) :
    WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop L := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
  set P := μ.map (X 0) with hPdef
  set N : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) := fun k c =>
    multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (c j : 𝒳 → ℝ)) with hNdef
  have hT := (asymptoticallyTight_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec).cond hB hB0
  have hBr : μ.real B ≠ 0 := (ENNReal.toReal_pos hB0 (measure_ne_top _ _)).ne'
  have hmarg : ∀ k (c : Fin k → 𝓕), WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n ω => coordVec c (empProcLInf P hGi hG (fun i : Fin n => X i ω))) atTop (N k c) := by
    intro k c
    refine weakConv_of_lipschitz fun f hlip _ c' hc' => ?_
    obtain ⟨Kf, hKf⟩ := hlip
    have hlim := tendsto_setIntegral_coordVec_empProcLInf hX hind hid hFm hGi hG hf2 c f hKf hB
    have hfm : ∀ n, Measurable fun ω =>
        f (coordVec c (empProcLInf P hGi hG (fun i : Fin n => X i ω))) := fun n =>
      f.continuous.measurable.comp (measurable_coordVec_empProcLInf hX hFm hGi hG c n)
    have hfb : ∀ n, IsBoundedMap fun ω =>
        f (coordVec c (empProcLInf P hGi hG (fun i : Fin n => X i ω))) := fun n =>
      ⟨‖f‖, fun ω => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    have e : ∀ n, innerExp (ProbabilityTheory.cond μ B) (fun ω =>
        f (coordVec c (empProcLInf P hGi hG (fun i : Fin n => X i ω)))) =
        (μ.real B)⁻¹ * ∫ ω in B, f (coordVec c
          (empProcLInf P hGi hG (fun i : Fin n => X i ω))) ∂μ := fun n => by
      rw [innerExp_eq_integral (hfb n) (hfm n), ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hlim' : Tendsto (fun n => innerExp (ProbabilityTheory.cond μ B) (fun ω =>
        f (coordVec c (empProcLInf P hGi hG (fun i : Fin n => X i ω))))) atTop
        (𝓝 (∫ v, f v ∂(N k c))) := by
      simp_rw [e]
      have := hlim.const_mul (μ.real B)⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hBr, one_mul] at this
    exact hlim'.eventually (lt_mem_nhds hc')
  obtain ⟨LB, hLBp, hLBt, hW, hmargB⟩ := exists_weakConv_of_asymptoticallyTight N hT hmarg
  -- the limit `L` is tight: it is the tight limit of the Donsker theorem
  obtain ⟨L', hL'p, hL't, hL', -⟩ :=
    exists_weakConv_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec
  have hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K := by
    rw [← hL'.unique hL]
    exact hL't
  have hEq : LB = L := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLBt hLt fun k c => ?_
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
      integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable, hmargB k c g]
    -- the marginal of `L` is the Gaussian limit
    have h1 := hL (g.compContinuous ⟨coordVec c, continuous_coordVec c⟩)
    have hd := tendstoInDistribution_empProcLInf_marginal hX hind hid hFm hGi hG hf2 c
    have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ)
      (fun n => measurable_coordVec_empProcLInf hX hFm hGi hG c n) measurable_id).2 hd
    rw [Measure.map_id] at hw
    exact tendsto_nhds_unique (hw g) h1
  rw [← hEq]
  exact hW

end RenyiMixing

/-! ### Theorem 3.6.1: random limit `ν` -/

section RandomLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The comparison step for two sample sizes at one scale** (deterministic): if the partial
sums `S_k = ∑_{i<k} (f(yᵢ) − Pf)` oscillate by at most `x √m` on each of the `K ≥ 2` blocks of
`{0, …, m}`, and `p, q ≤ m` with `q > 0`, `|p − q| ≤ q/K` and `m ≤ D q`, then
`|𝔾_p f − 𝔾_q f| ≤ (2 + √2) x √D`. -/
theorem abs_empProc_sub_le_of_block {P : Measure 𝒳} {f : 𝒳 → ℝ} {y : ℕ → 𝒳} {m K p q : ℕ}
    {x D : ℝ} (hK : 2 ≤ K)
    (hb : ∀ j < K, ∀ p' ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∀ q' ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
        |centeredPartialSum P f y p' - centeredPartialSum P f y q'| ≤ x * √(m : ℝ))
    (hpm : p ≤ m) (hqm : q ≤ m) (hq0 : 0 < q) (hpq : |(p : ℝ) - q| ≤ q / K)
    (hmq : (m : ℝ) ≤ D * q) :
    |empProc P f (fun i : Fin p => y i) - empProc P f (fun i : Fin q => y i)| ≤
      (2 + √2) * x * √D := by
  set s : ℕ → ℝ := fun n => centeredPartialSum P f y n with hsdef
  have hK0 : 0 < K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hs0 : s 0 = 0 := by simp [hsdef, centeredPartialSum]
  have hx : 0 ≤ x * √(m : ℝ) := (abs_nonneg _).trans (hb 0 hK0 0 (by simp) 0 (by simp))
  have hqK : (q : ℝ) / K ≤ m / K := div_le_div_of_nonneg_right (by exact_mod_cast hqm) hKpos.le
  have hwin : ∀ a b : ℕ, a ≤ b → (b : ℝ) - a ≤ m / K → b ≤ a + m / K := by
    intro a b hab h
    have h1 : ((b - a : ℕ) : ℝ) * K ≤ m := by
      rw [Nat.cast_sub hab]
      rwa [le_div_iff₀ hKpos] at h
    have h2 : (b - a) * K ≤ m := by exact_mod_cast h1
    have := (Nat.le_div_iff_mul_le hK0).2 h2
    omega
  have hka : |s p - s q| ≤ 2 * (x * √(m : ℝ)) := by
    rcases le_total p q with h | h
    · refine abs_sub_le_two_mul_of_block hK0 hb h hqm (hwin p q h ?_)
      have := (abs_le.1 hpq).1
      linarith
    · rw [abs_sub_comm]
      refine abs_sub_le_two_mul_of_block hK0 hb h hpm (hwin q p h ?_)
      have := (abs_le.1 hpq).2
      linarith
  have hkb : |s p| ≤ K * (x * √(m : ℝ)) := abs_le_mul_of_block hK0 hs0 hb hpm
  have hqK2 : (q : ℝ) / K ≤ q / 2 := div_le_div_of_nonneg_left hqr.le (by norm_num) hKr
  have hp2 : (q : ℝ) / 2 ≤ p := by
    have := (abs_le.1 (hpq.trans hqK2)).1
    linarith
  have hmain := abs_div_sqrt_sub_div_sqrt_le (e := 1 / K) hqr hp2
    (by rw [one_div_mul_eq_div]; exact hpq) hka hkb
  have e1 := empProc_eq_centeredPartialSum P f y p
  have e2 := empProc_eq_centeredPartialSum P f y q
  rw [e1, e2, inv_mul_eq_div, inv_mul_eq_div]
  have hsq := Real.sqrt_pos.2 hqr
  have hD : 0 ≤ D := by
    by_contra hneg
    push Not at hneg
    have : D * q < 0 := mul_neg_of_neg_of_pos hneg hqr
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsm : √(m : ℝ) ≤ √D * √(q : ℝ) := by
    rw [← Real.sqrt_mul hD]
    exact Real.sqrt_le_sqrt hmq
  have hx0 : 0 ≤ x := by
    rcases (Real.sqrt_nonneg (m : ℝ)).eq_or_lt with h | h
    · -- `m = 0` forces `q = 0`
      have : (m : ℝ) = 0 := by rw [← Real.sqrt_eq_zero (Nat.cast_nonneg m)]; exact h.symm
      have : (q : ℝ) ≤ 0 := by have := (Nat.cast_le (α := ℝ)).2 hqm; linarith
      linarith
    · exact nonneg_of_mul_nonneg_left hx h
  have hb2 : (2 * (x * √(m : ℝ)) + √2 * (1 / K) * (K * (x * √(m : ℝ)))) / √(q : ℝ) =
      (2 + √2) * x * (√(m : ℝ) / √(q : ℝ)) := by
    field_simp
  rw [hb2] at hmain
  refine hmain.trans ?_
  have h22 : 0 ≤ (2 + √2) * x := mul_nonneg (by positivity) hx0
  refine mul_le_mul_of_nonneg_left ?_ h22
  rw [div_le_iff₀ hsq]
  exact hsm

end RandomLimit

/-! ### Theorem 3.6.1 -/

section RandomLimitMain

/-- A random variable `ν > 0` a.s. lies in some `[δ₀, M]` (`0 < δ₀ ≤ 1/2`, `M ≥ 1`) with
probability at least `1 − η`. -/
theorem exists_measure_lt_or_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ν : Ω → ℝ} (hνm : Measurable ν) (hν : ∀ᵐ ω ∂μ, 0 < ν ω) {η : ℝ}
    (hη : 0 < η) : ∃ δ₀ M : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ 1 ≤ M ∧
      μ {ω | ν ω < δ₀ ∨ M < ν ω} ≤ ENNReal.ofReal η := by
  set s : ℕ → Set Ω := fun k => {ω | ν ω < 1 / ((k : ℝ) + 2)} with hsdef
  set t : ℕ → Set Ω := fun k => {ω | (k : ℝ) + 1 < ν ω} with htdef
  have hs : Tendsto (μ ∘ s) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun k => (measurableSet_lt hνm measurable_const).nullMeasurableSet)
      (fun a b hab ω hω => by
        simp only [hsdef, Set.mem_ofPred_eq] at hω ⊢
        refine hω.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith) ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k, s k) = {ω | ¬ 0 < ν ω} := by
      ext ω
      simp only [hsdef, Set.mem_iInter, Set.mem_ofPred_eq, not_lt]
      constructor
      · intro h
        by_contra hpos
        push Not at hpos
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have := h k
        have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · intro h k
        exact h.trans_lt (by positivity)
    rwa [hI, ae_iff.1 hν] at h
  have ht : Tendsto (μ ∘ t) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := t)
      (fun k => (measurableSet_lt measurable_const hνm).nullMeasurableSet)
      (fun a b hab ω hω => by
        simp only [htdef, Set.mem_ofPred_eq] at hω ⊢
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith) ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k, t k) = ∅ := by
      ext ω
      simp only [htdef, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      obtain ⟨k, hk⟩ := exists_nat_ge (ν ω)
      exact ⟨k, by linarith⟩
    rwa [hI, measure_empty] at h
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hs _ hη2).and
    (ENNReal.tendsto_nhds_zero.1 ht _ hη2)).exists
  refine ⟨1 / ((k : ℝ) + 2), (k : ℝ) + 1, by positivity, ?_, by linarith [k.cast_nonneg (α := ℝ)],
    ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  · calc μ {ω | ν ω < 1 / ((k : ℝ) + 2) ∨ (k : ℝ) + 1 < ν ω} ≤ μ (s k ∪ t k) := le_rfl
      _ ≤ μ (s k) + μ (t k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hk.1 hk.2
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 3.6.1** (Donsker random sample size, p. 487), with a random limit. Let `𝓕` satisfy
the hypotheses of the library's Donsker theorem (`exists_weakConv_empProcLInf`: measurable
members in `L₂(P)` with an integrable envelope, finite `L₂(P)`-nets, asymptotic
`L₂(P)`-equicontinuity) and be pointwise separable, and let `𝔾ₙ ⇝ L` in `ℓ^∞(𝓕)` for a Borel
probability measure `L` (by `exists_weakConv_empProcLInf` and uniqueness of weak limits, `L` is
the law of a tight Brownian bridge; tightness is not a hypothesis). Let `N_n` be
`ℕ`-valued maps with `N_n / c_n → ν` in outer probability, for a deterministic real sequence
`c_n → ∞` and a random variable `ν` with `P(ν > 0) = 1`. Then `𝔾_{N_n} ⇝ L`.

Hypotheses dropped or weakened relative to the statement of the theorem: `N_n` need not be
measurable or positive (`N_n = 0` gives `𝔾₀ = 0`); as in the book (§3.6.1 preamble) it may
depend on the observations. The sequence `c_n` need not be integer valued. The random
variable `ν` must be measurable (the book's "random variable"); it may depend on the
observations and on anything else in the ambient σ-field.

Proof (the library's own route; the book argues through the Kiefer–Müller process at the random
time `ν`, the continuity of its paths and the identity `ν^{-1/2} ℤ(ν, ·) =ᵈ 𝔾` for independent
`ν`, none of which is formalized): restrict to `ν ∈ [δ₀, M]` and discretize `ν` on a grid of mesh
`h`, with cells `B_j`. On `B_j`, `𝔾_{N_n}` is uniformly close to `𝔾_{⌈c_n t_j⌉}` by the block
oscillations at the single scale `m_n = ⌈2Mc_n⌉` (`exists_measure_blockOsc_le`,
`abs_empProc_sub_le_of_block`), and `𝔾_{⌈c_n t_j⌉} ⇝ L` under `P(· | B_j)` by Rényi mixing
(`weakConv_cond_empProcLInf`). The closed-set form of the portmanteau theorem then gives
`limsup P*(𝔾_{N_n} ∈ F) ≤ L(F^ρ) + 4η` for every `ρ, η > 0`. -/
theorem weakConv_empProcLInf_randomIndex (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop L)
    {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {ν : Ω → ℝ}
    (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν ω|}) atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin (N n ω) => X i ω)) atTop L := by
  classical
  set P := μ.map (X 0) with hPdef
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  have : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  set Gp : ℕ → Ω → LInf 𝓕 := fun k ω => empProcLInf P hGi hG (fun i : Fin k => X i ω)
    with hGpdef
  have key : ∀ F : Set (LInf 𝓕), IsClosed F → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, μ {ω | Gp (N n ω) ω ∈ F} ≤
        L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
    intro F hF ρ hρ η hη
    obtain ⟨δ₀, M, hδ₀, hδ₀2, hM1, hE1⟩ := exists_measure_lt_or_lt_le hνm hνpos hη
    set D : ℝ := 3 * M / δ₀ with hDdef
    have hD : 0 < D := by positivity
    have hDδ : D * δ₀ = 3 * M := by rw [hDdef]; field_simp
    set x : ℝ := ρ / (4 * √D) with hxdef
    have hsD := Real.sqrt_pos.2 hD
    have hx : 0 < x := by positivity
    have hxD : (2 + √2) * x * √D ≤ ρ := by
      have h2 : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have : x * √D = ρ / 4 := by rw [hxdef]; field_simp
      rw [mul_assoc, this]
      have := mul_le_mul_of_nonneg_right h2.le (by positivity : (0 : ℝ) ≤ ρ / 4)
      linarith
    obtain ⟨K, hK2, hev⟩ := exists_measure_blockOsc_le hX hind hlaw hFm hf2 hGi hG hnet hsep
      haec hx hη
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    set h : ℝ := δ₀ / (3 * K) with hhdef
    have hh : 0 < h := by positivity
    have h3hK : 3 * h * K = δ₀ := by rw [hhdef]; field_simp
    have hhδ : h ≤ δ₀ / 2 :=
      div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
    have hhM : h ≤ M := by linarith
    set r : ℕ := ⌊(M - δ₀) / h⌋₊ + 1 with hrdef
    set B : ℕ → Set Ω := fun j => {ω | δ₀ ≤ ν ω ∧ ⌊(ν ω - δ₀) / h⌋₊ = j} with hBdef
    have hBm : ∀ j, MeasurableSet (B j) := fun j =>
      (measurableSet_le measurable_const hνm).inter
        (measurableSet_eq_fun ((hνm.sub_const _).div_const _).nat_floor measurable_const)
    set t : ℕ → ℝ := fun j => δ₀ + j * h with htdef
    have ht0 : ∀ j, δ₀ ≤ t j := fun j => by
      simp only [htdef]
      have : (0 : ℝ) ≤ j * h := by positivity
      linarith
    set a : ℕ → ℕ → ℕ := fun j n => ⌈c n * t j⌉₊ with hadef
    have ha : ∀ j, Tendsto (a j) atTop atTop := fun j =>
      tendsto_nat_ceil_atTop.comp (hc.atTop_mul_const (hδ₀.trans_le (ht0 j)))
    -- each cell: conditional portmanteau
    have hj : ∀ j, ∀ᶠ n in atTop,
        μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) ≤
          μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
      intro j
      by_cases hB0 : μ (B j) = 0
      · refine Eventually.of_forall fun n => ?_
        rw [hB0, zero_mul]
        exact le_of_le_of_eq (measure_mono Set.inter_subset_left) hB0
      · have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
        have hW := weakConv_cond_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec hL
          (hBm j) hB0
        have hWa : WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ (B j))
            (fun n ω => Gp (a j n) ω) atTop L := fun f => (hW f).comp (ha j)
        have hls := hWa.limsup_measure_le_of_isClosed (F := Metric.cthickening ρ F)
          Metric.isClosed_cthickening
        have hlt := hls.trans_lt (ENNReal.lt_add_right (measure_ne_top L _)
          (ENNReal.ofReal_pos.2 hη).ne')
        filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
        rw [ProbabilityTheory.cond_apply (hBm j)] at hn
        calc μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})
            = μ (B j) * ((μ (B j))⁻¹ *
                μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul]
          _ ≤ _ := mul_le_mul_right hn.le _
    have hall := (Filter.eventually_all_finset (Finset.range r)).2 fun j _ => hj j
    have hE2 := (ENNReal.tendsto_nhds_zero.1 (hN h hh)) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.2 hη)
    have hm : Tendsto (fun n => ⌈2 * M * c n⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (hc.const_mul_atTop (by positivity))
    filter_upwards [hall, hE2, hc.eventually_ge_atTop (1 / h), hm.eventually_ge_atTop m₀]
      with n hn hn2 hcn hmn
    set m : ℕ := ⌈2 * M * c n⌉₊ with hmdef
    have hcpos : 0 < c n := lt_of_lt_of_le (by positivity) hcn
    have hhc : 1 ≤ h * c n := by rwa [div_le_iff₀ hh, mul_comm] at hcn
    have hMc : 1 ≤ M * c n := hhc.trans (mul_le_mul_of_nonneg_right hhM hcpos.le)
    have hm1 : 2 * M * c n ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < 2 * M * c n + 1 := Nat.ceil_lt_add_one (by positivity)
    -- the events
    set E1 : Set Ω := {ω | ν ω < δ₀ ∨ M < ν ω}
    set E2 : Set Ω := {ω | h < |(N n ω : ℝ) / c n - ν ω|}
    set E3 : Set Ω := {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => X i ω) p -
          centeredPartialSum P f (fun i => X i ω) q|}
    have hincl : {ω | Gp (N n ω) ω ∈ F} ⊆ E1 ∪ E2 ∪ E3 ∪
        ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
      simp only [E1, Set.mem_ofPred_eq, not_or, not_lt] at h1
      simp only [E2, Set.mem_ofPred_eq, not_lt] at h2
      simp only [E3, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h3
      obtain ⟨hν1, hν2⟩ := h1
      set j : ℕ := ⌊(ν ω - δ₀) / h⌋₊ with hjdef
      have hνδ : 0 ≤ (ν ω - δ₀) / h := div_nonneg (by linarith) hh.le
      have hjr : j ∈ Finset.range r := by
        refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
        exact div_le_div_of_nonneg_right (by linarith) hh.le
      have hBj : ω ∈ B j := ⟨hν1, rfl⟩
      refine h4 (Set.mem_biUnion hjr ⟨hBj, ?_⟩)
      -- the cell bounds
      have hj1 : (j : ℝ) ≤ (ν ω - δ₀) / h := Nat.floor_le hνδ
      have hj2 : (ν ω - δ₀) / h < j + 1 := Nat.lt_floor_add_one _
      have ht1 : t j ≤ ν ω := by
        simp only [htdef]; rw [le_div_iff₀ hh] at hj1; linarith
      have ht2 : ν ω < t j + h := by
        simp only [htdef]; rw [div_lt_iff₀ hh] at hj2; linarith
      have hNc : |(N n ω : ℝ) - c n * ν ω| ≤ h * c n := by
        have e : (N n ω : ℝ) / c n - ν ω = ((N n ω : ℝ) - c n * ν ω) / c n := by
          field_simp
        rw [e, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos] at h2
        exact h2
      set p : ℕ := N n ω with hpdef
      set q : ℕ := a j n with hqdef
      have hq1 : c n * t j ≤ q := Nat.le_ceil _
      have hq2 : (q : ℝ) < c n * t j + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hcpos.le (hδ₀.le.trans (ht0 j)))
      have hct1 : c n * t j ≤ c n * ν ω := mul_le_mul_of_nonneg_left ht1 hcpos.le
      have hct2 : c n * ν ω ≤ c n * t j + h * c n := by
        have := mul_lt_mul_of_pos_left ht2 hcpos
        linarith
      have hcδ : c n * δ₀ ≤ c n * t j := mul_le_mul_of_nonneg_left (ht0 j) hcpos.le
      have hcM : c n * ν ω ≤ M * c n := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hν2 hcpos.le
      have hhcM : h * c n ≤ M * c n := mul_le_mul_of_nonneg_right hhM hcpos.le
      have e1 := abs_le.1 hNc
      have hqδ : c n * δ₀ ≤ q := hcδ.trans hq1
      have hpq : |(p : ℝ) - q| ≤ q / K := by
        have hKpos : (0 : ℝ) < K := by linarith
        rw [le_div_iff₀ hKpos]
        have hd : |(p : ℝ) - q| ≤ 3 * h * c n := by
          rw [abs_le]; constructor <;> linarith
        calc |(p : ℝ) - q| * K ≤ 3 * h * c n * K := mul_le_mul_of_nonneg_right hd hKpos.le
          _ = c n * δ₀ := by rw [← h3hK]; ring
          _ ≤ q := hqδ
      have hpm : p ≤ m := by
        have : (p : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hqm : q ≤ m := by
        have : (q : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hq0 : 0 < q := by
        have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqδ
        exact_mod_cast this
      have hmq : (m : ℝ) ≤ D * q := by
        have h1 : D * (c n * δ₀) = 3 * M * c n := by rw [← hDδ]; ring
        have h2 : D * (c n * δ₀) ≤ D * q := mul_le_mul_of_nonneg_left hqδ hD.le
        linarith
      refine Metric.mem_cthickening_of_dist_le _ (Gp (N n ω) ω) ρ F hω ?_
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le hρ.le fun f => ?_
      have hb : ∀ j' < K, ∀ p' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
          ∀ q' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
            |centeredPartialSum P f (fun i => X i ω) p' -
              centeredPartialSum P f (fun i => X i ω) q'| ≤ x * √(m : ℝ) :=
        fun j' hj' p' hp' q' hq' => h3 j' hj' p' hp' q' hq' f f.2
      have := abs_empProc_sub_le_of_block hK2 hb hpm hqm hq0 hpq hmq
      simp only [hGpdef, FunLike.coe_sub, Pi.sub_apply, empProcLInf_apply, Real.norm_eq_abs]
      rw [abs_sub_comm]
      exact this.trans hxD
    -- the bound
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range r)) B := fun j _ j' _ hjj' =>
      Set.disjoint_left.2 fun ω h1 h2 => hjj' (h1.2.symm.trans h2.2)
    have hsumB : ∑ j ∈ Finset.range r, μ (B j) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj fun j _ => hBm j]
      exact prob_le_one
    calc μ {ω | Gp (N n ω) ω ∈ F}
        ≤ μ (E1 ∪ E2 ∪ E3 ∪
          ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) :=
          measure_mono hincl
      _ ≤ μ E1 + μ E2 + μ E3 + ∑ j ∈ Finset.range r,
          μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le _ _))
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          ∑ j ∈ Finset.range r, μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) :=
          add_le_add (add_le_add (add_le_add hE1 hn2) (hm₀ m hmn))
            (Finset.sum_le_sum fun j hj => hn j hj)
      _ = ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          (∑ j ∈ Finset.range r, μ (B j)) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          1 * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by gcongr
      _ = L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
          rw [one_mul, show (4 : ℝ) * η = η + η + η + η by ring,
            ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_add (by positivity) hη.le,
            ENNReal.ofReal_add hη.le hη.le]
          ring
  -- the closed-set criterion
  refine weakConv_of_forall_isClosed fun F hF => ENNReal.le_of_forall_pos_le_add
    fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have hth := tendsto_measure_cthickening_of_isClosed (μ := L) ⟨1, one_pos, measure_ne_top _ _⟩
    hF
  have hlt : L F < L F + (ε / 2 : ℝ≥0) :=
    ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hε.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hth.eventually (gt_mem_nhds hlt))
  have hρ : L (Metric.cthickening (δ / 2) F) < L F + (ε / 2 : ℝ≥0) :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hb := key F hF (δ / 2) (half_pos hδ) (ε / 8) (by positivity)
  refine (limsup_le_of_le (h := hb)).trans ?_
  have e : ENNReal.ofReal (4 * ((ε : ℝ) / 8)) = ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show 4 * ((ε : ℝ) / 8) = ((ε / 2 : ℝ≥0) : ℝ) by push_cast; ring, ENNReal.ofReal_coe_nnreal]
  rw [e]
  calc L (Metric.cthickening (δ / 2) F) + ((ε / 2 : ℝ≥0) : ℝ≥0∞)
      ≤ L F + (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := add_le_add hρ.le le_rfl
    _ = L F + ε := by
        rw [add_assoc, ← ENNReal.coe_add, add_halves]

end RandomLimitMain

/-! ### The book's statements -/

section BookForms

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 3.6.1** (Donsker random sample size, p. 487), the book's form: for a Donsker class
(the library's `L₂` form of `exists_weakConv_empProcLInf`, plus pointwise separability) and
`ℕ`-valued `N_n` with `N_n / c_n → ν` in outer probability, `c_n → ∞` deterministic and `ν` a
random variable with `P(ν > 0) = 1`, the processes `𝔾_{N_n}` and `𝔾_n` converge weakly in
`ℓ^∞(𝓕)` to the same tight Borel law `L` (a tight Brownian bridge: its marginals are centered
normal with covariance `cov(f(X₀), g(X₀))`). See `weakConv_empProcLInf_randomIndex` for the
hypotheses dropped relative to the book. -/
theorem exists_weakConv_empProcLInf_randomIndex (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖)
    {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {ν : Ω → ℝ}
    (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν ω|}) atTop (𝓝 0)) :
    ∃ L : Measure (LInf 𝓕), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop L ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin (N n ω) => X i ω)) atTop L ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂L =
          ∫ v, g v ∂(multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) := by
  obtain ⟨L, hLp, hLt, hL, hmarg⟩ :=
    exists_weakConv_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec
  have := hLp
  exact ⟨L, hLp, hLt, hL, weakConv_empProcLInf_randomIndex hX hind hid hFm hGi hG hf2 hnet haec
    hsep hL hc hνm hνpos hN, hmarg⟩

/-- **Non-vacuity: Theorem 3.6.1 for VC-subgraph classes** (with Theorems 2.5.2 and 2.6.8, as in
`exists_weakConv_empProcLInf_of_vc`): for a nonempty pointwise separable VC-subgraph class of
measurable functions with a measurable square-integrable envelope `F`, and `N_n / c_n → ν` in
outer probability (`c_n → ∞`, `ν` a random variable with `P(ν > 0) = 1`), `𝔾_n` and
`𝔾_{N_n}` converge weakly in `ℓ^∞(𝓕)` to the same tight law with Gaussian marginals. -/
theorem exists_weakConv_empProcLInf_randomIndex_of_vc (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 (μ.map (X 0))) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖)
    {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {ν : Ω → ℝ}
    (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν ω|}) atTop (𝓝 0)) :
    ∃ L : Measure (LInf 𝓕), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hF2.integrable one_le_two) hF (fun i : Fin n => X i ω)) atTop L ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hF2.integrable one_le_two) hF (fun i : Fin (N n ω) => X i ω)) atTop L ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂L =
          ∫ v, g v ∂(multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) :=
  exists_weakConv_empProcLInf_randomIndex hX hind hid h𝓕m (hF2.integrable one_le_two) hF
    (fun f hf => (memLp_comp_of_envelope (hX 0) hF2 (h𝓕m f hf) (hF f hf)).1)
    (fun _ hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc μ X hX hind hid hVC h𝓕m hFm hF hF2
      hsep hx hη) hsep hc hνm hνpos hN

end BookForms

end EmpiricalProcess
