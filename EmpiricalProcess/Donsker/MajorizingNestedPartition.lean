/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GaussianDominatedCLT

/-!
# Lemma 2.11.21: nested partitions from a majorizing measure

van der Vaart and Wellner (2023), §2.11.2, **Lemma 2.11.21** (p. 310; proof pp. 310–311).

Let `(T, d)` be a semimetric space and `μ` a Borel probability measure on `T` with the
continuity condition (2.11.22)

`lim_{δ ↓ 0} sup_t ∫₀^δ √(log(1/μ(B(t, ε)))) dε = 0`.

Then there are a probability measure `m` on `T` and nested measurable partitions
`T = ⋃ᵢ T_{qi}` with `diam T_{qi} ≤ 2^{−q}` such that

`lim_{q₀ → ∞} sup_t ∑_{q > q₀} 2^{−q} √(log(1/m(T_q t))) = 0`,

where `T_q t` is the set of the `q`th partition that contains `t`.

## Main declarations

* `exists_pos_le_measure_closedBall_of_pos`: under (2.11.22) the balls of every fixed radius
  have masses bounded below by a positive constant.
* `exists_greedy_partition`: the greedy partition at one scale `δ` (pp. 310–311): finitely many
  measurable sets of diameter at most `4δ`, with weights `w` of total mass at most `1` such that
  `μ(B(t, δ)) ≤ 2 w(T_t)`.
* `exists_nested_partition_of_majorizing`: **Lemma 2.11.21**.

## Relation to the book

* The condition (2.11.22) is used in the form of the rest of the library,
  `lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0` with closed balls and
  `ψ₂⁻¹(1/x) = √(log(1 + 1/x))` (the form in which Proposition 2.2.21 produces the measure).
  Since `√(log(1/x)) ≤ √(log(1 + 1/x)) ≤ √(log 2) + √(log(1/x))` for `0 < x ≤ 1`, the two
  conditions are equivalent.
* Corrected constants. In the book's construction at scale `δ` the sets
  `B(tᵢ, 2δ) − ⋃_{j<i} B(t_j, 2δ)` have diameter at most `4δ`, not `2δ` (p. 310), so the book's
  choice `δ = 2^{−q−1}` gives diameters at most `2^{1−q}`. Here `δ = 2^{−q−2}`, which gives the
  claimed bound `2^{−q}`.
* The measure `m = ∑_q 2^{−q} m_q` of the book's proof (p. 311) is a subprobability measure
  (its total mass can be `< 1`, as the book itself notes), while the lemma claims a probability
  measure. Here the measure is topped up to a probability measure by a point mass of size
  `1 − m(T)`, which only increases the masses `m(T_q t)`. The levels are indexed from `q = 0`
  here and from `q = 1` in the book, so the book's weights `2^{−q}` appear as `2^{−q−1}`; with
  either indexing the measure before the top-up has total mass at most `1`.
* The near-maximizers of the greedy construction are taken with ratio `r = 1/2`.
* The conclusion is stated with finite partial sums: for every `η > 0` there is `q₀` with
  `∑_{q₀ < q ≤ Q} 2^{−q} √(log(1/m(T_q t))) ≤ η` for all `t` and `Q`. Since the terms are
  nonnegative (`m ≤ 1`), this is the book's limit statement.
* Nothing beyond the hypothesis is used: no separability or completeness of `T`. The partition
  sets are measurable for every σ-algebra containing the open sets, and the partitions are
  finite at every level.

The proof follows the book: a greedy covering at each scale `2^{−q−2}` by sets around
near-maximizers of `t ↦ μ(B(t, 2^{−q−2}))`, the common refinement of the first `q + 1`
coverings as the `q`th partition, and a discrete measure that gives each set of the `q`th
partition the mass `2^{−q−1}` times the product of the weights of the coverings that define it.

## Non-vacuity

`tendsto_majorizing_uniformTwoPointLaw` and `exists_nested_partition_uniformTwoPointLaw`: the
hypothesis holds for the uniform law on the two-point space `{0, 1} ⊆ ℝ` (every ball has mass at
least `1/2`), and there the partitions separate the two points from level `1` on
(`label_ne_of_twoPoint`). An infinite
example (Lebesgue measure on `[0, 1]` with `d(s, t) = (2|s − t|)^{1/2}`) is described in
`EmpiricalProcess.Donsker.GaussianDominatedCLT` but not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real Metric
open scoped ENNReal NNReal Topology

/-! ### Elementary inequalities -/

section Elementary

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : 0 ≤ √a * √b := by positivity
  nlinarith

/-- `√(∑ xᵢ) ≤ ∑ √xᵢ` for nonnegative `xᵢ`. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    √(∑ i ∈ s, x i) ≤ ∑ i ∈ s, √(x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    calc √(x a + ∑ i ∈ s, x i) ≤ √(x a) + √(∑ i ∈ s, x i) :=
          sqrt_add_le_sqrt_add_sqrt hxa (Finset.sum_nonneg hs)
      _ ≤ √(x a) + ∑ i ∈ s, √(x i) := by gcongr; exact ih hs

/-- The geometric tail `∑_{a ≤ q ≤ Q} 2^{−(q − p)} ≤ 2 · 2^{−(a − p)}` for `p ≤ a`. -/
theorem sum_Icc_half_pow_sub_le {p a : ℕ} (hpa : p ≤ a) (Q : ℕ) :
    ∑ q ∈ Finset.Icc a Q, (1 / 2 : ℝ) ^ (q - p) ≤ 2 * (1 / 2) ^ (a - p) := by
  rcases le_or_gt a Q with haQ | haQ
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hre : ∀ k ∈ Finset.range (Q + 1 - a),
        (1 / 2 : ℝ) ^ (a + k - p) = (1 / 2) ^ (a - p) * (1 / 2) ^ k := by
      intro k _
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, mul_comm]
    gcongr
    exact sum_geometric_two_le _
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **A uniform Kronecker-type tail bound.** If `b_p(t) ≥ 0` is bounded in `t` for each `p` and
`sup_t ∑_{p ≥ P} b_p(t) → 0`, then
`sup_t ∑_{q > q₀} ∑_{p ≤ q} 2^{−(q − p)} b_p(t) → 0` as `q₀ → ∞` (in finite partial sums). -/
theorem tail_sum_sum_half_pow_mul_le {T : Type*} {b : ℕ → T → ℝ} (hb0 : ∀ p t, 0 ≤ b p t)
    (hbB : ∀ p, ∃ B : ℝ, ∀ t, b p t ≤ B)
    (htail : ∀ η : ℝ, 0 < η → ∃ P : ℕ, ∀ t Q, ∑ p ∈ Finset.Ico P Q, b p t ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ q₀ : ℕ, ∀ t Q, ∑ q ∈ Finset.Ioc q₀ Q,
      ∑ p ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ (q - p) * b p t ≤ η := by
  classical
  intro η hη
  obtain ⟨P, hP⟩ := htail (η / 4) (by positivity)
  choose B hB using hbB
  set S : ℝ := ∑ p ∈ Finset.range P, max (B p) 0 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => le_max_right _ _
  -- choose `q₀ ≥ P` with `2 · 2^{−(q₀ + 1 − P)} S ≤ η / 2`
  have hlim : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k * S) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
    simpa using this.mul_const S
  obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η / 2))).exists
  refine ⟨P + k, fun t Q => ?_⟩
  rw [Finset.sum_comm' (t' := Finset.range (Q + 1))
    (s' := fun p => Finset.Icc (max (P + k + 1) p) Q) (fun q p => by
      simp only [Finset.mem_Ioc, Finset.mem_range, Finset.mem_Icc, max_le_iff]
      omega)]
  have hinner : ∀ p ∈ Finset.range (Q + 1),
      ∑ q ∈ Finset.Icc (max (P + k + 1) p) Q, (1 / 2 : ℝ) ^ (q - p) * b p t ≤
        2 * (1 / 2) ^ (max (P + k + 1) p - p) * b p t := by
    intro p _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_Icc_half_pow_sub_le (le_max_right _ _) Q) (hb0 p t)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Q + 1)) (· < P)]
  have h1 : ∑ p ∈ (Finset.range (Q + 1)).filter (· < P),
      2 * (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) * b p t ≤ η / 2 := by
    calc ∑ p ∈ (Finset.range (Q + 1)).filter (· < P),
          2 * (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) * b p t
        ≤ ∑ p ∈ Finset.range P, 2 * (1 / 2 : ℝ) ^ k * max (B p) 0 := by
          refine (Finset.sum_le_sum fun p hp => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_)
          · have hpP : p < P := (Finset.mem_filter.1 hp).2
            have hexp : (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) ≤ (1 / 2) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hb := hb0 p t
            have hbm : b p t ≤ max (B p) 0 := (hB p t).trans (le_max_left _ _)
            calc 2 * (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) * b p t
                ≤ 2 * (1 / 2) ^ k * b p t := by gcongr
              _ ≤ 2 * (1 / 2) ^ k * max (B p) 0 := by gcongr
          · exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
          · positivity
      _ = 2 * (1 / 2 : ℝ) ^ k * S := by rw [hSdef, Finset.mul_sum]
      _ ≤ η / 2 := hk
  have h2 : ∑ p ∈ (Finset.range (Q + 1)).filter (fun p => ¬ p < P),
      2 * (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) * b p t ≤ η / 2 := by
    calc ∑ p ∈ (Finset.range (Q + 1)).filter (fun p => ¬ p < P),
          2 * (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) * b p t
        ≤ ∑ p ∈ Finset.Ico P (Q + 1), 2 * b p t := by
          refine (Finset.sum_le_sum fun p _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_)
          · have hexp : (1 / 2 : ℝ) ^ (max (P + k + 1) p - p) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            have hb := hb0 p t
            nlinarith
          · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
            rw [Finset.mem_range] at hp1
            exact Finset.mem_Ico.2 ⟨by omega, hp1⟩
          · have := hb0 p t
            positivity
      _ = 2 * ∑ p ∈ Finset.Ico P (Q + 1), b p t := by rw [Finset.mul_sum]
      _ ≤ 2 * (η / 4) := by gcongr; exact hP t (Q + 1)
      _ = η / 2 := by ring
  linarith

end Elementary

/-! ### Lower bounds on the masses of balls -/

section Balls

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Under (2.11.22) the balls of every fixed radius `δ > 0` have masses bounded below by a
positive constant (the first step of the proof of Lemma 2.11.21, p. 310). -/
theorem exists_pos_le_measure_closedBall_of_pos (μ : Measure T)
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ t : T, ENNReal.ofReal c ≤ μ (closedBall t δ) := by
  have hev := hμ.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  obtain ⟨δ₀, hδ₀, hδ₀mem⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have hδ₀pos : (0 : ℝ) < δ₀ := hδ₀mem.1
  set a := δ₀ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hx₀0 : (0 : ℝ) ≤ 2 / δ₀ + 1 := by
    have : 0 < 2 / δ₀ := div_pos two_pos hδ₀pos
    linarith
  set x₀ : ℝ≥0 := ⟨2 / δ₀ + 1, hx₀0⟩ with hx₀
  have hψ : 0 < psiExp 2 x₀ := by
    unfold psiExp
    have : (0 : ℝ) < (x₀ : ℝ) ^ (2 : ℝ) := by
      have : (0 : ℝ) < x₀ := by
        show (0 : ℝ) < 2 / δ₀ + 1
        have : 0 < 2 / δ₀ := div_pos two_pos hδ₀pos
        linarith
      positivity
    linarith [Real.add_one_lt_exp this.ne']
  refine ⟨1 / psiExp 2 x₀, by positivity, fun t => ?_⟩
  have hmono : ∀ ε ∈ Ioo (0 : ℝ) a, mmIntegrand μ t a ≤ mmIntegrand μ t ε := by
    intro ε hε
    unfold mmIntegrand
    refine youngInv_mono _ (ENNReal.inv_le_inv.2 (measure_mono ?_))
    rw [closedEBall_ofReal hε.1.le, closedEBall_ofReal ha0.le]
    exact closedBall_subset_closedBall hε.2.le
  have hint : ENNReal.ofReal a * mmIntegrand μ t a ≤ 1 := by
    calc ENNReal.ofReal a * mmIntegrand μ t a = ∫⁻ _ in Ioo 0 a, mmIntegrand μ t a := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∫⁻ ε in Ioo 0 a, mmIntegrand μ t ε := setLIntegral_mono' measurableSet_Ioo hmono
      _ ≤ ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε :=
          lintegral_mono_set (Ioo_subset_Ioo_right (by rw [ha]; linarith))
      _ ≤ ⨆ t, ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε := le_iSup (fun t =>
          ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε) t
      _ ≤ 1 := hδ₀
  have hle : mmIntegrand μ t a ≤ ENNReal.ofReal (2 / δ₀) := by
    have h1 : mmIntegrand μ t a ≤ 1 / ENNReal.ofReal a := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hint
    refine h1.trans (le_of_eq ?_)
    rw [one_div, ← ENNReal.ofReal_inv_of_pos ha0, ha]
    congr 1
    field_simp
  have hlt : (μ (closedEBall t (ENNReal.ofReal a)))⁻¹ < youngExt (psiExp 2) x₀ := by
    by_contra h
    push Not at h
    have := (youngInv_le_iff.1 hle) x₀ h
    have h2 : ((x₀ : ℝ≥0∞)) = ENNReal.ofReal (2 / δ₀ + 1) := by
      rw [hx₀]
      exact (ENNReal.ofReal_eq_coe_nnreal hx₀0).symm
    rw [h2] at this
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    linarith
  rw [youngExt_coe] at hlt
  have hne : μ (closedEBall t (ENNReal.ofReal a)) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero] at hlt
    exact absurd hlt (not_lt.2 le_top)
  rw [ENNReal.inv_lt_iff_inv_lt, ← ENNReal.ofReal_inv_of_pos hψ] at hlt
  rw [closedEBall_ofReal ha0.le] at hlt
  rw [one_div]
  refine hlt.le.trans (measure_mono (closedBall_subset_closedBall ?_))
  rw [ha]
  linarith [hδ₀mem.2]

end Balls

/-! ### The greedy partition at one scale -/

section Greedy

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- A near-maximizer of `u ↦ μ(B(u, δ))` over a nonempty set `S`: a point `s ∈ S` with
`μ(B(u, δ)) ≤ 2 μ(B(s, δ))` for every `u ∈ S` (the ratio `r = 1/2` in the proof of
Lemma 2.11.21, p. 310). -/
theorem exists_near_max_measure_closedBall (μ : Measure T) [IsFiniteMeasure μ] (δ : ℝ)
    {S : Set T} (hS : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, μ (closedBall u δ) ≤ 2 * μ (closedBall s δ) := by
  set M := ⨆ u ∈ S, μ (closedBall u δ) with hMdef
  have hle : ∀ u ∈ S, μ (closedBall u δ) ≤ M := fun u hu =>
    le_iSup₂ (f := fun u (_ : u ∈ S) => μ (closedBall u δ)) u hu
  by_cases hM : M = 0
  · obtain ⟨s, hs⟩ := hS
    refine ⟨s, hs, fun u hu => ?_⟩
    have := hle u hu
    rw [hM, nonpos_iff_eq_zero] at this
    rw [this]
    exact bot_le
  · have hMt : M ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ univ)
      (iSup₂_le fun u _ => measure_mono (subset_univ _))
    have hlt : M / 2 < M := ENNReal.half_lt_self hM hMt
    rw [hMdef] at hlt
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hsS, hs⟩ := lt_iSup_iff.1 hs
    refine ⟨s, hsS, fun u hu => (hle u hu).trans ?_⟩
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    exact hs.le

variable [OpensMeasurableSpace T]

/-- **The greedy partition at scale `δ`** (proof of Lemma 2.11.21, pp. 310–311). Let `μ` be a
probability measure whose balls of radius `δ` have masses at least `c > 0`. Choose `t₁`
nearly maximizing `μ(B(t, δ))`, let `T₁ = B(t₁, 2δ)`, choose `t₂` nearly maximizing over
`T − T₁`, let `T₂ = B(t₂, 2δ) − T₁`, and so on. The process stops after at most `1/c` steps
(the balls `B(tᵢ, δ)` are disjoint), and gives a partition `T = ⋃_{k < N} T_k` by the labels
`ℓ`, into measurable sets of diameter at most `4δ`, with weights `w_k = μ(B(t_k, δ))` of total
mass at most `1` and `μ(B(t, δ)) ≤ 2 w_{ℓ(t)}`. -/
theorem exists_greedy_partition (μ : Measure T) [IsProbabilityMeasure μ] {δ : ℝ} {c : ℝ}
    (hc : 0 < c) (hball : ∀ t, ENNReal.ofReal c ≤ μ (closedBall t δ)) :
    ∃ (N : ℕ) (ℓ : T → ℕ) (w : ℕ → ℝ≥0∞), (∀ t, ℓ t < N) ∧
      (∀ k, MeasurableSet {t | ℓ t = k}) ∧ (∀ s t, ℓ s = ℓ t → dist s t ≤ 4 * δ) ∧
      (∑ k ∈ Finset.range N, w k ≤ 1) ∧ ∀ t, μ (closedBall t δ) ≤ 2 * w (ℓ t) := by
  classical
  have hne : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨t₀⟩ := hne
  -- the greedy step
  let pick : Set T → T := fun S =>
    if h : S.Nonempty then (exists_near_max_measure_closedBall μ δ h).choose else t₀
  have hpick : ∀ S : Set T, S.Nonempty → pick S ∈ S ∧
      ∀ u ∈ S, μ (closedBall u δ) ≤ 2 * μ (closedBall (pick S) δ) := by
    intro S hS
    simp only [pick, dite_eq_left hS]
    exact (exists_near_max_measure_closedBall μ δ hS).choose_spec
  let S : ℕ → Set T := fun k => Nat.rec univ (fun _ R => R \ closedBall (pick R) (2 * δ)) k
  have hS0 : S 0 = univ := rfl
  have hSs : ∀ k, S (k + 1) = S k \ closedBall (pick (S k)) (2 * δ) := fun k => rfl
  set x : ℕ → T := fun k => pick (S k) with hxdef
  have hanti : Antitone S := antitone_nat_of_succ_le fun k => by
    rw [hSs]; exact sdiff_subset
  have hSm : ∀ k, MeasurableSet (S k) := by
    intro k
    induction k with
    | zero => rw [hS0]; exact MeasurableSet.univ
    | succ k ih => rw [hSs]; exact ih.diff measurableSet_closedBall
  -- separation of the chosen points
  have hsep : ∀ i k, i < k → (S k).Nonempty → 2 * δ < dist (x k) (x i) := by
    intro i k hik hk
    have hxk : x k ∈ S k := (hpick _ hk).1
    have : x k ∈ S (i + 1) := hanti (Nat.succ_le_of_lt hik) hxk
    rw [hSs] at this
    have h := this.2
    rw [mem_closedBall, not_le] at h
    exact h
  -- the δ-balls around the points chosen while the remaining set is nonempty are disjoint
  let B : ℕ → Set T := fun k => if (S k).Nonempty then closedBall (x k) δ else ∅
  have hBm : ∀ k, MeasurableSet (B k) := fun k => by
    simp only [B]
    split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.empty
  have hBdisj : ∀ n, Set.PairwiseDisjoint (↑(Finset.range n)) B := by
    intro n i _ k _ hik
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    simp only [B] at hy hy'
    by_cases hi : (S i).Nonempty
    swap
    · rw [ite_eq_right hi] at hy; exact hy
    by_cases hk : (S k).Nonempty
    swap
    · rw [ite_eq_right hk] at hy'; exact hy'
    rw [ite_eq_left hi] at hy
    rw [ite_eq_left hk] at hy'
    have key : ∀ i k, i < k → (S k).Nonempty → y ∈ closedBall (x i) δ →
        y ∈ closedBall (x k) δ → False := by
      intro i k hik hk hyi hyk
      have h1 := hsep i k hik hk
      rw [mem_closedBall] at hyi hyk
      have := dist_triangle (x k) y (x i)
      rw [dist_comm] at hyk
      linarith
    rcases lt_or_gt_of_ne hik with h | h
    · exact key i k h hk hy hy'
    · exact key k i h hi hy' hy
  have hBsum : ∀ n, ∑ k ∈ Finset.range n, μ (B k) ≤ 1 := by
    intro n
    rw [← measure_biUnion_finset (hBdisj n) fun k _ => hBm k]
    exact prob_le_one
  -- termination
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  have hSN : S N = ∅ := by
    by_contra hne'
    have hNe : (S N).Nonempty := nonempty_iff_ne_empty.2 hne'
    have hge : ∑ k ∈ Finset.range (N + 1), μ (B k) ≥ (N + 1 : ℕ) * ENNReal.ofReal c := by
      calc ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c =
            ∑ _k ∈ Finset.range (N + 1), ENNReal.ofReal c := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (N + 1), μ (B k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            have hSk : (S k).Nonempty := hNe.mono (hanti hkN)
            simp only [B, ite_eq_left hSk]
            exact hball _
    have h1 := hge.trans (hBsum (N + 1))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_one] at h1
    rw [div_lt_iff₀ hc] at hN
    push_cast at h1
    nlinarith
  -- the labels
  have hex : ∀ t, ∃ k, t ∉ S (k + 1) := fun t =>
    ⟨N, fun h => by have h' := hanti (Nat.le_succ N) h; rw [hSN] at h'; exact h'⟩
  have hdec : ∀ t, DecidablePred fun n => t ∉ S (n + 1) := fun t => Classical.decPred _
  let ℓ : T → ℕ := fun t => Nat.find (hex t)
  have hℓmem : ∀ t, t ∈ S (ℓ t) := by
    intro t
    rcases Nat.eq_zero_or_pos (ℓ t) with h0 | hpos
    · rw [h0, hS0]; exact mem_univ t
    · obtain ⟨k, hk⟩ : ∃ k, ℓ t = k + 1 := ⟨ℓ t - 1, by omega⟩
      have h1 : ¬ t ∉ S (k + 1) := Nat.find_min (hex t) (by show k < ℓ t; omega)
      rw [hk]
      exact not_not.1 h1
  have hℓnot : ∀ t, t ∉ S (ℓ t + 1) := fun t => Nat.find_spec (hex t)
  have hcell : ∀ k, {t | ℓ t = k} = S k \ S (k + 1) := by
    intro k
    ext t
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro rfl; exact ⟨hℓmem t, hℓnot t⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Nat.find_min' (hex t) h2) ?_
      by_contra hlt
      push Not at hlt
      exact hℓnot t (hanti (Nat.succ_le_of_lt hlt) h1)
  have hclose : ∀ t, dist t (x (ℓ t)) ≤ 2 * δ := by
    intro t
    have h := hℓnot t
    rw [hSs] at h
    have : t ∈ closedBall (pick (S (ℓ t))) (2 * δ) := by
      by_contra hc'
      exact h ⟨hℓmem t, hc'⟩
    exact this
  refine ⟨N + 1, ℓ, fun k => μ (B k), fun t => ?_, fun k => ?_, fun s t hst => ?_,
    hBsum (N + 1), fun t => ?_⟩
  · exact Nat.lt_succ_of_le (Nat.find_min' (hex t) (by
      intro h; have h' := hanti (Nat.le_succ N) h; rw [hSN] at h'; exact h'))
  · rw [hcell]; exact (hSm k).diff (hSm (k + 1))
  · have h1 := hclose s
    have h2 := hclose t
    rw [hst] at h1
    have := dist_triangle s (x (ℓ t)) t
    rw [dist_comm (x (ℓ t)) t] at this
    linarith
  · have hSk : (S (ℓ t)).Nonempty := ⟨t, hℓmem t⟩
    simp only [B, ite_eq_left hSk]
    exact (hpick _ hSk).2 t (hℓmem t)

end Greedy

/-! ### Lemma 2.11.21 -/

section Main

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

/-- `∑_{P ≤ p < Q} 2^{−p} ≤ 2 · 2^{−P}`. -/
theorem sum_Ico_half_pow_le (P Q : ℕ) :
    ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p ≤ 2 * (1 / 2) ^ P := by
  have h := sum_Icc_half_pow_sub_le (p := 0) (Nat.zero_le P) Q
  simp only [Nat.sub_zero] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun p _ _ => by positivity) h
  rw [Finset.mem_Ico] at hp
  rw [Finset.mem_Icc]
  omega

omit [OpensMeasurableSpace T] in
/-- The single-scale terms of the proof of Lemma 2.11.21: with `δ_p = 2^{−p−2}`,
`2^{−p−3} √(log(1 + 1/μ(B(t, δ_p))))` is at most the integral of `ψ₂⁻¹(1/μ(B(t, ε)))` over
`δ_{p+1} < ε < δ_p`. -/
theorem ofReal_mul_sqrt_log_le_setLIntegral (μ : Measure T) (t : T) (p : ℕ)
    (hpos : μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2))) ≠ 0) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (p + 3) *
        √(Real.log (1 + ((μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2)))).toReal)⁻¹))) ≤
      ∫⁻ ε in Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)), mmIntegrand μ t ε := by
  set β := μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2))) with hβ
  have hβt : β⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hpos
  have hY : youngInv (psiExp 2) β⁻¹ =
      ENNReal.ofReal (√(Real.log (1 + (β.toReal)⁻¹))) := by
    rw [youngInv_psiExp (by norm_num) hβt, ENNReal.toReal_inv, Real.sqrt_eq_rpow]
  have hmono : ∀ ε ∈ Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)),
      youngInv (psiExp 2) β⁻¹ ≤ mmIntegrand μ t ε := by
    intro ε hε
    have hε0 : 0 ≤ ε := le_trans (by positivity) hε.1.le
    unfold mmIntegrand
    refine youngInv_mono _ (ENNReal.inv_le_inv.2 (measure_mono ?_))
    rw [closedEBall_ofReal hε0]
    exact closedBall_subset_closedBall hε.2.le
  calc ENNReal.ofReal ((1 / 2 : ℝ) ^ (p + 3) * √(Real.log (1 + (β.toReal)⁻¹)))
      = ∫⁻ _ in Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)),
          youngInv (psiExp 2) β⁻¹ := by
        rw [setLIntegral_const, Real.volume_Ioo, hY, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]
        congr 2
        ring
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hmono

omit [OpensMeasurableSpace T] in
/-- **The chaining sums of the ball masses vanish uniformly** (the bound on p. 310 of the proof
of Lemma 2.11.21): under (2.11.22),
`sup_t ∑_{p ≥ P} 2^{−p} √(log(4/μ(B(t, 2^{−p−2})))) → 0` as `P → ∞`. -/
theorem tail_sum_half_pow_sqrt_log_le (μ : Measure T) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∃ P : ℕ, ∀ t Q, ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p *
      √(Real.log (4 / (μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2)))).toReal)) ≤ η := by
  intro η hη
  have hpos : ∀ p t, μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2))) ≠ 0 := by
    intro p t
    obtain ⟨c, hc, hcb⟩ := exists_pos_le_measure_closedBall_of_pos μ hμ
      (by positivity : (0 : ℝ) < (1 / 2) ^ (p + 2))
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc) (hcb t)).ne'
  -- the choice of `P`
  have hδ : Tendsto (fun P : ℕ => (1 / 2 : ℝ) ^ (P + 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun P => by
      show (0 : ℝ) < (1 / 2 : ℝ) ^ (P + 2); positivity⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
  have h1 := (hμ.comp hδ).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2
    (by positivity : (0 : ℝ) < η / 16)))
  have hgeom : Tendsto (fun P : ℕ => 2 * (1 / 2 : ℝ) ^ P * √(Real.log 4)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
    simpa using this.mul_const (√(Real.log 4))
  have h2 := hgeom.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η / 2))
  obtain ⟨P, hP1, hP2⟩ := (h1.and h2).exists
  refine ⟨P, fun t Q => ?_⟩
  set β : ℕ → ℝ := fun p => (μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2)))).toReal with hβdef
  have hβpos : ∀ p, 0 < β p := fun p =>
    ENNReal.toReal_pos (hpos p t) (measure_ne_top μ _)
  -- the termwise bound
  have hterm : ∀ p, (1 / 2 : ℝ) ^ p * √(Real.log (4 / β p)) ≤
      (1 / 2 : ℝ) ^ p * √(Real.log 4) +
        8 * ((1 / 2 : ℝ) ^ (p + 3) * √(Real.log (1 + (β p)⁻¹))) := by
    intro p
    have hb := hβpos p
    have hlog : Real.log (4 / β p) ≤ Real.log 4 + Real.log (1 + (β p)⁻¹) := by
      rw [Real.log_div (by norm_num) hb.ne']
      have : -Real.log (β p) ≤ Real.log (1 + (β p)⁻¹) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hl1 : 0 ≤ Real.log (1 + (β p)⁻¹) := Real.log_nonneg (by
      have : 0 ≤ (β p)⁻¹ := by positivity
      linarith)
    have hs : √(Real.log (4 / β p)) ≤ √(Real.log 4) + √(Real.log (1 + (β p)⁻¹)) :=
      (Real.sqrt_le_sqrt hlog).trans (sqrt_add_le_sqrt_add_sqrt hl4 hl1)
    have h8 : (1 / 2 : ℝ) ^ p = 8 * (1 / 2) ^ (p + 3) := by ring
    calc (1 / 2 : ℝ) ^ p * √(Real.log (4 / β p))
        ≤ (1 / 2) ^ p * (√(Real.log 4) + √(Real.log (1 + (β p)⁻¹))) := by gcongr
      _ = _ := by rw [mul_add, h8]; ring
  -- the integral part
  have hint : ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ (p + 3) * √(Real.log (1 + (β p)⁻¹)) ≤
      η / 16 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico P Q))
        fun p : ℕ => Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)) := by
      intro p _ p' _ hpp'
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases lt_or_gt_of_ne hpp' with h | h
      · have : (1 / 2 : ℝ) ^ (p' + 2) ≤ (1 / 2) ^ (p + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hx.1, hx'.2]
      · have : (1 / 2 : ℝ) ^ (p + 2) ≤ (1 / 2) ^ (p' + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hx.2, hx'.1]
    have hsub : (⋃ p ∈ Finset.Ico P Q, Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2))) ⊆
        Ioo 0 ((1 / 2 : ℝ) ^ (P + 2)) := by
      intro x hx
      simp only [mem_iUnion, Finset.mem_Ico] at hx
      obtain ⟨p, ⟨hPp, _⟩, hx⟩ := hx
      refine ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hE : ∑ p ∈ Finset.Ico P Q, ENNReal.ofReal ((1 / 2 : ℝ) ^ (p + 3) *
        √(Real.log (1 + (β p)⁻¹))) ≤ ENNReal.ofReal (η / 16) := by
      calc ∑ p ∈ Finset.Ico P Q, ENNReal.ofReal ((1 / 2 : ℝ) ^ (p + 3) *
            √(Real.log (1 + (β p)⁻¹)))
          ≤ ∑ p ∈ Finset.Ico P Q, ∫⁻ ε in Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)),
              mmIntegrand μ t ε :=
            Finset.sum_le_sum fun p _ => ofReal_mul_sqrt_log_le_setLIntegral μ t p (hpos p t)
        _ = ∫⁻ ε in ⋃ p ∈ Finset.Ico P Q, Ioo ((1 / 2 : ℝ) ^ (p + 3)) ((1 / 2) ^ (p + 2)),
              mmIntegrand μ t ε :=
            (lintegral_biUnion_finset hdisj (fun p _ => measurableSet_Ioo) _).symm
        _ ≤ ∫⁻ ε in Ioo 0 ((1 / 2 : ℝ) ^ (P + 2)), mmIntegrand μ t ε := lintegral_mono_set hsub
        _ ≤ ⨆ t, ∫⁻ ε in Ioo 0 ((1 / 2 : ℝ) ^ (P + 2)), mmIntegrand μ t ε :=
            le_iSup (fun t => ∫⁻ ε in Ioo 0 ((1 / 2 : ℝ) ^ (P + 2)), mmIntegrand μ t ε) t
        _ ≤ ENNReal.ofReal (η / 16) := hP1
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  have hgeo : ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p * √(Real.log 4) ≤ η / 2 := by
    rw [← Finset.sum_mul]
    calc (∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p) * √(Real.log 4)
        ≤ 2 * (1 / 2) ^ P * √(Real.log 4) := by gcongr; exact sum_Ico_half_pow_le P Q
      _ ≤ η / 2 := hP2
  calc ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p * √(Real.log (4 / β p))
      ≤ ∑ p ∈ Finset.Ico P Q, ((1 / 2 : ℝ) ^ p * √(Real.log 4) +
          8 * ((1 / 2 : ℝ) ^ (p + 3) * √(Real.log (1 + (β p)⁻¹)))) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ p * √(Real.log 4) +
          8 * ∑ p ∈ Finset.Ico P Q, (1 / 2 : ℝ) ^ (p + 3) * √(Real.log (1 + (β p)⁻¹)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ η / 2 + 8 * (η / 16) := by gcongr
    _ = η := by ring

end Main

/-! ### The main statement -/

section Lemma

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

/-- **Lemma 2.11.21** (van der Vaart and Wellner (2023), p. 310; proof pp. 310–311), with
corrected constants. Let `μ` be a probability measure on the semimetric space `(T, d)` (for a
σ-algebra containing the open sets) with the continuity condition (2.11.22), in the form
`lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0` with `ψ₂⁻¹(1/x) = √(log(1 + 1/x))` (equivalent
to the book's form with `√(log(1/x))`). Then there are a probability measure `m` on `T` and
nested partitions of `T`, given by labels `c q : T → ℕ` (the `q`th partition consists of the sets
`T_q t = {s | c q s = c q t}`), such that
* each partition is finite and consists of measurable sets,
* the sets of the `q`th partition have diameter at most `2^{−q}`,
* every set of every partition has positive mass `m(T_q t) > 0`, and
* `sup_t ∑_{q > q₀} 2^{−q} √(log(1/m(T_q t))) → 0` as `q₀ → ∞`, in the form: for every `η > 0`
  there is `q₀` with `∑_{q₀ < q ≤ Q} 2^{−q} √(log(1/m(T_q t))) ≤ η` for all `t` and `Q`.

Deviations from the book: the scales are `2^{−q−2}` instead of the book's `2^{−q−1}` (the book's
sets have diameter up to `4δ`, not `2δ`), and the measure of the proof, a subprobability, is
topped up to a probability measure by a point mass (the book states a probability measure but
its proof gives a subprobability). -/
theorem exists_nested_partition_of_majorizing (μ : Measure T) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0)) :
    ∃ m : Measure T, IsProbabilityMeasure m ∧ ∃ c : ℕ → T → ℕ,
      (∀ q s t, c (q + 1) s = c (q + 1) t → c q s = c q t) ∧
      (∀ q, (range (c q)).Finite) ∧
      (∀ q t, MeasurableSet {s | c q s = c q t}) ∧
      (∀ q s t, c q s = c q t → dist s t ≤ (1 / 2) ^ q) ∧
      (∀ q t, 0 < m {s | c q s = c q t}) ∧
      ∀ η : ℝ, 0 < η → ∃ q₀ : ℕ, ∀ t Q, ∑ q ∈ Finset.Ioc q₀ Q,
        (1 / 2 : ℝ) ^ q * √(Real.log (1 / (m {s | c q s = c q t}).toReal)) ≤ η := by
  classical
  have hne : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨t₀⟩ := hne
  -- the greedy partitions at the scales `δ_p = 2^{−p−2}`
  choose cb hcb hball using fun p : ℕ => exists_pos_le_measure_closedBall_of_pos μ hμ
    (by positivity : (0 : ℝ) < (1 / 2) ^ (p + 2))
  choose N ℓ w hℓN hℓm hℓd hw hμw using fun p : ℕ => exists_greedy_partition μ (hcb p) (hball p)
  -- the common refinements
  set L : ℕ → T → ℕ := fun q t => Encodable.encode (List.ofFn fun p : Fin (q + 1) => ℓ p t)
    with hLdef
  have hLiff : ∀ q s t, L q s = L q t ↔ ∀ p : Fin (q + 1), ℓ p s = ℓ p t := by
    intro q s t
    simp only [hLdef]
    rw [Encodable.encode_inj, List.ofFn_inj, funext_iff]
  -- the measure
  let rep : ∀ q, (Fin (q + 1) → ℕ) → T := fun q a =>
    if h : ∃ t, ∀ p : Fin (q + 1), ℓ p t = a p then h.choose else t₀
  have hrep : ∀ q t, ∀ p : Fin (q + 1), ℓ p (rep q fun p => ℓ p t) = ℓ p t := by
    intro q t
    have h : ∃ s, ∀ p : Fin (q + 1), ℓ p s = ℓ p t := ⟨t, fun p => rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let coef : ∀ q, (Fin (q + 1) → ℕ) → ℝ≥0∞ := fun q a =>
    2⁻¹ ^ (q + 1) * ∏ p : Fin (q + 1), w p (a p)
  let m₀ : Measure T := Measure.sum fun q : ℕ =>
    ∑ a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)),
      coef q a • Measure.dirac (rep q a)
  have hm₀ : m₀ univ ≤ 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hq : ∀ q : ℕ, (∑ a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)),
        coef q a • Measure.dirac (rep q a)) univ ≤ 2⁻¹ ^ (q + 1) := by
      intro q
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, coef]
      rw [← Finset.mul_sum, ← Finset.prod_univ_sum]
      calc 2⁻¹ ^ (q + 1) * ∏ p : Fin (q + 1), ∑ k ∈ Finset.range (N p), w p k
          ≤ 2⁻¹ ^ (q + 1) * 1 := by gcongr; exact Finset.prod_le_one fun p _ => hw p
        _ = 2⁻¹ ^ (q + 1) := mul_one _
    calc ∑' q : ℕ, (∑ a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)),
          coef q a • Measure.dirac (rep q a)) univ
        ≤ ∑' q : ℕ, (2⁻¹ : ℝ≥0∞) ^ (q + 1) := ENNReal.tsum_le_tsum hq
      _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  let m : Measure T := m₀ + (1 - m₀ univ) • Measure.dirac t₀
  have hm : IsProbabilityMeasure m := ⟨by
    simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hm₀⟩
  -- the lower bound on the masses of the partitioning sets
  have hlow : ∀ q t, coef q (fun p => ℓ p t) ≤ m {s | L q s = L q t} := by
    intro q t
    set a : Fin (q + 1) → ℕ := fun p => ℓ p t with hadef
    have ha : a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)) :=
      Fintype.mem_piFinset.2 fun p => Finset.mem_range.2 (hℓN p t)
    have hmem : rep q a ∈ {s | L q s = L q t} := (hLiff q _ t).2 (hrep q t)
    calc coef q a = (coef q a • Measure.dirac (rep q a)) {s | L q s = L q t} := by
          rw [Measure.smul_apply, Measure.dirac_apply_of_mem hmem, smul_eq_mul, mul_one]
      _ ≤ (∑ a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)),
            coef q a • Measure.dirac (rep q a)) {s | L q s = L q t} := by
          rw [Measure.coe_finsetSum, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun a => (coef q a • Measure.dirac (rep q a))
            {s | L q s = L q t}) (fun _ _ => zero_le) ha
      _ ≤ m₀ {s | L q s = L q t} := Measure.le_iff'.1 (Measure.le_sum (fun q : ℕ =>
            ∑ a ∈ Fintype.piFinset (fun p : Fin (q + 1) => Finset.range (N p)),
              coef q a • Measure.dirac (rep q a)) q) _
      _ ≤ m {s | L q s = L q t} := by
          simp only [m, Measure.add_apply]
          exact le_self_add
  -- real forms of the weights and of the ball masses
  set β : ℕ → T → ℝ := fun p t => (μ (closedBall t ((1 / 2 : ℝ) ^ (p + 2)))).toReal with hβdef
  have hβc : ∀ p t, cb p ≤ β p t := fun p t =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).1 (hball p t)
  have hβpos : ∀ p t, 0 < β p t := fun p t => (hcb p).trans_le (hβc p t)
  have hβle : ∀ p t, β p t ≤ 1 := fun p t =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hwle : ∀ p t, w p (ℓ p t) ≤ 1 := fun p t =>
    (Finset.single_le_sum (f := w p) (fun _ _ => zero_le) (Finset.mem_range.2 (hℓN p t))).trans
      (hw p)
  have hwβ : ∀ p t, β p t / 2 ≤ (w p (ℓ p t)).toReal := by
    intro p t
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hwle p t))) (hμw p t)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    simp only [hβdef]
    linarith
  have hmlow : ∀ q t, ∏ p : Fin (q + 1), (β p t / 4) ≤ (m {s | L q s = L q t}).toReal := by
    intro q t
    have h := ENNReal.toReal_mono (measure_ne_top m _) (hlow q t)
    refine le_trans ?_ h
    simp only [coef]
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    have hsplit : ∏ p : Fin (q + 1), (β p t / 4) =
        (2⁻¹ : ℝ) ^ (q + 1) * ∏ p : Fin (q + 1), (β p t / 2) := by
      rw [show (2⁻¹ : ℝ) ^ (q + 1) = ∏ _p : Fin (q + 1), (2⁻¹ : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ => by
      have := hβpos p t; positivity) fun p _ => hwβ p t) (by positivity)
  have hprodpos : ∀ q t, 0 < ∏ p : Fin (q + 1), (β p t / 4) := fun q t =>
    Finset.prod_pos fun p _ => by have := hβpos p t; positivity
  -- the termwise bound
  set b : ℕ → T → ℝ := fun p t => (1 / 2 : ℝ) ^ p * √(Real.log (4 / β p t)) with hbdef
  have hqbound : ∀ q t, (1 / 2 : ℝ) ^ q * √(Real.log (1 / (m {s | L q s = L q t}).toReal)) ≤
      ∑ p ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ (q - p) * b p t := by
    intro q t
    have hmpos := (hprodpos q t).trans_le (hmlow q t)
    have hlog : Real.log (1 / (m {s | L q s = L q t}).toReal) ≤
        ∑ p : Fin (q + 1), Real.log (4 / β p t) := by
      calc Real.log (1 / (m {s | L q s = L q t}).toReal)
          ≤ Real.log (1 / ∏ p : Fin (q + 1), (β p t / 4)) :=
            Real.log_le_log (by positivity) (one_div_le_one_div_of_le (hprodpos q t) (hmlow q t))
        _ = ∑ p : Fin (q + 1), Real.log (4 / β p t) := by
            rw [one_div, Real.log_inv, Real.log_prod fun p _ => (by
              have := hβpos p t; positivity), ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Real.log_inv, inv_div]
    have hnn : ∀ p : Fin (q + 1), 0 ≤ Real.log (4 / β p t) := fun p =>
      Real.log_nonneg (by rw [le_div_iff₀ (hβpos p t)]; linarith [hβle p t])
    calc (1 / 2 : ℝ) ^ q * √(Real.log (1 / (m {s | L q s = L q t}).toReal))
        ≤ (1 / 2 : ℝ) ^ q * ∑ p : Fin (q + 1), √(Real.log (4 / β p t)) := by
          gcongr
          exact (Real.sqrt_le_sqrt hlog).trans
            (sqrt_sum_le_sum_sqrt _ fun p _ => hnn p)
      _ = ∑ p ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ q * √(Real.log (4 / β p t)) := by
          rw [Finset.mul_sum]
          exact Fin.sum_univ_eq_sum_range (fun p => (1 / 2 : ℝ) ^ q * √(Real.log (4 / β p t)))
            (q + 1)
      _ = ∑ p ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ (q - p) * b p t := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpq : p ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
          simp only [hbdef]
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpq]
  -- the uniform tail bound
  have hb0 : ∀ p t, 0 ≤ b p t := fun p t => by simp only [hbdef]; positivity
  have hbB : ∀ p, ∃ B : ℝ, ∀ t, b p t ≤ B := by
    intro p
    refine ⟨(1 / 2 : ℝ) ^ p * √(Real.log (4 / cb p)), fun t => ?_⟩
    simp only [hbdef]
    have h4 : 4 / β p t ≤ 4 / cb p := div_le_div_of_nonneg_left (by norm_num) (hcb p) (hβc p t)
    have hl : Real.log (4 / β p t) ≤ Real.log (4 / cb p) :=
      Real.log_le_log (by have := hβpos p t; positivity) h4
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (by positivity)
  have htail := tail_sum_sum_half_pow_mul_le hb0 hbB (tail_sum_half_pow_sqrt_log_le μ hμ)
  refine ⟨m, hm, L, fun q s t h => ?_, fun q => ?_, fun q t => ?_, fun q s t h => ?_,
    fun q t => (hprodpos q t).trans_le (hmlow q t) |> fun h => ?_, fun η hη => ?_⟩
  · rw [hLiff] at h ⊢
    intro p
    have := h (Fin.castSucc p)
    simpa using this
  · refine Set.Finite.subset ((Fintype.piFinset fun p : Fin (q + 1) =>
      Finset.range (N p)).image fun a => Encodable.encode (List.ofFn a)).finite_toSet ?_
    rintro _ ⟨t, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    exact ⟨fun p => ℓ p t, fun p => Finset.mem_range.2 (hℓN p t), rfl⟩
  · have : {s | L q s = L q t} = ⋂ p : Fin (q + 1), {s | ℓ p s = ℓ p t} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
      exact hLiff q s t
    rw [this]
    exact MeasurableSet.iInter fun p => hℓm p _
  · have h1 := (hLiff q s t).1 h (Fin.last q)
    simp only [Fin.val_last] at h1
    have := hℓd q s t h1
    calc dist s t ≤ 4 * (1 / 2) ^ (q + 2) := this
      _ = (1 / 2) ^ q := by ring
  · exact (ENNReal.toReal_pos_iff.1 h).1
  · obtain ⟨q₀, hq₀⟩ := htail η hη
    exact ⟨q₀, fun t Q => (Finset.sum_le_sum fun q _ => hqbound q t).trans (hq₀ t Q)⟩

end Lemma

/-! ### Non-vacuity -/

section Example

/-- The two-point metric space `{0, 1} ⊆ ℝ`. -/
abbrev TwoPointSet : Set ℝ := {0, 1}

/-- The point `0` of `{0, 1}`. -/
def twoPointZero : TwoPointSet := ⟨0, by simp⟩

/-- The point `1` of `{0, 1}`. -/
def twoPointOne : TwoPointSet := ⟨1, by simp⟩

theorem twoPoint_cases (t : TwoPointSet) : t = twoPointZero ∨ t = twoPointOne := by
  rcases t.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The uniform law on the two-point space `{0, 1} ⊆ ℝ`. -/
noncomputable def uniformTwoPointLaw : Measure TwoPointSet :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac twoPointZero + Measure.dirac twoPointOne)

instance : IsProbabilityMeasure uniformTwoPointLaw :=
  ⟨by rw [uniformTwoPointLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem inv_two_le_uniformTwoPointLaw {t : TwoPointSet} {S : Set TwoPointSet} (ht : t ∈ S) :
    (2 : ℝ≥0∞)⁻¹ ≤ uniformTwoPointLaw S := by
  rw [uniformTwoPointLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  refine le_trans (le_of_eq (mul_one _).symm) (mul_le_mul_of_nonneg_left ?_ bot_le)
  rcases twoPoint_cases t with rfl | rfl
  · exact le_trans (le_of_eq (Measure.dirac_apply_of_mem ht).symm) le_self_add
  · exact le_trans (le_of_eq (Measure.dirac_apply_of_mem ht).symm) le_add_self

/-- The continuity condition (2.11.22) for the uniform law on `{0, 1}`: every ball has mass at
least `1/2`, so the integrand is at most `ψ₂⁻¹(2) = √(log 3)` and the integral over `(0, δ)` is
at most `δ √(log 3)`. -/
theorem tendsto_majorizing_uniformTwoPointLaw :
    Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand uniformTwoPointLaw t ε) (𝓝[>] 0)
      (𝓝 0) := by
  set K := youngInv (psiExp 2) 2 with hK
  have hKt : K ≠ ⊤ := by
    rw [hK, youngInv_psiExp (by norm_num) ENNReal.ofNat_ne_top]
    exact ENNReal.ofReal_ne_top
  have hle : ∀ t ε, mmIntegrand uniformTwoPointLaw t ε ≤ K := by
    intro t ε
    unfold mmIntegrand
    refine youngInv_mono _ ?_
    have h := inv_two_le_uniformTwoPointLaw (S := closedEBall t (ENNReal.ofReal ε))
      (Metric.mem_closedEBall_self)
    calc (uniformTwoPointLaw (closedEBall t (ENNReal.ofReal ε)))⁻¹ ≤ ((2 : ℝ≥0∞)⁻¹)⁻¹ :=
          ENNReal.inv_le_inv.2 h
      _ = 2 := inv_inv _
  have hup : ∀ δ : ℝ, (⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand uniformTwoPointLaw t ε) ≤
      K * ENNReal.ofReal δ := by
    intro δ
    refine iSup_le fun t => ?_
    calc ∫⁻ ε in Ioo 0 δ, mmIntegrand uniformTwoPointLaw t ε ≤ ∫⁻ _ in Ioo 0 δ, K :=
          lintegral_mono fun ε => hle t ε
      _ = K * ENNReal.ofReal δ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  have hlim : Tendsto (fun δ : ℝ => K * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hKt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun δ => bot_le) hup

/-- **Non-vacuity of Lemma 2.11.21** (`exists_nested_partition_of_majorizing`) on a space with
more than one point: the uniform law on `{0, 1} ⊆ ℝ`. -/
theorem exists_nested_partition_uniformTwoPointLaw :
    ∃ m : Measure TwoPointSet, IsProbabilityMeasure m ∧ ∃ c : ℕ → TwoPointSet → ℕ,
      (∀ q s t, c (q + 1) s = c (q + 1) t → c q s = c q t) ∧
      (∀ q, (range (c q)).Finite) ∧
      (∀ q t, MeasurableSet {s | c q s = c q t}) ∧
      (∀ q s t, c q s = c q t → dist s t ≤ (1 / 2) ^ q) ∧
      (∀ q t, 0 < m {s | c q s = c q t}) ∧
      ∀ η : ℝ, 0 < η → ∃ q₀ : ℕ, ∀ t Q, ∑ q ∈ Finset.Ioc q₀ Q,
        (1 / 2 : ℝ) ^ q * √(Real.log (1 / (m {s | c q s = c q t}).toReal)) ≤ η :=
  exists_nested_partition_of_majorizing uniformTwoPointLaw tendsto_majorizing_uniformTwoPointLaw

/-- Partitions with the diameter bound of Lemma 2.11.21 separate the two points of `{0, 1}`
from level `1` on, so the partitions of `exists_nested_partition_uniformTwoPointLaw` are not
trivial. -/
theorem label_ne_of_twoPoint {c : ℕ → TwoPointSet → ℕ}
    (hc : ∀ q s t, c q s = c q t → dist s t ≤ (1 / 2) ^ q) {q : ℕ} (hq : 1 ≤ q) :
    c q twoPointZero ≠ c q twoPointOne := by
  intro h
  have h1 := hc q _ _ h
  have h2 : dist twoPointZero twoPointOne = 1 := by
    rw [Subtype.dist_eq]
    simp [twoPointZero, twoPointOne]
  have h3 : (1 / 2 : ℝ) ^ q ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ q ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = 1 / 2 := pow_one _
  linarith

end Example

end EmpiricalProcess
