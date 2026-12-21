/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingaleFidiCLT
import EmpiricalProcess.Weak.SkorokhodMartingaleJumps
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# The Gaussian limit of Example 1.14.28 for cadlag martingales in continuous time

van der Vaart and Wellner (2023), §1.14.2.4, p. 104: **Example 1.14.28**, second assertion: if
`Xₙ` are locally square-integrable martingales with `Xₙ(0) = 0`, `⟨Xₙ⟩(t) → C(t)` in probability
for a continuous deterministic `C`, and `sup_{s ≤ t} |ΔXₙ(s)| → 0` in probability, then `Xₙ ⇝ X`
in `D[0, ∞)`, a continuous Gaussian martingale with independent increments and
`var X(t) = C(t)`. As printed the assertion is false (a conditional Lindeberg condition is
missing, see `exists_not_gaussian_of_tendsto_compensator_of_continuousOn`); a corrected form for
step martingales `Xₙ(t) = Mₙ(Nₙ(t))` is `exists_weakConv_gaussian_of_condLindeberg`. This file
proves a corrected form for cadlag martingales in continuous time.

## Main results

* `reindexFiltration`, `martingale_reindex`: a filtration and a martingale observed along a
  nondecreasing reindexing (the skeleton `j ↦ X(τⱼ)` of a continuous-time martingale along a
  deterministic grid `τ` is a discrete martingale).
* `weakConv_fidi_of_skeleton`: finite-dimensional convergence to `gaussianFidi C t` for maps
  into `D[0, ∞)` whose skeletons along deterministic grids satisfy the hypotheses of the
  martingale central limit theorem and which are close to their skeletons in probability.
* `exists_weakConv_gaussian_of_skeleton`: the same with asymptotic tightness and vanishing jumps
  gives `Xₙ ⇝ L` in `D[0, ∞)`, `L` concentrated on continuous paths with the finite-dimensional
  laws of a continuous Gaussian martingale with variance function `C`.
* `exists_weakConv_gaussian_of_predictable_compensator`: **Example 1.14.28, second assertion,
  corrected, for cadlag square-integrable martingales in continuous time** with compensators
  `Aₙ` (nondecreasing, level-announceable, possibly jumping), `Aₙ(t) → C(t)` in probability, and
  the conditional Lindeberg condition and the convergence of the conditional variances along
  deterministic skeletons with `τₙ(Nₙ(t)) ≤ t` and `τₙ(Nₙ(t)) → t`.
* `exists_weakConv_gaussian_of_deterministic_compensator`: the case of deterministic
  compensators `aₙ → C` (possibly jumping), where the conditional variances of the skeletons are
  `aₙ(τₙ(Nₙ(t)))` and only the conditional Lindeberg condition along the skeletons remains.
* Lemmas: `tendsto_measure_modulus_of_tendsto_of_monotone` (pointwise convergence in probability
  of nondecreasing processes to a continuous function controls their modulus of continuity),
  `tendsto_measure_lt_abs_sub_of_predictable_compensator` (increments over intervals shrinking
  to a point vanish, by Lenglart's inequality), `predictableQuadVar_reindex_ae_eq`.

## Conventions and deviations

* **The conditional Lindeberg condition** is required, without which the assertion is false.
  It is imposed on deterministic skeletons: grids `τₙ(0) = 0 ≤ τₙ(1) ≤ ⋯`, clocks `Nₙ` with
  `τₙ(Nₙ(t)) ≤ t` and `τₙ(Nₙ(t)) → t`, and
  `∑_{j < Nₙ(t)} E[(ΔⱼXₙ)² 1{|ΔⱼXₙ| > ε} | ℱₙ(τₙ(j))] → 0` in probability, with
  `ΔⱼXₙ = Xₙ(τₙ(j + 1)) − Xₙ(τₙ(j))`. The usual continuous-time form,
  `∫_{[0,t] × {|y| > ε}} y² νₙ(ds, dy) → 0` for the compensator `νₙ` of the jump measure of `Xₙ`
  (Jacod and Shiryaev (1987), Theorem VIII.3.22, condition 3.23), is not stated: jump measures
  and their compensators are not formalized.
* **The conditional variances of the skeletons** `⟨Xₙ ∘ τₙ⟩(Nₙ(t)) → C(t)` are a hypothesis of
  `exists_weakConv_gaussian_of_predictable_compensator`, besides `Aₙ(t) → C(t)`. They equal
  `∑_{j < Nₙ(t)} E[Aₙ(τₙ(j + 1)) − Aₙ(τₙ(j)) | ℱₙ(τₙ(j))]`; their derivation from the convergence
  of `Aₙ` is not formalized for random compensators. For deterministic compensators it is
  (`exists_weakConv_gaussian_of_deterministic_compensator`).
* `Xₙ` is a square-integrable martingale and `Xₙ² − Aₙ` a true martingale; the localized form
  (the book's locally square-integrable martingales) is not formalized here, because the
  skeletons of a local martingale need not be martingales. Predictability of `⟨Xₙ⟩ = Aₙ` enters
  as `IsLevelAnnounceable` (the stopping-time property used by Lenglart's inequality); its
  derivation from predictability is not formalized. A continuous `Aₙ` has it
  (`isLevelAnnounceable_of_continuous`), as does a deterministic one
  (`isLevelAnnounceable_of_deterministic`).
* As in the first assertion, `Aₙ(t) → C(t)` is assumed for every `t ≥ 0`, not only `t > 0`.
  The book's jump condition is kept in the form `P(∃ s ≤ T, |Xₙ(s) − Xₙ(s−)| > ε) → 0`; it gives
  the continuity of the limit.
* The limit is described by its finite-dimensional laws `gaussianFidi C t`; Lévy's
  characterization and the construction of the limit as a process are not used.
* **Non-vacuity**: the scaled simple random walk `(n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξ_{j+1}` as a
  continuous-time martingale for the filtration `t ↦ σ(ξ₀, ξ₁, …, ξ_{⌊(n + 1) t⌋})` (the sign
  `ξ₀` is independent of the walk and unused), with the jumping
  deterministic compensator `⌊(n + 1) t⌋ / (n + 1)` and the skeletons `τₙ(j) = j / (n + 1)`,
  satisfies all hypotheses of `exists_weakConv_gaussian_of_deterministic_compensator`, hence of
  `exists_weakConv_gaussian_of_predictable_compensator` (an `example` at the end of the file);
  its limit has the finite-dimensional laws of Brownian motion.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Reindexing a filtration by a monotone map -/

section Reindex

variable {ι κ Ω : Type*} [Preorder ι] [Preorder κ] {m0 : MeasurableSpace Ω}

/-- **A filtration reindexed by a nondecreasing map** `c : κ → ι`: `j ↦ ℱ (c j)`. With
`κ = ℕ` and `c = τ` a deterministic grid in `[0, ∞)` this is the filtration of the skeleton
`j ↦ X(τⱼ)` of a continuous-time process; with `κ = [0, ∞)`, `ι = ℕ` and `c(t) = ⌊λt⌋` for a
constant `λ > 0` it turns a discrete filtration into a continuous-time one. -/
def reindexFiltration (ℱ : Filtration ι m0) {c : κ → ι} (hc : Monotone c) : Filtration κ m0 where
  seq j := ℱ (c j)
  mono' _ _ h := ℱ.mono (hc h)
  le' j := ℱ.le (c j)

@[simp]
theorem reindexFiltration_apply (ℱ : Filtration ι m0) {c : κ → ι} (hc : Monotone c) (j : κ) :
    reindexFiltration ℱ hc j = ℱ (c j) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}

/-- A martingale observed along a nondecreasing reindexing `c` is a martingale for the
reindexed filtration. -/
theorem martingale_reindex {f : ι → Ω → E} {ℱ : Filtration ι m0} (hf : Martingale f ℱ μ)
    {c : κ → ι} (hc : Monotone c) : Martingale (fun j => f (c j)) (reindexFiltration ℱ hc) μ :=
  ⟨fun j => hf.stronglyAdapted (c j), fun {_ _} hij => hf.condExp_ae_eq (hc hij)⟩

end Reindex

/-! ### Finite-dimensional convergence through skeletons -/

section Skeleton

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {G : ∀ n, Filtration ℕ (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ} {τ : ℕ → ℕ → ℝ≥0} {N : ℕ → ℝ≥0 → ℕ} {C : ℝ≥0 → ℝ}

/-- **Finite-dimensional Gaussian limits through deterministic skeletons**: let `Xₙ` be maps into
`D[0, ∞)`, observed along deterministic times `τₙ(0), τₙ(1), …`, such that the skeletons
`j ↦ Xₙ(τₙ(j))` are square-integrable martingales for discrete filtrations `𝒢ₙ` starting at `0`.
Let `Nₙ` be nondecreasing clocks. If the predictable quadratic variations of the skeletons
satisfy `⟨Xₙ ∘ τₙ⟩(Nₙ(t)) → C(t)` in probability, the skeletons satisfy the conditional
Lindeberg condition, and `Xₙ(t) − Xₙ(τₙ(Nₙ(t))) → 0` in probability for every `t`, then
`(Xₙ(t₁), …, Xₙ(t_k)) ⇝ N(0, (C(tᵢ ∧ tⱼ))ᵢⱼ)`. This is the finite-dimensional martingale central
limit theorem for step martingales (`weakConv_stepMartingale_of_condLindeberg`) and Lemma
1.10.2 (i) (`WeakConv.of_distTendstoOuterProb`). -/
theorem weakConv_fidi_of_skeleton
    (hM : ∀ n, Martingale (fun j ω => X n ω (τ n j)) (G n) (μ n))
    (hM2 : ∀ n j, MemLp (fun ω => X n ω (τ n j)) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, X n ω (τ n 0) = 0) (hN : ∀ n, Monotone (N n))
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε <
      |predictableQuadVar (fun j ω => X n ω (τ n j)) (G n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |X n ω' (τ n (j + 1)) - X n ω' (τ n j)|
        then (X n ω' (τ n (j + 1)) - X n ω' (τ n j)) ^ 2 else 0 | G n j] ω}) atTop (𝓝 0))
    (hgap : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε <
      |X n ω t - X n ω (τ n (N n t))|}) atTop (𝓝 0))
    (k : ℕ) (t : Fin k → ℝ≥0) :
    WeakConv μ (fun n ω j => X n ω (t j)) atTop (gaussianFidi C t) := by
  have h := weakConv_stepMartingale_of_condLindeberg (M := fun n j ω => X n ω (τ n j)) hM hM2
    hM0 hN hconv hLind k t
  refine h.of_distTendstoOuterProb fun ε hε => ?_
  have hsum : Tendsto (fun n => ∑ j : Fin k, μ n {ω | ε <
      |X n ω (t j) - X n ω (τ n (N n (t j)))|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ => hgap (t j) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
  by_contra hcon
  push Not at hcon
  refine absurd hω (not_lt.2 ((dist_pi_le_iff hε.le).2 fun j => ?_))
  rw [Real.dist_eq, abs_sub_comm]
  exact hcon j

end Skeleton

/-! ### Deterministic and probabilistic lemmas -/

section Lemmas

/-- **Values of nondecreasing functions along times increasing to `t`**: if `aₙ` are
nondecreasing, `aₙ(u) → C(u)` for every `u`, `C` is continuous, `sₙ ≤ t` and `sₙ → t`, then
`aₙ(sₙ) → C(t)`. -/
theorem tendsto_apply_of_monotone_of_tendsto {a : ℕ → ℝ≥0 → ℝ} (ha : ∀ n, Monotone (a n))
    {C : ℝ≥0 → ℝ} (hC : Continuous C) (haC : ∀ u, Tendsto (fun n => a n u) atTop (𝓝 (C u)))
    {s : ℕ → ℝ≥0} {t : ℝ≥0} (hst : ∀ n, s n ≤ t) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => a n (s n)) atTop (𝓝 (C t)) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
  · subst ht
    have h0 : ∀ n, s n = 0 := fun n => le_antisymm (hst n) zero_le
    simpa only [h0] using haC 0
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨δ, hδ, hδC⟩ := Metric.continuousAt_iff.1 hC.continuousAt (e / 2) (half_pos he)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨t', ht'δ, ht't⟩ := Filter.nonempty_of_mem
    (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds t hδ)) self_mem_nhdsWithin : ball t δ ∩ Iio t ∈
      𝓝[<] t)
  have hCt' : |C t' - C t| < e / 2 := by
    have := hδC ht'δ
    rwa [Real.dist_eq] at this
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.1 (haC t') (e / 2) (half_pos he)
  obtain ⟨n2, hn2⟩ := Metric.tendsto_atTop.1 (haC t) (e / 2) (half_pos he)
  obtain ⟨n3, hn3⟩ := eventually_atTop.1 (hs.eventually (Ioi_mem_nhds (show t' < t from ht't)))
  refine ⟨max n1 (max n2 n3), fun n hn => ?_⟩
  have h1 := hn1 n (le_of_max_le_left hn)
  have h2 := hn2 n (le_of_max_le_left (le_of_max_le_right hn))
  have h3 : t' < s n := hn3 n (le_of_max_le_right (le_of_max_le_right hn))
  rw [Real.dist_eq] at h1 h2 ⊢
  have hl := ha n h3.le
  have hu := ha n (hst n)
  rw [abs_lt] at h1 h2 hCt' ⊢
  constructor <;> linarith

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Pointwise convergence in probability of nondecreasing processes to a continuous function
is uniform on compacta**: if `Bₙ` has almost surely nondecreasing paths and `Bₙ(t) → C(t)` in
probability for every `t`, with `C` continuous, then the modulus of continuity of `Bₙ` on every
`[0, T]` at every scale `δₙ → 0` tends to zero in probability (as in the first assertion of
Example 1.14.28, p. 104). -/
theorem tendsto_measure_modulus_of_tendsto_of_monotone {B : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hmono : ∀ n, ∀ᵐ ω ∂μ n, Monotone (B n ω)) {C : ℝ≥0 → ℝ} (hC : Continuous C)
    (hconv : ∀ t (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε < |B n ω t - C t|}) atTop (𝓝 0))
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < |B n ω s - B n ω t|}) atTop (𝓝 0) := by
  set e : ℝ := ε / 5 with he
  have he0 : 0 < e := by positivity
  have hUC := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 2)).uniformContinuousOn_of_continuous
    hC.continuousOn
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 hUC e he0
  set h : ℝ := min (d / 2) 1 with hh
  have hh0 : 0 < h := lt_min (half_pos hd) one_pos
  have hh1 : h ≤ 1 := min_le_right _ _
  have hhd : h < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hCunif : ∀ s t : ℝ≥0, s ≤ T + 2 → t ≤ T + 2 → |(s : ℝ) - t| ≤ h →
      |C s - C t| ≤ e := fun s t hs ht hst => by
    have := hd' s ⟨zero_le, hs⟩ t ⟨zero_le, ht⟩
      (by rw [NNReal.dist_eq]; exact hst.trans_lt hhd)
    rw [Real.dist_eq] at this
    exact this.le
  set I := Finset.range (⌈(T : ℝ) / h⌉₊ + 2) with hI
  have hsum : Tendsto (fun n => ∑ i ∈ I,
      μ n {ω | e < |B n ω (Real.toNNReal (i * h)) - C (Real.toNNReal (i * h))|})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum I fun i _ => hconv (Real.toNNReal (i * h)) e he0
    simpa only [Finset.sum_const_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hh0)] with n hn
  refine (measure_mono_ae ?_).trans (measure_biUnion_finset_le I _)
  filter_upwards [hmono n] with ω hω hmem
  obtain ⟨s, t, hs, ht, hst, hlt⟩ := hmem
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and, not_lt] at hcon
  have h1 := abs_sub_le_of_monotone_of_grid hω hh0 hh1 hCunif hcon hs
  have h2 := abs_sub_le_of_monotone_of_grid hω hh0 hh1 hCunif hcon ht
  have h3 := hCunif s t (hs.trans le_self_add) (ht.trans le_self_add) (hst.trans hn.le)
  have : |B n ω s - B n ω t| ≤ ε := by
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  linarith

/-- Pointwise convergence in probability to a deterministic limit gives asymptotically tight
marginals. -/
theorem asymptoticallyTight_of_tendsto_measure_abs_sub_lt [∀ n, IsProbabilityMeasure (μ n)]
    {Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |Y n ω - c|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ Y atTop := by
  refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ⟨|c| + 1, ?_⟩
  calc limsup (fun n => μ n {ω | |c| + 1 < |Y n ω|}) atTop
      ≤ limsup (fun n => μ n {ω | 1 < |Y n ω - c|}) atTop :=
        limsup_mono_ennreal fun n => measure_mono fun ω hω => by
          simp only [mem_ofPred_eq] at hω ⊢
          have := abs_sub_abs_le_abs_sub (Y n ω) c
          linarith
    _ = 0 := (h 1 one_pos).limsup_eq
    _ ≤ _ := zero_le

variable [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)} {C : ℝ≥0 → ℝ}

/-- **Increments over shrinking intervals vanish**: let `Xₙ` be square-integrable martingales
for filtrations `ℱₙ` on `[0, ∞)` with almost surely nondecreasing, level-announceable
compensators `Aₙ` (`Xₙ² − Aₙ` martingales), and let `Aₙ(u) → C(u)` in probability for every
`u`, with `C` continuous. If the deterministic times `sₙ ≤ t` tend to `t`, then
`Xₙ(t) − Xₙ(sₙ) → 0` in probability. By Lenglart's inequality,
`P(|Xₙ(t) − Xₙ(sₙ)| > ε) ≤ η / ε² + P(Aₙ(t) − Aₙ(sₙ) ≥ η)`, and `Aₙ(t) − Aₙ(sₙ) ≤ Aₙ(t) − Aₙ(t')`
for `t' < t` close to `t` and `n` large. -/
theorem tendsto_measure_lt_abs_sub_of_predictable_compensator {X : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n)) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω))
    (hann : ∀ n, IsLevelAnnounceable (ℱ n) (μ n) fun t ω => A n ω t) (hC : Continuous C)
    (hAconv : ∀ t (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {ω | ε < |A n ω t - C t|}) atTop (𝓝 0))
    {s : ℕ → ℝ≥0} {t : ℝ≥0} (hst : ∀ n, s n ≤ t) (hs : Tendsto s atTop (𝓝 t)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε < |X n ω t - X n ω (s n)|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hγ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  set η : ℝ := ε ^ 2 * (r / 2) with hηdef
  have hη : 0 < η := by positivity
  have hηε : η / ε ^ 2 = r / 2 := by rw [hηdef]; field_simp
  have hB : Tendsto (fun n => μ n {ω | η ≤ A n ω t - A n ω (s n)}) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
    · subst ht
      have h0 : ∀ n, s n = 0 := fun n => le_antisymm (hst n) zero_le
      refine tendsto_const_nhds.congr fun n => ?_
      have : {ω | η ≤ A n ω 0 - A n ω (s n)} = ∅ := by
        ext ω
        simp only [h0 n, sub_self, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hη
      rw [this, measure_empty]
    obtain ⟨δ, hδ, hδC⟩ := Metric.continuousAt_iff.1 hC.continuousAt (η / 3) (by positivity)
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    obtain ⟨t', ht'δ, ht't⟩ := Filter.nonempty_of_mem
      (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds t hδ)) self_mem_nhdsWithin :
        ball t δ ∩ Iio t ∈ 𝓝[<] t)
    have hCt' : |C t' - C t| < η / 3 := by
      have := hδC ht'δ
      rwa [Real.dist_eq] at this
    have hsum := (hAconv t (η / 3) (by positivity)).add (hAconv t' (η / 3) (by positivity))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hs.eventually (Ioi_mem_nhds (show t' < t from ht't))] with n hn
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hA n] with ω hω hmem
    change η ≤ A n ω t - A n ω (s n) at hmem
    have hmono := hω (le_of_lt hn)
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [abs_le] at h1 h2
    rw [abs_lt] at hCt'
    linarith [h1.1, h1.2, h2.1, h2.2, hCt'.1, hCt'.2]
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hB) (ENNReal.ofReal (r / 2))
    (ENNReal.ofReal_pos.2 (half_pos hr))] with n hn
  calc μ n {ω | ε < |X n ω t - X n ω (s n)|}
      ≤ ENNReal.ofReal (η / ε ^ 2) + μ n {ω | η ≤ A n ω t - A n ω (s n)} :=
        measure_lt_abs_sub_le_of_isLevelAnnounceable (X := fun t ω => X n ω t)
          (A := fun t ω => A n ω t) (hX n) (hX2 n) (hY n) (hA n) (hann n)
          (isFiniteStoppingTime_const (s n)) (isFiniteStoppingTime_const t) (fun _ => hst n) hε
          hη
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        rw [hηε]; exact add_le_add le_rfl hn
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ γ := hr2.le

end Lemmas

/-! ### The predictable quadratic variation of a skeleton with a deterministic compensator -/

section DeterministicCompensator

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 m0}

/-- If `X² − a` is a martingale for a deterministic `a`, then the predictable quadratic variation
of the skeleton `j ↦ X(τⱼ)`, for the reindexed filtration `j ↦ ℱ(τⱼ)`, is `a(τ_K) − a(τ₀)`. -/
theorem predictableQuadVar_reindex_ae_eq {X : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → ℝ}
    (hY : Martingale (fun t ω => X t ω ^ 2 - a t) ℱ μ) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (K : ℕ) :
    predictableQuadVar (fun j => X (τ j)) (reindexFiltration ℱ hτ) μ K =ᵐ[μ]
      fun _ => a (τ K) - a (τ 0) := by
  set G := reindexFiltration ℱ hτ with hG
  have hYr := martingale_reindex hY hτ
  induction K with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ k ih =>
    have hstep := predictableQuadVar_add_one_sub (f := fun j => X (τ j)) (ℱ := G) (μ := μ) k
    set Z : ℕ → Ω → ℝ := fun j ω => X (τ j) ω ^ 2 - a (τ j) with hZ
    have hsplit : (fun j => X (τ j)) (k + 1) ^ 2 - (fun j => X (τ j)) k ^ 2 =
        (Z (k + 1) - Z k) + fun _ => a (τ (k + 1)) - a (τ k) := by
      funext ω
      simp only [hZ, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      ring
    have hint : Integrable (Z (k + 1) - Z k) μ := (hYr.integrable _).sub (hYr.integrable _)
    have hc : μ[Z (k + 1) - Z k | G k] =ᵐ[μ] 0 := by
      filter_upwards [condExp_sub (hYr.integrable (k + 1)) (hYr.integrable k) (G k),
        hYr.condExp_ae_eq (Nat.le_succ k)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (G.le k)
        (hYr.stronglyAdapted k) (hYr.integrable k)]
      simp
    have hcond : μ[(fun j => X (τ j)) (k + 1) ^ 2 - (fun j => X (τ j)) k ^ 2 | G k] =ᵐ[μ]
        fun _ => a (τ (k + 1)) - a (τ k) := by
      rw [hsplit]
      filter_upwards [condExp_add hint (integrable_const (a (τ (k + 1)) - a (τ k))) (G k), hc]
        with ω h1 h2
      rw [h1, Pi.add_apply, h2, condExp_const (G.le k)]
      simp
    filter_upwards [ih, hcond] with ω h1 h2
    have := congrFun hstep ω
    simp only [Pi.sub_apply] at this
    rw [h2, h1] at this
    linarith

end DeterministicCompensator

/-! ### The continuous-time Gaussian limit -/

section Main

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → SkorokhodHalfLine ℝ} {τ : ℕ → ℕ → ℝ≥0}
  {N : ℕ → ℝ≥0 → ℕ} {C : ℝ≥0 → ℝ}
  [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **A Gaussian limit in `D[0, ∞)` through deterministic skeletons**: let `Xₙ` be asymptotically
tight maps into `D[0, ∞)` whose jumps on compacta tend to zero in probability. Suppose that along
deterministic times `τₙ(j)` the skeletons `j ↦ Xₙ(τₙ(j))` are square-integrable martingales for
discrete filtrations `𝒢ₙ` with `Xₙ(τₙ(0)) = 0`, and that for nondecreasing clocks `Nₙ`:
`⟨Xₙ ∘ τₙ⟩(Nₙ(t)) → C(t)` in probability, the conditional Lindeberg condition holds for the
skeletons, and `Xₙ(t) − Xₙ(τₙ(Nₙ(t))) → 0` in probability, for every `t`. Then `Xₙ` converges
weakly in `D[0, ∞)` to a law concentrated on continuous paths with the finite-dimensional laws
`gaussianFidi C t` of a continuous Gaussian martingale with independent increments and
`var X(t) = C(t)`. No continuity of `C` is assumed (it follows). -/
theorem exists_weakConv_gaussian_of_skeleton {G : ∀ n, Filtration ℕ (m n)}
    (htight : AsymptoticallyTight μ X atTop)
    (hM : ∀ n, Martingale (fun j ω => X n ω (τ n j)) (G n) (μ n))
    (hM2 : ∀ n j, MemLp (fun ω => X n ω (τ n j)) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, X n ω (τ n 0) = 0) (hN : ∀ n, Monotone (N n))
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε <
      |predictableQuadVar (fun j ω => X n ω (τ n j)) (G n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |X n ω' (τ n (j + 1)) - X n ω' (τ n j)|
        then (X n ω' (τ n (j + 1)) - X n ω' (τ n j)) ^ 2 else 0 | G n j] ω}) atTop (𝓝 0))
    (hgap : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε <
      |X n ω t - X n ω (τ n (N n t))|}) atTop (𝓝 0))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ∃ s ≤ T,
      ε < dist (X n ω s) (leftLim (X n ω : ℝ≥0 → ℝ) s)}) atTop (𝓝 0)) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧ WeakConv μ X atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), L.map (fun z j => z (t j)) = gaussianFidi C t := by
  have hfidi := weakConv_fidi_of_skeleton hM hM2 hM0 hN hconv hLind hgap
  obtain ⟨L, hL, hXL⟩ := exists_weakConv_skorokhodHalfLine_of_marginals_dense dense_univ htight
    fun k t _ => ⟨gaussianFidi C t, inferInstance, hfidi k t⟩
  have hcont := ae_continuous_of_weakConv_of_tendsto_jump hXL hjump
  refine ⟨L, hL, hXL, hcont, fun k t => ?_⟩
  exact WeakConv.unique (hXL.apply_skorokhodHalfLine t fun _ => hcont.mono fun z hz =>
    hz.continuousAt) (hfidi k t)

/-- **The continuous-time Gaussian limit** (Example 1.14.28, p. 104, second assertion, corrected,
for cadlag martingales in continuous time). Let `Xₙ` be maps into `D[0, ∞)` whose coordinate
processes are square-integrable martingales for filtrations `ℱₙ` on `[0, ∞)` with `Xₙ(0) = 0`, and
let `Aₙ` be their compensators: `Xₙ² − Aₙ` martingales, `Aₙ(0) = 0`, almost surely nondecreasing and
level-announceable (the property of predictable processes used by Lenglart's inequality; its
derivation from predictability is not formalized, and it is proved for continuous and for
deterministic `Aₙ`). Suppose that `Aₙ(t) → C(t)` in probability for every `t ≥ 0`, with `C`
continuous, and that the jumps of `Xₙ` on compacta tend to zero in probability. Suppose further that
the conditional Lindeberg condition and the convergence of the conditional variances hold along
deterministic skeletons: grids `τₙ(0) = 0 ≤ τₙ(1) ≤ ⋯` and nondecreasing clocks `Nₙ` with
`τₙ(Nₙ(t)) ≤ t` and `τₙ(Nₙ(t)) → t`, for which the skeleton `j ↦ Xₙ(τₙ(j))`, a martingale for
`j ↦ ℱₙ(τₙ(j))`, satisfies `⟨Xₙ ∘ τₙ⟩(Nₙ(t)) → C(t)` and the conditional Lindeberg condition
in probability. Then `Xₙ` converges weakly in `D[0, ∞)` to a law concentrated on continuous
paths with the finite-dimensional laws `gaussianFidi C t` of a continuous Gaussian martingale with
independent increments and `var X(t) = C(t)`.

The proof is the book's: asymptotic tightness from Theorem 1.14.27
(`asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator`), finite-dimensional
convergence from the martingale central limit theorem, applied to the skeletons, together with
`Xₙ(t) − Xₙ(τₙ(Nₙ(t))) → 0` in probability (Lenglart's inequality), and continuity of the
limit from the vanishing jumps. -/
theorem exists_weakConv_gaussian_of_predictable_compensator {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : ∀ n, ∀ᵐ ω ∂μ n, X n ω 0 = 0) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω))
    (hann : ∀ n, IsLevelAnnounceable (ℱ n) (μ n) fun t ω => A n ω t)
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0) (hC : Continuous C)
    (hAconv : ∀ t (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {ω | ε < |A n ω t - C t|}) atTop (𝓝 0))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ∃ s ≤ T,
      ε < dist (X n ω s) (leftLim (X n ω : ℝ≥0 → ℝ) s)}) atTop (𝓝 0))
    (hτ : ∀ n, Monotone (τ n)) (hτ0 : ∀ n, τ n 0 = 0) (hN : ∀ n, Monotone (N n))
    (hτN : ∀ n t, τ n (N n t) ≤ t) (hτt : ∀ t, Tendsto (fun n => τ n (N n t)) atTop (𝓝 t))
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ε <
      |predictableQuadVar (fun j ω => X n ω (τ n j)) (reindexFiltration (ℱ n) (hτ n)) (μ n)
        (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |X n ω' (τ n (j + 1)) - X n ω' (τ n j)|
        then (X n ω' (τ n (j + 1)) - X n ω' (τ n j)) ^ 2 else 0 |
          reindexFiltration (ℱ n) (hτ n) j] ω}) atTop (𝓝 0)) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧ WeakConv μ X atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), L.map (fun z j => z (t j)) = gaussianFidi C t := by
  have hX0' : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop :=
    asymptoticallyTight_of_tendsto_measure_abs_sub_lt (c := 0) fun ε hε =>
      tendsto_const_nhds.congr fun n => by
        refine (measure_mono_null_ae ?_ measure_empty).symm
        filter_upwards [hX0 n] with ω hω hmem
        simp only [hω, sub_zero, abs_zero] at hmem
        exact absurd hmem (not_lt.2 hε.le)
  have htight := asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator hX hX2 hX0'
    hY hA hann hA0 (fun t => asymptoticallyTight_of_tendsto_measure_abs_sub_lt (hAconv t))
    (tendsto_measure_modulus_of_tendsto_of_monotone hA hC hAconv)
  refine exists_weakConv_gaussian_of_skeleton htight
    (fun n => martingale_reindex (f := fun t ω => X n ω t) (hX n) (hτ n))
    (fun n j => hX2 n (τ n j)) (fun n => by simpa only [hτ0 n] using hX0 n) hN hconv hLind
    (fun t ε hε => ?_) hjump
  exact tendsto_measure_lt_abs_sub_of_predictable_compensator (X := fun n ω t => X n ω t) hX
    hX2 hY hA hann hC hAconv (fun n => hτN n t) (hτt t) hε

/-- **The continuous-time Gaussian limit with deterministic compensators**: as
`exists_weakConv_gaussian_of_predictable_compensator`, for martingales `Xₙ` whose compensators
are deterministic nondecreasing functions `aₙ` with `aₙ(0) = 0` (`Xₙ² − aₙ` martingales, as for
processes with independent increments), with `aₙ(t) → C(t)` for every `t ≥ 0`. The convergence of
the conditional variances of the skeletons is then automatic (they equal `aₙ(τₙ(Nₙ(t)))`), and
only the conditional Lindeberg condition along the skeletons remains. Jumps of `aₙ` are
allowed. -/
theorem exists_weakConv_gaussian_of_deterministic_compensator {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : ∀ n, ∀ᵐ ω ∂μ n, X n ω 0 = 0) {a : ℕ → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - a n t) (ℱ n) (μ n))
    (ha : ∀ n, Monotone (a n)) (ha0 : ∀ n, a n 0 = 0) (hC : Continuous C)
    (haconv : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (C t)))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ∃ s ≤ T,
      ε < dist (X n ω s) (leftLim (X n ω : ℝ≥0 → ℝ) s)}) atTop (𝓝 0))
    (hτ : ∀ n, Monotone (τ n)) (hτ0 : ∀ n, τ n 0 = 0) (hN : ∀ n, Monotone (N n))
    (hτN : ∀ n t, τ n (N n t) ≤ t) (hτt : ∀ t, Tendsto (fun n => τ n (N n t)) atTop (𝓝 t))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |X n ω' (τ n (j + 1)) - X n ω' (τ n j)|
        then (X n ω' (τ n (j + 1)) - X n ω' (τ n j)) ^ 2 else 0 |
          reindexFiltration (ℱ n) (hτ n) j] ω}) atTop (𝓝 0)) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧ WeakConv μ X atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), L.map (fun z j => z (t j)) = gaussianFidi C t := by
  have hdet : ∀ (u : ℕ → ℝ≥0) (t : ℝ≥0), Tendsto (fun n => a n (u n)) atTop (𝓝 (C t)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n (u n) - C t| < ε := fun u t h ε hε => by
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
    rwa [Real.dist_eq] at hn
  refine exists_weakConv_gaussian_of_predictable_compensator (A := fun n _ t => a n t) hX hX2
    hX0 hY (fun n => ae_of_all _ fun _ => ha n) (fun n => isLevelAnnounceable_of_deterministic
      (ha n)) (fun n => ae_of_all _ fun _ => ha0 n) hC (fun t ε hε => ?_) hjump hτ hτ0 hN hτN
    hτt (fun t ε hε => ?_) hLind
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdet (fun _ => t) t (haconv t) ε hε] with n hn
    have : {ω : Ω n | ε < |a n t - C t|} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hn.le
    rw [this, measure_empty]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdet _ t (tendsto_apply_of_monotone_of_tendsto ha hC haconv (fun n => hτN n t)
      (hτt t)) ε hε] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    filter_upwards [predictableQuadVar_reindex_ae_eq (X := fun t ω => X n ω t) (hY n) (hτ n)
      (N n t)] with ω hω hmem
    change ε < |predictableQuadVar _ _ _ _ ω - C t| at hmem
    rw [hω, hτ0 n, ha0 n, sub_zero] at hmem
    exact absurd hn (not_lt.2 hmem.le)

end Main

/-! ### Non-vacuity: the scaled simple random walk in continuous time -/

section RandomWalk

/-- The fair coin on `Bool`. -/
private noncomputable def coinC : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinC :=
  ⟨by simp [coinC, ENNReal.inv_two_add_inv_two]⟩

/-- The fair sign `±1`. -/
private def signC (b : Bool) : ℝ := if b then 1 else -1

private theorem integral_signC : ∫ b, signC b ∂coinC = 0 := by
  rw [coinC, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp [signC]

private theorem sq_signC (b : Bool) : signC b ^ 2 = 1 := by cases b <;> norm_num [signC]

private theorem abs_signC (b : Bool) : |signC b| = 1 := by cases b <;> norm_num [signC]

/-- The product of fair coins. -/
private noncomputable def coinsC : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coinC

private instance : IsProbabilityMeasure coinsC := by unfold coinsC; infer_instance

/-- The signs `ξⱼ(ω) = ±1`. -/
private def stepC (j : ℕ) (ω : ℕ → Bool) : ℝ := signC (ω j)

private theorem measurable_stepC (j : ℕ) : Measurable (stepC j) :=
  (measurable_of_countable signC).comp (measurable_pi_apply j)

private theorem iIndepFun_stepC : iIndepFun stepC coinsC :=
  iIndepFun_infinitePi (X := fun _ => signC) fun _ => measurable_of_countable _

private theorem integral_stepC (j : ℕ) : ∫ ω, stepC j ω ∂coinsC = 0 := by
  have h := Measure.infinitePi_map_eval (μ := fun _ : ℕ => coinC) j
  show ∫ ω, signC (ω j) ∂coinsC = 0
  rw [← integral_signC, ← h, integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable signC).aestronglyMeasurable]
  rfl

/-- The natural filtration of the signs. -/
private noncomputable def filtrationC :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural stepC fun j => (measurable_stepC j).stronglyMeasurable

/-- The scale `aₙ = (n + 1)^{-1/2}`. -/
private noncomputable def scaleC (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

private theorem scaleC_pos (n : ℕ) : 0 < scaleC n := by unfold scaleC; positivity

private theorem scaleC_sq (n : ℕ) : scaleC n ^ 2 = 1 / ((n : ℝ) + 1) := by
  unfold scaleC
  rw [div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- The scaled random walk `Mₙ(k) = aₙ ∑_{j < k} ξ_{j+1}`. -/
private noncomputable def walkC (n k : ℕ) (ω : ℕ → Bool) : ℝ :=
  scaleC n * ∑ j ∈ Finset.range k, stepC (j + 1) ω

private theorem walkC_succ_sub (n k : ℕ) (ω : ℕ → Bool) :
    walkC n (k + 1) ω - walkC n k ω = scaleC n * stepC (k + 1) ω := by
  simp only [walkC, Finset.sum_range_succ]; ring

private theorem abs_walkC_le (n k : ℕ) (ω : ℕ → Bool) : |walkC n k ω| ≤ scaleC n * k := by
  unfold walkC
  rw [abs_mul, abs_of_pos (scaleC_pos n)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (scaleC_pos n).le
  simp [stepC, abs_signC]

private theorem measurable_walkC (n k : ℕ) : Measurable (walkC n k) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ => measurable_stepC (j + 1))

private theorem martingale_walkC (n : ℕ) : Martingale (walkC n) filtrationC coinsC := by
  have hadp : StronglyAdapted filtrationC (walkC n) := fun k => by
    refine (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum
      (Finset.range k) (f := fun j => stepC (j + 1)) fun j hj => ?_))
    exact (Filtration.stronglyAdapted_natural (u := stepC)
      (fun j => (measurable_stepC j).stronglyMeasurable) (j + 1)).mono
      (filtrationC.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun k => ?_) fun k => ?_
  · exact (MemLp.of_bound (C := scaleC n * k) (measurable_walkC n k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_walkC_le n k ω)).integrable le_rfl
  · have heq : walkC n (k + 1) - walkC n k = scaleC n • stepC (k + 1) := by
      funext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, walkC_succ_sub]
    rw [heq]
    change coinsC[scaleC n • stepC (k + 1) | Filtration.natural stepC
      (fun j => (measurable_stepC j).stronglyMeasurable) k] =ᵐ[coinsC] 0
    filter_upwards [condExp_smul (μ := coinsC) (scaleC n) (stepC (k + 1))
      (Filtration.natural stepC (fun j => (measurable_stepC j).stronglyMeasurable) k),
      iIndepFun_stepC.condExp_natural_ae_eq_of_lt
        (fun j => (measurable_stepC j).stronglyMeasurable) (Nat.lt_succ_self k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, integral_stepC, smul_zero]
    rfl

private theorem memLp_walkC (n k : ℕ) : MemLp (walkC n k) 2 coinsC :=
  MemLp.of_bound (C := scaleC n * k) (measurable_walkC n k).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_walkC_le n k ω)

private theorem predictableQuadVar_walkC (n k : ℕ) :
    predictableQuadVar (walkC n) filtrationC coinsC k =ᵐ[coinsC]
      fun _ => (k : ℝ) * scaleC n ^ 2 := by
  induction k with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ k ih =>
    have hstep := predictableQuadVar_add_one_sub (f := walkC n) (ℱ := filtrationC)
      (μ := coinsC) k
    have hsq : (walkC n (k + 1) - walkC n k) ^ 2 = fun _ => scaleC n ^ 2 := by
      funext ω
      rw [Pi.pow_apply, Pi.sub_apply, walkC_succ_sub, mul_pow, stepC, sq_signC, mul_one]
    have hc := condExp_sq_sub_ae_eq_of_martingale (martingale_walkC n) (memLp_walkC n) k
    rw [hsq, condExp_const (filtrationC.le k)] at hc
    filter_upwards [ih, hc] with ω h1 h2
    have := congrFun hstep ω
    simp only [Pi.sub_apply] at this
    rw [← h2] at this
    push_cast
    linarith

/-- `Mₙ(k)² − k aₙ²` is a martingale. -/
private theorem martingale_sq_walkC (n : ℕ) :
    Martingale (fun k ω => walkC n k ω ^ 2 - (k : ℝ) * scaleC n ^ 2) filtrationC coinsC := by
  have hadp : StronglyAdapted filtrationC (fun k ω => walkC n k ω ^ 2) := fun k =>
    ((martingale_walkC n).stronglyAdapted k).pow 2
  have hmart := martingale_martingalePart hadp fun k => (memLp_walkC n k).integrable_sq
  refine hmart.congr (fun k => (((martingale_walkC n).stronglyAdapted k).pow 2).sub
    stronglyMeasurable_const) fun k => ?_
  filter_upwards [predictableQuadVar_walkC n k] with ω hω
  rw [← hω]
  rfl

/-- The clocks `Nₙ(t) = ⌊(n + 1) t⌋`. -/
private noncomputable def clockC (n : ℕ) (t : ℝ≥0) : ℕ := ⌊((n : ℝ≥0) + 1) * t⌋₊

private theorem monotone_clockC (n : ℕ) : Monotone (clockC n) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h zero_le)

private theorem clockC_zero (n : ℕ) : clockC n 0 = 0 := by simp [clockC]

/-- The continuous-time filtration `t ↦ 𝒢(⌊(n + 1) t⌋)`. -/
private noncomputable def filtrationCC (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  reindexFiltration filtrationC (monotone_clockC n)

/-- The scaled random walk `t ↦ Mₙ(⌊(n + 1) t⌋)` in `D[0, ∞)`. -/
private noncomputable def pathC (n : ℕ) (ω : ℕ → Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => walkC n (clockC n t) ω)
    (isCadlag_comp_natFloor (fun k => walkC n k ω) (by positivity))

/-- The deterministic compensator `aₙ(t) = ⌊(n + 1) t⌋ / (n + 1)`, which jumps. -/
private noncomputable def compC (n : ℕ) (t : ℝ≥0) : ℝ := (clockC n t : ℝ) * scaleC n ^ 2

/-- The grid `τₙ(j) = j / (n + 1)`. -/
private noncomputable def gridC (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((n : ℝ≥0) + 1)

private theorem monotone_gridC (n : ℕ) : Monotone (gridC n) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) zero_le

private theorem clockC_gridC (n j : ℕ) : clockC n (gridC n j) = j := by
  unfold clockC gridC
  rw [mul_div_cancel₀ _ (by positivity : ((n : ℝ≥0) + 1) ≠ 0), Nat.floor_natCast]

private theorem abs_clockC_div_sub_le (n : ℕ) (t : ℝ≥0) :
    |(clockC n t : ℝ) * (1 / ((n : ℝ) + 1)) - t| ≤ 1 / ((n : ℝ) + 1) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (clockC n t : ℝ) ≤ ((n : ℝ) + 1) * t := by
    unfold clockC
    exact_mod_cast Nat.floor_le (a := ((n : ℝ≥0) + 1) * t) zero_le
  have h2 : ((n : ℝ) + 1) * t < (clockC n t : ℝ) + 1 := by
    unfold clockC
    exact_mod_cast Nat.lt_floor_add_one (((n : ℝ≥0) + 1) * t)
  have key : (clockC n t : ℝ) * (1 / ((n : ℝ) + 1)) - t =
      ((clockC n t : ℝ) - ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
    field_simp
  rw [key, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [abs_le]
  constructor <;> linarith

private theorem gridC_clockC_le (n : ℕ) (t : ℝ≥0) : gridC n (clockC n t) ≤ t := by
  unfold gridC
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le zero_le

private theorem tendsto_one_div_succ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_compC (t : ℝ≥0) : Tendsto (fun n => compC n t) atTop (𝓝 (t : ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_succ
  rw [Real.dist_eq, compC, scaleC_sq]
  exact abs_clockC_div_sub_le n t

private theorem tendsto_gridC_clockC (t : ℝ≥0) :
    Tendsto (fun n => gridC n (clockC n t)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_succ
  rw [Real.dist_eq]
  have : ((gridC n (clockC n t) : ℝ≥0) : ℝ) = (clockC n t : ℝ) * (1 / ((n : ℝ) + 1)) := by
    simp [gridC, div_eq_mul_inv]
  rw [this]
  exact abs_clockC_div_sub_le n t

private theorem tendsto_scaleC : Tendsto scaleC atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine this.inv_tendsto_atTop.congr fun n => ?_
  simp [scaleC]

/-- **Non-vacuity of `exists_weakConv_gaussian_of_deterministic_compensator`** (and through it of
`exists_weakConv_gaussian_of_predictable_compensator`): the scaled simple random walk
`Xₙ(t) = (n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξ_{j+1}` is a cadlag martingale in continuous time for
the filtration `t ↦ σ(ξ₀, ξ₁, …, ξ_{⌊(n + 1) t⌋})` (the sign `ξ₀` is independent of the walk
and unused), with the deterministic compensator
`aₙ(t) = ⌊(n + 1) t⌋ / (n + 1)`, which jumps at every multiple of `1 / (n + 1)` and tends to
`C(t) = t`. With the skeletons `τₙ(j) = j / (n + 1)` and `Nₙ(t) = ⌊(n + 1) t⌋` all hypotheses
hold, so `Xₙ` converges in `D[0, ∞)` to a law concentrated on continuous paths with the
finite-dimensional laws of Brownian motion. -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => coinsC) pathC atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0),
        L.map (fun z j => z (t j)) = gaussianFidi (fun s : ℝ≥0 => (s : ℝ)) t := by
  have hscale : Tendsto scaleC atTop (𝓝 0) := tendsto_scaleC
  refine exists_weakConv_gaussian_of_deterministic_compensator (ℱ := filtrationCC)
    (a := compC) (τ := gridC) (N := clockC)
    (fun n => martingale_reindex (martingale_walkC n) (monotone_clockC n))
    (fun n t => memLp_walkC n (clockC n t))
    (fun n => Eventually.of_forall fun ω => by
      show walkC n (clockC n 0) ω = 0
      simp [clockC_zero, walkC])
    (fun n => martingale_reindex (martingale_sq_walkC n) (monotone_clockC n))
    (fun n s t hst => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (monotone_clockC n hst))
      (sq_nonneg _))
    (fun n => by simp [compC, clockC_zero]) NNReal.continuous_coe tendsto_compC
    (fun T ε hε => ?_) monotone_gridC (fun n => by simp [gridC]) monotone_clockC
    gridC_clockC_le tendsto_gridC_clockC (fun t ε η hε hη => ?_)
  · -- the jumps are `aₙ → 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (gt_mem_nhds hε)] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    obtain ⟨s, -, hs⟩ := hω
    have := dist_leftLim_comp_natFloor_le (fun k => walkC n k ω) (c := (n : ℝ≥0) + 1)
      (by positivity) (b := scaleC n) (fun k => by
        rw [Real.dist_eq, walkC_succ_sub, abs_mul, abs_of_pos (scaleC_pos n), stepC, abs_signC,
          mul_one]) (scaleC_pos n).le s
    exact absurd hn (not_lt.2 (hs.trans_le this).le)
  · -- the conditional Lindeberg condition along the skeleton: the summands vanish once `aₙ ≤ ε`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (ge_mem_nhds hε)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    have hinc : ∀ j ω', pathC n ω' (gridC n (j + 1)) - pathC n ω' (gridC n j) =
        scaleC n * stepC (j + 1) ω' := fun j ω' => by
      show walkC n (clockC n (gridC n (j + 1))) ω' - walkC n (clockC n (gridC n j)) ω' = _
      rw [clockC_gridC, clockC_gridC, walkC_succ_sub]
    have hzero : ∀ j, (fun ω' => if ε < |pathC n ω' (gridC n (j + 1)) - pathC n ω' (gridC n j)|
        then (pathC n ω' (gridC n (j + 1)) - pathC n ω' (gridC n j)) ^ 2 else 0) =
        fun _ => (0 : ℝ) := fun j => by
      funext ω'
      rw [hinc, abs_mul, abs_of_pos (scaleC_pos n), stepC, abs_signC, mul_one,
        ite_eq_right (not_lt.2 hn)]
    have hae : ∀ᵐ ω ∂coinsC, ∀ j, coinsC[fun ω' => if ε <
        |pathC n ω' (gridC n (j + 1)) - pathC n ω' (gridC n j)| then
        (pathC n ω' (gridC n (j + 1)) - pathC n ω' (gridC n j)) ^ 2 else 0 |
          reindexFiltration (filtrationCC n) (monotone_gridC n) j] ω = 0 := by
      refine ae_all_iff.2 fun j => ?_
      rw [hzero j]
      exact Eventually.of_forall fun ω => by simp
    filter_upwards [hae] with ω hω hmem
    simp only [hω, Finset.sum_const_zero] at hmem
    exact absurd hmem (not_lt.2 hη.le)

end RandomWalk

end EmpiricalProcess
