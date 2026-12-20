/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesUnboundedCLT
import EmpiricalProcess.Literature.DelBarrioLoubesTwoSample

/-!
# del Barrio and Loubes (2019): the two-sample CLT under moment conditions, abstract form

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

For i.i.d. `X₁, …, Xₙ ~ P` and i.i.d. `Y₁, …, Yₘ ~ Q`, independent of each other, the paper
proves (Theorem 3.3, second claim, p. 942) `nm/(n+m) Var Rₙ,ₘ → 0` for the two-sample remainder
`Rₙ,ₘ = W₂²(Pₙ, Qₘ) − ∫ (‖x‖² − 2φ₀) dPₙ − ∫ (‖y‖² − 2ψ₀) dQₘ`, and deduces (Theorem 4.1, second
part, p. 944) the variance limit and the CLT with variance `(1 − λ)σ²(P, Q) + λσ²(Q, P)`. The
proof (pp. 942–944) is the one-sample argument of Theorem 3.2 (pp. 940–942) on each sample: the
Efron–Stein inequality for the pooled sample, the uniform integrability of the scaled
increments from moments of order `4 + δ`, and their convergence in probability to `0` from the
dual sandwich and the stability (9) of the potentials.

This file proves these statements for an abstract two-sample statistic `T n m x y` with
unbounded values, under moment conditions. It generalizes the bounded framework of
`EmpiricalProcess.Literature.DelBarrioLoubesTwoSample` (bounded `T`, `a₀`, `c₀`) in the same way
as `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedCLT` generalizes the one-sample bounded
framework. The concrete statistic `W₂²(Pₙ, Qₘ)` is treated in
`EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded`.

## Main declarations

* `variance_remainder₂_le_sum_posPart` — **the Efron–Stein inequality for the two-sample
  remainder** (proof of Theorem 3.3, p. 943), for square-integrable statistics:
  `Var Rₙ,ₘ ≤ ∑_{i<n} E(Rₙ,ₘ − Rₙ,ₘ^{(i)})²₊ + ∑_{j<m} E(Rₙ,ₘ − Rₙ,ₘ^{[j]})²₊`, where
  `Rₙ,ₘ^{(i)}` replaces `Xᵢ` by `X_{n+i}` and `Rₙ,ₘ^{[j]}` replaces `Yⱼ` by `Y_{m+j}`. The two
  samples are pooled into one independent sequence by an injective reindexing.
* `tendsto_avg_integral_sq_of_moment` — the truncation argument (uniform integrability):
  averaged second moments tend to `0` if averaged `p`-th moments (`p > 2`) are bounded and
  the averaged exceedance probabilities tend to `0`.
* `tendsto_avg_measureReal_lt_of_sandwich` — convergence in probability of sandwiched
  increments from a stability hypothesis, along an arbitrary sequence of sample sizes.
* `tendsto_mul_variance_remainder₂_of_moment` — **Theorem 3.3** (p. 942), second claim,
  abstract form under moment conditions: `nm/(n+m) Var Rₙ,ₘ → 0` along sizes `(n_k, m_k)`.
* `tendsto_integral_sq_linearization₂_of_remainder`, `tendsto_mul_variance₂_of_remainder`,
  `tendstoInDistribution_two_sample_of_remainder` — **Theorem 4.1** (p. 944), third and
  fourth displays, for square-integrable statistics with negligible remainder.

## Deviations

* The moments of `a₀(X₀)` and `c₀(Y₀)` of order `p > 2` are assumed (for the transport
  potentials they follow from moments of order `2p` of `P` and `Q`).
* `n_k/(n_k + m_k) → ρ ∈ [0, 1]`; the paper's `λ ∈ (0, 1)` is not needed. The remainder bound
  needs neither `n_k, m_k → ∞` nor the limit `ρ`.
* The paper's Efron–Stein form `Var Z ≤ ∑ E(Z − Zᵢ)²₊` is used as in the one-sample file
  (`variance_le_sum_posPart`), with the independent copies `X_{n+i}` and `Y_{m+j}`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-! ### Pooling the two samples into one independent sequence -/

section Pool

/-- An injective reindexing of `ℕ ⊕ ℕ` adapted to sizes `n, m`: `0, …, n-1` go to `X₀, …`,
`n, …, n+m-1` to `Y₀, …`, then the copies `X_n, …, X_{2n-1}` and `Y_m, …, Y_{2m-1}`, then the
rest alternately. -/
private def poolIndex (n m i : ℕ) : ℕ ⊕ ℕ :=
  if i < n then Sum.inl i
  else if i < n + m then Sum.inr (i - n)
  else if i < 2 * n + m then Sum.inl (i - m)
  else if i < 2 * n + 2 * m then Sum.inr (i - 2 * n)
  else if (i - (2 * n + 2 * m)) % 2 = 0 then Sum.inl (2 * n + (i - (2 * n + 2 * m)) / 2)
  else Sum.inr (2 * m + (i - (2 * n + 2 * m)) / 2)

private theorem poolIndex_injective (n m : ℕ) : Function.Injective (poolIndex n m) := by
  intro a b h
  simp only [poolIndex] at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq] at h <;> omega

private theorem poolIndex_of_lt {n m i : ℕ} (h : i < n) : poolIndex n m i = Sum.inl i := by
  simp [poolIndex, h]

private theorem poolIndex_add {n m j : ℕ} (h : j < m) : poolIndex n m (n + j) = Sum.inr j := by
  simp only [poolIndex, show ¬ n + j < n by omega, show n + j < n + m by omega, ↓reduceIte]
  congr 1
  omega

private theorem poolIndex_copyX {n m i : ℕ} (h : i < n) :
    poolIndex n m (n + m + i) = Sum.inl (n + i) := by
  simp only [poolIndex, show ¬ n + m + i < n by omega, show ¬ n + m + i < n + m by omega,
    show n + m + i < 2 * n + m by omega, ↓reduceIte]
  congr 1
  omega

private theorem poolIndex_copyY {n m j : ℕ} (h : j < m) :
    poolIndex n m (n + m + (n + j)) = Sum.inr (m + j) := by
  simp only [poolIndex, show ¬ n + m + (n + j) < n by omega,
    show ¬ n + m + (n + j) < n + m by omega, show ¬ n + m + (n + j) < 2 * n + m by omega,
    show n + m + (n + j) < 2 * n + 2 * m by omega, ↓reduceIte]
  congr 1
  omega

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : ℕ → Ω → 𝒳}

/-- The pooled sequence for sizes `n, m`. -/
private def poolSeq (X Y : ℕ → Ω → 𝒳) (n m i : ℕ) : Ω → 𝒳 := Sum.elim X Y (poolIndex n m i)

private theorem iIndepFun_poolSeq (hXY : iIndepFun (Sum.elim X Y) μ) (n m : ℕ) :
    iIndepFun (poolSeq X Y n m) μ :=
  hXY.precomp (g := poolIndex n m) (poolIndex_injective n m)

private theorem measurable_poolSeq (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (n m i : ℕ) : Measurable (poolSeq X Y n m i) := by
  simp only [poolSeq]
  rcases poolIndex n m i with j | k
  · exact hXm j
  · exact hYm k

private theorem map_poolSeq_copy (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {n m i : ℕ} (hi : i < n + m) :
    μ.map (poolSeq X Y n m (n + m + i)) = μ.map (poolSeq X Y n m i) := by
  simp only [poolSeq]
  by_cases h : i < n
  · rw [poolIndex_copyX h, poolIndex_of_lt h]
    exact (hXid (n + i)).map_eq.trans (hXid i).map_eq.symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [poolIndex_copyY (by omega), poolIndex_add (by omega)]
    exact (hYid (m + j)).map_eq.trans (hYid j).map_eq.symm

end Pool

/-! ### The two-sample remainder as a function of a pooled vector -/

section Remainder

variable {𝒳 : Type*} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ} {a₀ c₀ : 𝒳 → ℝ}

/-- Splicing two samples into one vector: `x₀, …, x_{n-1}`, then `y₀, y₁, …`. -/
def spliceSamples (n : ℕ) (x y : ℕ → 𝒳) : ℕ → 𝒳 := fun j => if j < n then x j else y (j - n)

/-- The remainder depends only on `x₀, …, x_{n-1}` and `y₀, …, y_{m-1}` when `T` does. -/
theorem remainder₂_congr
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y') {n m : ℕ} {x x' y y' : ℕ → 𝒳} (hx : ∀ j < n, x j = x' j)
    (hy : ∀ k < m, y k = y' k) :
    remainder₂ T a₀ c₀ n m x y = remainder₂ T a₀ c₀ n m x' y' := by
  have h1 : ∑ j ∈ range n, a₀ (x j) = ∑ j ∈ range n, a₀ (x' j) :=
    sum_congr rfl fun j hj => by rw [hx j (mem_range.1 hj)]
  have h2 : ∑ k ∈ range m, c₀ (y k) = ∑ k ∈ range m, c₀ (y' k) :=
    sum_congr rfl fun k hk => by rw [hy k (mem_range.1 hk)]
  simp only [remainder₂]
  rw [hTd n m x x' y y' hx hy, h1, h2]

/-- A statistic depending on the first `n` and `m` coordinates is a function of the spliced
vector `spliceSamples n x y`. -/
theorem apply_eq_spliceSamples
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y') (n m : ℕ) (x y : ℕ → 𝒳) :
    T n m x y = T n m (spliceSamples n x y) (fun j => spliceSamples n x y (n + j)) :=
  hTd n m _ _ _ _ (fun j hj => by simp [spliceSamples, hj])
    (fun k _ => by simp [spliceSamples])

variable [MeasurableSpace 𝒳]

/-- Splicing two measurable sample vectors is measurable. -/
theorem measurable_spliceSamples {α : Type*} [MeasurableSpace α] {x y : α → ℕ → 𝒳}
    (hx : Measurable x) (hy : Measurable y) (n : ℕ) :
    Measurable fun a => spliceSamples n (x a) (y a) := by
  refine measurable_pi_iff.2 fun j => ?_
  simp only [spliceSamples]
  split_ifs
  · exact (measurable_pi_apply j).comp hx
  · exact (measurable_pi_apply (j - n)).comp hy

/-- Measurability of `a ↦ T n m (x a) (y a)` from measurability of `T` on pooled vectors. -/
theorem measurable_comp_two_sample
    (hTm : ∀ n m, Measurable fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j)))
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y') {α : Type*} [MeasurableSpace α] {x y : α → ℕ → 𝒳}
    (hx : Measurable x) (hy : Measurable y) (n m : ℕ) :
    Measurable fun a => T n m (x a) (y a) := by
  have e : (fun a => T n m (x a) (y a)) =
      (fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j))) ∘
        (fun a => spliceSamples n (x a) (y a)) :=
    funext fun a => apply_eq_spliceSamples hTd n m _ _
  rw [e]
  exact (hTm n m).comp (measurable_spliceSamples hx hy n)

/-- The two-sample remainder is measurable in the samples when `T` is (in pooled form). -/
theorem measurable_remainder₂_comp
    (hTm : ∀ n m, Measurable fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j)))
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y') (ha₀m : Measurable a₀) (hc₀m : Measurable c₀)
    {α : Type*} [MeasurableSpace α] {x y : α → ℕ → 𝒳}
    (hx : Measurable x) (hy : Measurable y) (n m : ℕ) :
    Measurable fun a => remainder₂ T a₀ c₀ n m (x a) (y a) := by
  simp only [remainder₂]
  refine ((measurable_comp_two_sample hTm hTd hx hy n m).sub (measurable_const.mul
    (Finset.measurable_sum (range n) fun j _ => ha₀m.comp ((measurable_pi_apply j).comp hx)))).sub
    (measurable_const.mul
      (Finset.measurable_sum (range m) fun k _ => hc₀m.comp ((measurable_pi_apply k).comp hy)))

end Remainder

/-! ### The Efron–Stein inequality for the two-sample remainder -/

section EfronStein

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
  {a₀ c₀ : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- The values of the pooled vector at the sample coordinates. -/
private theorem poolSeq_sample (n m : ℕ) (ω : Ω) :
    (∀ j < n, poolSeq X Y n m j ω = X j ω) ∧ ∀ k < m, poolSeq X Y n m (n + k) ω = Y k ω := by
  refine ⟨fun j hj => ?_, fun k hk => ?_⟩
  · simp [poolSeq, poolIndex_of_lt hj]
  · simp [poolSeq, poolIndex_add hk]

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- A functional of the two samples, read on a pooled vector. -/
private theorem comp_pool_eq {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y')
    (ω : Ω) :
    F (fun j => poolSeq X Y n m j ω) (fun k => poolSeq X Y n m (n + k) ω) =
      F (fun j => X j ω) (fun k => Y k ω) :=
  hF _ _ _ _ (poolSeq_sample n m ω).1 (poolSeq_sample n m ω).2

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Replacing a coordinate `i < n` of the pooled vector by its copy replaces `Xᵢ` by
`X_{n+i}`. -/
private theorem comp_pool_update_X {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y')
    {i : ℕ} (hi : i < n) (ω : Ω) :
    F (Function.update (fun j => poolSeq X Y n m j ω) i (poolSeq X Y n m (n + m + i) ω))
      (fun k => Function.update (fun j => poolSeq X Y n m j ω) i
        (poolSeq X Y n m (n + m + i) ω) (n + k)) =
      F (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun k => Y k ω) := by
  refine hF _ _ _ _ (fun j hj => ?_) (fun k hk => ?_)
  · rcases eq_or_ne j i with rfl | hji
    · simp [poolSeq, poolIndex_copyX hi]
    · simp [Function.update_of_ne hji, (poolSeq_sample n m ω).1 j hj]
  · rw [Function.update_of_ne (by omega)]
    exact (poolSeq_sample n m ω).2 k hk

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Replacing the coordinate `n + j` of the pooled vector by its copy replaces `Yⱼ` by
`Y_{m+j}`. -/
private theorem comp_pool_update_Y {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y')
    {j : ℕ} (hj : j < m) (ω : Ω) :
    F (Function.update (fun i => poolSeq X Y n m i ω) (n + j)
        (poolSeq X Y n m (n + m + (n + j)) ω))
      (fun k => Function.update (fun i => poolSeq X Y n m i ω) (n + j)
        (poolSeq X Y n m (n + m + (n + j)) ω) (n + k)) =
      F (fun i => X i ω) (Function.update (fun k => Y k ω) j (Y (m + j) ω)) := by
  refine hF _ _ _ _ (fun i hi => ?_) (fun k hk => ?_)
  · rw [Function.update_of_ne (by omega)]
    exact (poolSeq_sample n m ω).1 i hi
  · rcases eq_or_ne k j with rfl | hkj
    · simp [poolSeq, poolIndex_copyY hk]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hkj]
      exact (poolSeq_sample n m ω).2 k hk

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private theorem dependsOn_pool {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y') :
    DependsOn (fun w : ℕ → 𝒳 => F w (fun k => w (n + k))) (range (n + m) : Set ℕ) :=
  fun w w' h => hF _ _ _ _ (fun j hj => h j (by simp; omega))
    (fun k hk => h (n + k) (by simp; omega))

/-- **The Efron–Stein inequality for the two-sample remainder** (proof of Theorem 3.3, second
claim, p. 943), for square-integrable statistics:
`Var Rₙ,ₘ ≤ ∑_{i<n} E(Rₙ,ₘ − Rₙ,ₘ^{(i)})²₊ + ∑_{j<m} E(Rₙ,ₘ − Rₙ,ₘ^{[j]})²₊`, where
`Rₙ,ₘ^{(i)}` replaces `Xᵢ` by its copy `X_{n+i}` and `Rₙ,ₘ^{[j]}` replaces `Yⱼ` by `Y_{m+j}`. -/
theorem variance_remainder₂_le_sum_posPart (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hTm : ∀ n m, Measurable fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j)))
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) (n m : ℕ)
    (hR2 : Integrable (fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω)
      (fun k => Y k ω) ^ 2) μ) :
    Var[fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω); μ] ≤
      ∑ i ∈ range n, ∫ ω, max (remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω) -
        remainder₂ T a₀ c₀ n m (Function.update (fun j => X j ω) i (X (n + i) ω))
          (fun k => Y k ω)) 0 ^ 2 ∂μ +
      ∑ j ∈ range m, ∫ ω, max (remainder₂ T a₀ c₀ n m (fun i => X i ω) (fun k => Y k ω) -
        remainder₂ T a₀ c₀ n m (fun i => X i ω)
          (Function.update (fun k => Y k ω) j (Y (m + j) ω))) 0 ^ 2 ∂μ := by
  set W := poolSeq X Y n m with hW
  have hWm : ∀ i, Measurable (W i) := measurable_poolSeq hXm hYm n m
  have hWi : iIndepFun W μ := iIndepFun_poolSeq hXY n m
  have hsample : Measurable fun ω i => W i ω := measurable_pi_iff.2 hWm
  have hRd : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      remainder₂ T a₀ c₀ n m x y = remainder₂ T a₀ c₀ n m x' y' :=
    fun x x' y y' hx hy => remainder₂_congr hTd hx hy
  set f : (ℕ → 𝒳) → ℝ := fun w => remainder₂ T a₀ c₀ n m w (fun k => w (n + k)) with hf
  have hfm : Measurable f :=
    measurable_remainder₂_comp hTm hTd ha₀m hc₀m measurable_id
      (measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)) n m
  have hfd : DependsOn f (range (n + m) : Set ℕ) := dependsOn_pool hRd
  have hfW : ∀ ω, f (fun i => W i ω) =
      remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω) := fun ω =>
    comp_pool_eq (F := fun x y => remainder₂ T a₀ c₀ n m x y) hRd ω
  have hf2 : Integrable (fun ω => f (fun i => W i ω) ^ 2) μ := by
    simp_rw [hfW]; exact hR2
  have hcopy : ∀ i < n + m, μ.map (W (n + m + i)) = μ.map (W i) := fun i hi =>
    map_poolSeq_copy hXid hYid hi
  have hES := variance_le_sum_posPart hWm hWi hcopy hfm hfd hf2
  rw [sum_congr rfl fun i hi => (integral_sq_max_sub_comm hWm hWi (mem_range.1 hi)
    (hcopy i (mem_range.1 hi)) hfm hfd).symm, sum_range_add] at hES
  have hvar : Var[fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω); μ] =
      ∫ ω, (f (fun i => W i ω) - ∫ ω', f (fun i => W i ω') ∂μ) ^ 2 ∂μ := by
    simp_rw [hfW]
    exact variance_eq_integral ((hfm.comp hsample).aemeasurable.congr
      (Eventually.of_forall fun ω => hfW ω))
  rw [hvar]
  refine hES.trans (le_of_eq ?_)
  congr 1
  · refine sum_congr rfl fun i hi => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hf]
    rw [comp_pool_eq (F := fun x y => remainder₂ T a₀ c₀ n m x y) hRd ω,
      comp_pool_update_X (F := fun x y => remainder₂ T a₀ c₀ n m x y) hRd (mem_range.1 hi) ω]
  · refine sum_congr rfl fun j hj => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hf]
    rw [comp_pool_eq (F := fun x y => remainder₂ T a₀ c₀ n m x y) hRd ω,
      comp_pool_update_Y (F := fun x y => remainder₂ T a₀ c₀ n m x y) hRd (mem_range.1 hj) ω]

omit [IsProbabilityMeasure μ] in
/-- **The exchange of `Xᵢ` and its copy `X_{n+i}`** for a functional `F` of the two samples:
`g(F(X, Y) − F(Xⁱ, Y))` and `g(F(Xⁱ, Y) − F(X, Y))` have equal expectations. -/
theorem integral_comp_sub_update_left_comm (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hFm : Measurable fun w : ℕ → 𝒳 => F w (fun k => w (n + k)))
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y')
    {g : ℝ → ℝ} (hg : Measurable g) {i : ℕ} (hi : i < n) :
    ∫ ω, g (F (fun j => X j ω) (fun k => Y k ω) -
      F (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun k => Y k ω)) ∂μ =
    ∫ ω, g (F (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun k => Y k ω) -
      F (fun j => X j ω) (fun k => Y k ω)) ∂μ := by
  have h := integral_comp_sub_update_comm (measurable_poolSeq hXm hYm n m)
    (iIndepFun_poolSeq hXY n m) (show i < n + m by omega)
    (map_poolSeq_copy hXid hYid (show i < n + m by omega)) hFm (dependsOn_pool hF) hg
  simp only [comp_pool_eq hF, comp_pool_update_X hF hi] at h
  exact h

omit [IsProbabilityMeasure μ] in
/-- Exchanging `Xᵢ` and its copy `X_{n+i}` preserves integrability of `g(F(x) − F(xⁱ))`. -/
theorem integrable_comp_sub_update_left_comm (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    {n m : ℕ} {F : (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
    (hFm : Measurable fun w : ℕ → 𝒳 => F w (fun k => w (n + k)))
    (hF : ∀ x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) → F x y = F x' y')
    {g : ℝ → ℝ} (hg : Measurable g) {i : ℕ} (hi : i < n)
    (h : Integrable (fun ω => g (F (Function.update (fun j => X j ω) i (X (n + i) ω))
      (fun k => Y k ω) - F (fun j => X j ω) (fun k => Y k ω))) μ) :
    Integrable (fun ω => g (F (fun j => X j ω) (fun k => Y k ω) -
      F (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun k => Y k ω))) μ := by
  have h' := integrable_comp_sub_update_comm (measurable_poolSeq hXm hYm n m)
    (iIndepFun_poolSeq hXY n m) (show i < n + m by omega)
    (map_poolSeq_copy hXid hYid (show i < n + m by omega)) hFm (dependsOn_pool hF) hg
  simp only [comp_pool_eq hF, comp_pool_update_X hF hi] at h'
  exact h' h

end EfronStein

/-! ### Uniform integrability along a sequence of sample sizes -/

section Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The truncation argument** (uniform integrability, proof of Theorem 3.2, pp. 941–942),
along an arbitrary filter: if nonnegative `Z k i` (`i < N k`) have averaged `p`-th moments
eventually bounded for some `p > 2` and averaged exceedance probabilities
`N⁻¹ ∑_{i<N} P(Z k i > ε)` tending to `0` for every `ε > 0`, then their averaged second
moments tend to `0`. -/
theorem tendsto_avg_integral_sq_of_moment {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {Z : ι → ℕ → Ω → ℝ} (hZm : ∀ k i, Measurable (Z k i)) (hZ0 : ∀ k i ω, 0 ≤ Z k i ω)
    {p : ℝ} (hp : 2 < p) (hZp : ∀ᶠ k in l, ∀ i < N k, Integrable (fun ω => Z k i ω ^ p) μ)
    {C : ℝ} (hC : ∀ᶠ k in l, (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ p ∂μ ≤ C)
    (hprob : ∀ ε > 0, Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i ∈ range (N k),
      μ.real {ω | ε < Z k i ω}) l (𝓝 0)) :
    Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ 2 ∂μ) l (𝓝 0) := by
  have hnn : ∀ k, 0 ≤ (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ 2 ∂μ := fun k =>
    mul_nonneg (by positivity) (sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (hnn k),
    fun δ hδ => ?_⟩
  set C' := max C 0 with hC'
  set ε := min 1 (δ / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε2 : ε ^ 2 ≤ δ / 4 :=
    (pow_le_of_le_one hε0.le (min_le_left _ _) two_ne_zero).trans (min_le_right _ _)
  have hlimM : Tendsto (fun M : ℝ => C' / M ^ (p - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  obtain ⟨M, hM1, hM0⟩ := ((hlimM.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).and
    (eventually_gt_atTop 0)).exists
  have hM' : 0 < M ^ (p - 2) := Real.rpow_pos_of_pos hM0 _
  have hP := (hprob ε hε0).const_mul (M ^ 2)
  rw [mul_zero] at hP
  filter_upwards [(tendsto_order.1 hP).2 (δ / 4) (by positivity), hZp, hC] with k hk hkp hkC
  have h2 : ∀ i ∈ range (N k), ∫ ω, Z k i ω ^ 2 ∂μ ≤
      ε ^ 2 + M ^ 2 * μ.real {ω | ε < Z k i ω} + (∫ ω, Z k i ω ^ p ∂μ) / M ^ (p - 2) :=
    fun i hi => integral_sq_le_add_measureReal_add (hZm k i) (hZ0 k i) ε hM0 hp.le
      (hkp i (mem_range.1 hi))
  rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
  · rw [h0]
    simp only [CharP.cast_eq_zero, inv_zero, range_zero, sum_empty, mul_zero]
    exact hδ
  have hN : (0 : ℝ) < N k := by exact_mod_cast hpos
  have h4 : ((N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ p ∂μ) / M ^ (p - 2) ≤
      C' / M ^ (p - 2) := div_le_div_of_nonneg_right (hkC.trans (le_max_left _ _)) hM'.le
  calc (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ 2 ∂μ
      ≤ (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), (ε ^ 2 + M ^ 2 * μ.real {ω | ε < Z k i ω} +
          (∫ ω, Z k i ω ^ p ∂μ) / M ^ (p - 2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h2) (by positivity)
    _ = ε ^ 2 + M ^ 2 * ((N k : ℝ)⁻¹ * ∑ i ∈ range (N k), μ.real {ω | ε < Z k i ω}) +
          ((N k : ℝ)⁻¹ * ∑ i ∈ range (N k), ∫ ω, Z k i ω ^ p ∂μ) / M ^ (p - 2) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          ← mul_sum, ← sum_div]
        field_simp
    _ < δ := by linarith

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The sandwich gives convergence in probability of the increments** (proof of Theorem 3.2,
pp. 940–941, along a sequence of sample sizes `N k`). Let `V k i` (`i < N k`) be bounded by
`D k ω (Xᵢ) − D k ω (X_{N k + i})` whenever `X_{N k + i} ∈ dom k ω`, for all large `k`
(`hsand`), where `D k ω`
and `dom k ω` may depend on the whole sample path, and suppose (`hstab`) that for every
`η > 0` there is a measurable `K` with `P(X₀ ∉ K) ≤ η` such that, almost surely, `K` is
eventually contained in `dom k ω` and `D k ω` converges uniformly on `K` up to constants.
Then `N⁻¹ ∑_{i<N} P(V k i > ε) → 0` for every `ε > 0`. -/
theorem tendsto_avg_measureReal_lt_of_sandwich {X : ℕ → Ω → 𝒳} (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {N : ℕ → ℕ} {V : ℕ → ℕ → Ω → ℝ}
    (hVm : ∀ k i, Measurable (V k i)) {D : ℕ → Ω → 𝒳 → ℝ} {dom : ℕ → Ω → Set 𝒳}
    (hsand : ∀ᶠ k in atTop, ∀ i ω, i < N k → X (N k + i) ω ∈ dom k ω →
      V k i ω ≤ D k ω (X i ω) - D k ω (X (N k + i) ω))
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ u ∈ K,
        u ∈ dom k ω ∧ |D k ω u - c k| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), μ.real {ω | ε < V k i ω}) atTop
      (𝓝 0) := by
  have hnn : ∀ k, 0 ≤ (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), μ.real {ω | ε < V k i ω} :=
    fun k => mul_nonneg (by positivity) (sum_nonneg fun i _ => measureReal_nonneg)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (hnn k),
    fun δ hδ => ?_⟩
  obtain ⟨K, hK, hKη, hae⟩ := hstab (δ / 4) (by positivity)
  set B : ℕ → ℕ → Set Ω := fun k i =>
    {ω | X i ω ∈ K} ∩ {ω | X (N k + i) ω ∈ K} ∩ {ω | ε < V k i ω} with hB
  have hBm : ∀ k i, MeasurableSet (B k i) := fun k i =>
    ((hXm i hK).inter (hXm (N k + i) hK)).inter (measurableSet_lt measurable_const (hVm k i))
  set g : ℕ → Ω → ℝ := fun k ω => (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), (B k i).indicator 1 ω
    with hg
  have hgm : ∀ k, Measurable (g k) := fun k => measurable_const.mul
    (Finset.measurable_sum (range (N k)) fun i _ => measurable_one.indicator (hBm k i))
  have hind01 : ∀ k i ω, 0 ≤ (B k i).indicator (1 : Ω → ℝ) ω ∧
      (B k i).indicator (1 : Ω → ℝ) ω ≤ 1 := by
    intro k i ω
    by_cases h : ω ∈ B k i <;> simp [Set.indicator, h]
  have hg1 : ∀ k ω, ‖g k ω‖ ≤ 1 := by
    intro k ω
    have h0 : 0 ≤ ∑ i ∈ range (N k), (B k i).indicator (1 : Ω → ℝ) ω :=
      sum_nonneg fun i _ => (hind01 k i ω).1
    have h1 : ∑ i ∈ range (N k), (B k i).indicator (1 : Ω → ℝ) ω ≤ N k := by
      calc _ ≤ ∑ _i ∈ range (N k), (1 : ℝ) := sum_le_sum fun i _ => (hind01 k i ω).2
        _ = N k := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) h0)]
    rcases Nat.eq_zero_or_pos (N k) with h | hn
    · simp [h]
    · have hn' : (0 : ℝ) < N k := by exact_mod_cast hn
      rw [inv_mul_le_iff₀ hn']
      linarith
  have hglim : ∀ᵐ ω ∂μ, Tendsto (fun k => g k ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω ⟨c, hc⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc (ε / 3) (by positivity), hsand] with k hk hks
    have : ∀ i ∈ range (N k), (B k i).indicator (1 : Ω → ℝ) ω = 0 := by
      intro i hi
      refine Set.indicator_of_notMem (fun hω => ?_) _
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      obtain ⟨-, e1⟩ := hk _ h1
      obtain ⟨hdom, e2⟩ := hk _ h2
      have hs := hks i ω (mem_range.1 hi) hdom
      have e1 := abs_le.1 e1
      have e2 := abs_le.1 e2
      have h3 : ε < V k i ω := h3
      linarith [e1.1, e1.2, e2.1, e2.2]
    show (0 : ℝ) = g k ω
    simp only [hg, sum_eq_zero this, mul_zero]
  have hint : Tendsto (fun k => ∫ ω, g k ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hgm k).aestronglyMeasurable) (integrable_const 1)
      (fun k => Eventually.of_forall (hg1 k)) hglim
    simpa using this
  have hgint : ∀ k, ∫ ω, g k ω ∂μ = (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), μ.real (B k i) := by
    intro k
    simp only [hg]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact sum_congr rfl fun i _ => integral_indicator_one (hBm k i)
    · intro i _
      exact (integrable_const (1 : ℝ)).indicator (hBm k i)
  have hX0 : ∀ j, μ.real {ω | X j ω ∉ K} = μ.real {ω | X 0 ω ∉ K} := by
    intro j
    have := (hident j).measure_mem_eq hK.compl
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal this
  have hle : ∀ k i, μ.real {ω | ε < V k i ω} ≤ δ / 4 + δ / 4 + μ.real (B k i) := by
    intro k i
    have hsub : {ω | ε < V k i ω} ⊆
        ({ω | X i ω ∉ K} ∪ {ω | X (N k + i) ω ∉ K}) ∪ B k i := by
      intro ω hω
      by_cases h1 : X i ω ∈ K
      · by_cases h2 : X (N k + i) ω ∈ K
        · exact Or.inr ⟨⟨h1, h2⟩, hω⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    calc μ.real {ω | ε < V k i ω}
        ≤ μ.real (({ω | X i ω ∉ K} ∪ {ω | X (N k + i) ω ∉ K}) ∪ B k i) :=
          measureReal_mono hsub
      _ ≤ μ.real ({ω | X i ω ∉ K} ∪ {ω | X (N k + i) ω ∉ K}) + μ.real (B k i) :=
          measureReal_union_le _ _
      _ ≤ μ.real {ω | X i ω ∉ K} + μ.real {ω | X (N k + i) ω ∉ K} + μ.real (B k i) := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ _ := by rw [hX0 i, hX0 (N k + i)]; linarith
  filter_upwards [(tendsto_order.1 hint).2 (δ / 4) (by positivity)] with k hk
  have hn1 : (N k : ℝ)⁻¹ * ∑ _i ∈ range (N k), (δ / 4 + δ / 4) ≤ δ / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos (N k) with h | hn0
    · rw [h]
      simp only [CharP.cast_eq_zero, inv_zero, mul_zero, zero_mul]
      positivity
    · rw [inv_mul_cancel₀ (by exact_mod_cast hn0.ne')]
      linarith
  calc (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), μ.real {ω | ε < V k i ω}
      ≤ (N k : ℝ)⁻¹ * ∑ i ∈ range (N k), (δ / 4 + δ / 4 + μ.real (B k i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle k i) (by positivity)
    _ = (N k : ℝ)⁻¹ * ∑ _i ∈ range (N k), (δ / 4 + δ / 4) + ∫ ω, g k ω ∂μ := by
        rw [hgint, sum_add_distrib, mul_add]
    _ < δ := by linarith

end Truncation

/-! ### The scaled increments of the two-sample remainder -/

section Incr

variable {𝒳 : Type*} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ} {a₀ c₀ : 𝒳 → ℝ}

/-- The scaled increment `n (Rₙ,ₘ(x, y) − Rₙ,ₘ(xⁱ, y))` for the first sample, `xⁱ` being `x`
with `xᵢ` replaced by its copy `x_{n+i}`. -/
noncomputable def remainderIncrX₂ (T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ) (a₀ c₀ : 𝒳 → ℝ)
    (n m i : ℕ) (x y : ℕ → 𝒳) : ℝ :=
  (n : ℝ) * (remainder₂ T a₀ c₀ n m x y -
    remainder₂ T a₀ c₀ n m (Function.update x i (x (n + i))) y)

/-- The scaled increment `m (Rₙ,ₘ(x, y) − Rₙ,ₘ(x, yʲ))` for the second sample, `yʲ` being `y`
with `yⱼ` replaced by its copy `y_{m+j}`. -/
noncomputable def remainderIncrY₂ (T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ) (a₀ c₀ : 𝒳 → ℝ)
    (n m j : ℕ) (x y : ℕ → 𝒳) : ℝ :=
  (m : ℝ) * (remainder₂ T a₀ c₀ n m x y -
    remainder₂ T a₀ c₀ n m x (Function.update y j (y (m + j))))

/-- The first sample's scaled remainder increment in terms of `T` and `a₀`. -/
theorem remainderIncrX₂_eq {n m i : ℕ} (hi : i < n) (x y : ℕ → 𝒳) :
    remainderIncrX₂ T a₀ c₀ n m i x y =
      (n : ℝ) * (T n m x y - T n m (Function.update x i (x (n + i))) y) -
        (a₀ (x i) - a₀ (x (n + i))) := by
  rw [remainderIncrX₂, remainder₂_eq_remainder_left, remainder₂_eq_remainder_left,
    sub_sub_sub_cancel_right]
  exact natCast_mul_remainder_sub_update (T := fun n x => T n m x y) a₀ hi x (x (n + i))

/-- The two-sample remainder with the roles of the samples exchanged. -/
theorem remainder₂_swap (n m : ℕ) (x y : ℕ → 𝒳) :
    remainder₂ (fun m n y x => T n m x y) c₀ a₀ m n y x = remainder₂ T a₀ c₀ n m x y := by
  simp only [remainder₂]
  ring

/-- The second sample's increment is the first sample's increment for the transposed
statistic `(m, n, y, x) ↦ T n m x y`, with `a₀` and `c₀` exchanged. -/
theorem remainderIncrY₂_eq_remainderIncrX₂_swap (n m j : ℕ) (x y : ℕ → 𝒳) :
    remainderIncrY₂ T a₀ c₀ n m j x y =
      remainderIncrX₂ (fun m n y x => T n m x y) c₀ a₀ m n j y x := by
  simp only [remainderIncrY₂, remainderIncrX₂, remainder₂_swap]

end Incr

/-! ### Theorem 3.3, second claim, under moment conditions -/

section MomentRemainder

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
  {a₀ c₀ : 𝒳 → ℝ}

/-- **Negligibility of the first sample's increments** (proof of Theorem 3.3, p. 943, with the
argument of Theorem 3.2, pp. 940–942): along sizes `(n_k, m_k)`, if the averaged `p`-th moments
(`p > 2`) of `n (Tₙ,ₘ(Xⁱ, Y) − Tₙ,ₘ(X, Y))₊` are eventually bounded, `E|a₀(X₀)|^p < ∞`, and the
scaled remainder increments converge to `0` in probability on average, then
`n⁻¹ ∑_{i<n} E (n (Rₙ,ₘ(X, Y) − Rₙ,ₘ(Xⁱ, Y)))²₊ → 0`. -/
theorem tendsto_avg_integral_sq_remainderIncrX₂ (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hTm : ∀ n m, Measurable fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j)))
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hmomi : ∀ᶠ k in l, ∀ i < n k, Integrable (fun ω => max ((n k : ℝ) *
      (T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ᶠ k in l, (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, max ((n k : ℝ) *
      (T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p ∂μ ≤ Cm)
    (hprob : ∀ ε > 0, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i ∈ range (n k),
      μ.real {ω | ε < remainderIncrX₂ T a₀ c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)}) l (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, max (remainderIncrX₂ T a₀ c₀
      (n k) (m k) i (fun j => X j ω) (fun j => Y j ω)) 0 ^ 2 ∂μ) l (𝓝 0) := by
  have hsX : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hsY : Measurable fun ω => fun j => Y j ω := measurable_pi_iff.2 hYm
  have hp0 : 0 ≤ p := by linarith
  set ca := ∫ ω, |a₀ (X 0 ω)| ^ p ∂μ with hca
  have hca0 : 0 ≤ ca := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hgam : Measurable fun y => |a₀ y| ^ p := (continuous_abs.measurable.comp ha₀m).pow_const p
  have hak : ∀ j, Integrable (fun ω => |a₀ (X j ω)| ^ p) μ ∧
      ∫ ω, |a₀ (X j ω)| ^ p ∂μ = ca := fun j =>
    ⟨((hXid j).comp hgam).symm.integrable_snd ha₀p, ((hXid j).comp hgam).integral_eq⟩
  set V : ι → ℕ → Ω → ℝ := fun k i ω => remainderIncrX₂ T a₀ c₀ (n k) (m k) i
    (fun j => X j ω) (fun j => Y j ω) with hV
  set Z : ι → ℕ → Ω → ℝ := fun k i ω => max (V k i ω) 0 with hZ
  set A : ι → ℕ → Ω → ℝ := fun k i ω => max ((n k : ℝ) *
    (T (n k) (m k) (fun j => X j ω) (fun j => Y j ω) -
      T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω))) 0
    with hA
  have hZ0 : ∀ k i ω, 0 ≤ Z k i ω := fun k i ω => le_max_right _ _
  have hA0 : ∀ k i ω, 0 ≤ A k i ω := fun k i ω => le_max_right _ _
  have hVm : ∀ k i, Measurable (V k i) := fun k i =>
    measurable_const.mul ((measurable_remainder₂_comp hTm hTd ha₀m hc₀m hsX hsY _ _).sub
      (measurable_remainder₂_comp hTm hTd ha₀m hc₀m
        ((measurable_update_copy (n k) i).comp hsX) hsY _ _))
  have hZm : ∀ k i, Measurable (Z k i) := fun k i => (hVm k i).max measurable_const
  have hZA : ∀ k, ∀ i < n k, ∀ ω, Z k i ω ≤ A k i ω + |a₀ (X i ω)| + |a₀ (X (n k + i) ω)| := by
    intro k i hi ω
    have he := remainderIncrX₂_eq (T := T) (a₀ := a₀) (c₀ := c₀) (m := m k) hi
      (fun j => X j ω) (fun j => Y j ω)
    refine max_le ?_ (by positivity)
    simp only [hV]
    rw [he]
    have h1 := le_max_left ((n k : ℝ) * (T (n k) (m k) (fun j => X j ω) (fun j => Y j ω) -
      T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω))) 0
    have h2 := neg_abs_le (a₀ (X i ω))
    have h3 := le_abs_self (a₀ (X (n k + i) ω))
    simp only [hA]
    linarith
  have hgm : ∀ k, Measurable fun t : ℝ => max ((n k : ℝ) * t) 0 ^ p := fun k =>
    ((measurable_const.mul measurable_id).max measurable_const).pow_const p
  have hAp : ∀ᶠ k in l, ∀ i < n k, Integrable (fun ω => A k i ω ^ p) μ ∧
      ∫ ω, A k i ω ^ p ∂μ = ∫ ω, max ((n k : ℝ) * (T (n k) (m k) (Function.update
        (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω) -
          T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p ∂μ := by
    filter_upwards [hmomi] with k hk i hi
    exact ⟨integrable_comp_sub_update_left_comm hXm hYm hXY hXid hYid (hTm (n k) (m k))
      (hTd (n k) (m k)) (hgm k) hi (hk i hi),
      integral_comp_sub_update_left_comm hXm hYm hXY hXid hYid (hTm (n k) (m k))
        (hTd (n k) (m k)) (hgm k) hi⟩
  have hZp : ∀ᶠ k in l, ∀ i < n k, Integrable (fun ω => Z k i ω ^ p) μ ∧
      ∫ ω, Z k i ω ^ p ∂μ ≤ 3 ^ p * (∫ ω, A k i ω ^ p ∂μ + 2 * ca) := by
    filter_upwards [hAp] with k hk i hi
    have hb : ∀ ω, Z k i ω ^ p ≤ 3 ^ p * (A k i ω ^ p + |a₀ (X i ω)| ^ p +
        |a₀ (X (n k + i) ω)| ^ p) := fun ω =>
      rpow_le_three_rpow_mul_add (hZ0 k i ω) (hA0 k i ω) (abs_nonneg _) (abs_nonneg _)
        (hZA k i hi ω) hp0
    have hi3 : Integrable (fun ω => 3 ^ p * (A k i ω ^ p + |a₀ (X i ω)| ^ p +
        |a₀ (X (n k + i) ω)| ^ p)) μ :=
      ((((hk i hi).1.add (hak i).1).add (hak (n k + i)).1)).const_mul _
    have hint : Integrable (fun ω => Z k i ω ^ p) μ :=
      hi3.mono' ((hZm k i).pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hZ0 k i ω) _)]
        exact hb ω)
    refine ⟨hint, (integral_mono hint hi3 hb).trans (le_of_eq ?_)⟩
    have i1 : Integrable (fun ω => A k i ω ^ p + |a₀ (X i ω)| ^ p) μ :=
      (hk i hi).1.add (hak i).1
    rw [integral_const_mul, integral_add i1 (hak (n k + i)).1,
      integral_add (hk i hi).1 (hak i).1, (hak i).2, (hak (n k + i)).2]
    ring
  have hC : ∀ᶠ k in l, (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, Z k i ω ^ p ∂μ ≤
      3 ^ p * (Cm + 2 * ca) := by
    filter_upwards [hZp, hAp, hmom] with k hk hkA hkm
    rcases Nat.eq_zero_or_pos (n k) with h0 | hpos
    · rw [h0] at hkm ⊢
      simp only [CharP.cast_eq_zero, inv_zero, range_zero, sum_empty, mul_zero] at hkm ⊢
      positivity
    have hn' : (0 : ℝ) < n k := by exact_mod_cast hpos
    have h1 : (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, A k i ω ^ p ∂μ ≤ Cm := by
      refine le_of_eq_of_le ?_ hkm
      congr 1
      exact sum_congr rfl fun i hi => (hkA i (mem_range.1 hi)).2
    calc (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, Z k i ω ^ p ∂μ
        ≤ (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), 3 ^ p * (∫ ω, A k i ω ^ p ∂μ + 2 * ca) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hk i (mem_range.1 hi)).2)
            (by positivity)
      _ = 3 ^ p * ((n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, A k i ω ^ p ∂μ + 2 * ca) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprobZ : ∀ ε > 0, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i ∈ range (n k),
      μ.real {ω | ε < Z k i ω}) l (𝓝 0) := by
    intro ε hε
    refine (hprob ε hε).congr fun k => ?_
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, hZ, hV, lt_max_iff, not_lt.2 hε.le, or_false]
  exact tendsto_avg_integral_sq_of_moment hZm hZ0 hp (hZp.mono fun k hk i hi => (hk i hi).1)
    hC hprobZ

/-- **Theorem 3.3** (p. 942), **second claim, under moment conditions**, abstract form: for
independent samples `X₀, X₁, …` i.i.d. and `Y₀, Y₁, …` i.i.d., along sizes `(n_k, m_k)`,
`nm/(n+m) Var Rₙ,ₘ → 0`. The hypotheses are square integrability of `Tₙ,ₘ`, moments of order
`p > 2` of `a₀(X₀)` and `c₀(Y₀)`, eventually bounded averaged `p`-th moments of the scaled
one-sided increments of `T` in each sample (`hmomX`, `hmomY`; for the transport cost from the
primal bound and moments of order `2p`, pp. 941–942), and the convergence in probability, on
average, of the scaled remainder increments of each sample (`hprobX`, `hprobY`; from the dual
sandwich and the stability (9), pp. 940–941). -/
theorem tendsto_mul_variance_remainder₂_of_moment (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hTm : ∀ n m, Measurable fun w : ℕ → 𝒳 => T n m w (fun j => w (n + j)))
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hc₀p : Integrable (fun ω => |c₀ (Y 0 ω)| ^ p) μ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hT2 : ∀ᶠ k in l, Integrable (fun ω => T (n k) (m k) (fun j => X j ω) (fun j => Y j ω) ^ 2) μ)
    (hmomXi : ∀ᶠ k in l, ∀ i < n k, Integrable (fun ω => max ((n k : ℝ) *
      (T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p) μ)
    {Cx : ℝ} (hmomX : ∀ᶠ k in l, (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), ∫ ω, max ((n k : ℝ) *
      (T (n k) (m k) (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p ∂μ ≤ Cx)
    (hmomYi : ∀ᶠ k in l, ∀ i < m k, Integrable (fun ω => max ((m k : ℝ) *
      (T (n k) (m k) (fun j => X j ω) (Function.update (fun j => Y j ω) i (Y (m k + i) ω)) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p) μ)
    {Cy : ℝ} (hmomY : ∀ᶠ k in l, (m k : ℝ)⁻¹ * ∑ i ∈ range (m k), ∫ ω, max ((m k : ℝ) *
      (T (n k) (m k) (fun j => X j ω) (Function.update (fun j => Y j ω) i (Y (m k + i) ω)) -
        T (n k) (m k) (fun j => X j ω) (fun j => Y j ω))) 0 ^ p ∂μ ≤ Cy)
    (hprobX : ∀ ε > 0, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i ∈ range (n k),
      μ.real {ω | ε < remainderIncrX₂ T a₀ c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)}) l (𝓝 0))
    (hprobY : ∀ ε > 0, Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i ∈ range (m k),
      μ.real {ω | ε < remainderIncrY₂ T a₀ c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)}) l (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ]) l
      (𝓝 0) := by
  have hsX : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hsY : Measurable fun ω => fun j => Y j ω := measurable_pi_iff.2 hYm
  -- the first sample
  have hX := tendsto_avg_integral_sq_remainderIncrX₂ hXm hYm hXY hXid hYid hTm hTd ha₀m hc₀m hp
    ha₀p hmomXi hmomX hprobX
  -- the second sample, by exchanging the roles of the samples
  set T' : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ := fun m n y x => T n m x y with hT'
  have hYX : iIndepFun (Sum.elim Y X) μ := by
    have e : Sum.elim Y X = fun i => Sum.elim X Y (Sum.swap i) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact hXY.precomp (Function.Involutive.injective (f := @Sum.swap ℕ ℕ) Sum.swap_swap)
  have hT'm : ∀ m n, Measurable fun w : ℕ → 𝒳 => T' m n w (fun j => w (m + j)) := fun m n =>
    measurable_comp_two_sample hTm hTd (x := fun w : ℕ → 𝒳 => fun j => w (m + j))
      (y := fun w => w) (measurable_pi_iff.2 fun j => measurable_pi_apply (m + j))
      measurable_id n m
  have hT'd : ∀ m n y y' x x', (∀ j < m, y j = y' j) → (∀ k < n, x k = x' k) →
      T' m n y x = T' m n y' x' := fun m n y y' x x' hy hx => hTd n m x x' y y' hx hy
  have hprobY' : ∀ ε > 0, Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i ∈ range (m k),
      μ.real {ω | ε < remainderIncrX₂ T' c₀ a₀ (m k) (n k) i (fun j => Y j ω)
        (fun j => X j ω)}) l (𝓝 0) := by
    intro ε hε
    simpa only [remainderIncrY₂_eq_remainderIncrX₂_swap] using hprobY ε hε
  have hY : Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i ∈ range (m k), ∫ ω, max (remainderIncrY₂ T a₀
      c₀ (n k) (m k) i (fun j => X j ω) (fun j => Y j ω)) 0 ^ 2 ∂μ) l (𝓝 0) := by
    simpa only [remainderIncrY₂_eq_remainderIncrX₂_swap] using
      tendsto_avg_integral_sq_remainderIncrX₂ (T := T') hYm hXm hYX hYid hXid hT'm hT'd
        hc₀m ha₀m hp hc₀p hmomYi hmomY hprobY'
  -- the Efron–Stein bound
  have hup := hX.add hY
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => mul_nonneg (by positivity) (variance_nonneg _ _)) ?_
  filter_upwards [hT2] with k hk2
  have ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (ha₀m.comp (hXm 0)).aestronglyMeasurable).2
      (integrable_sq_of_integrable_abs_rpow (ha₀m.comp (hXm 0)).aestronglyMeasurable hp.le ha₀p)
  have hc₀2 : MemLp (fun ω => c₀ (Y 0 ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (hc₀m.comp (hYm 0)).aestronglyMeasurable).2
      (integrable_sq_of_integrable_abs_rpow (hc₀m.comp (hYm 0)).aestronglyMeasurable hp.le hc₀p)
  have hTL : MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun j => Y j ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_comp_two_sample hTm hTd hsX hsY (n k)
      (m k)).aestronglyMeasurable).2 hk2
  have hRL : MemLp (fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
      (fun j => Y j ω)) 2 μ :=
    (hTL.sub ((memLp_finsetSum _ fun j _ =>
      memLp_two_comp_of_identDistrib hXid ha₀m ha₀2 j).const_mul _)).sub
      ((memLp_finsetSum _ fun j _ => memLp_two_comp_of_identDistrib hYid hc₀m hc₀2 j).const_mul _)
  have hES := variance_remainder₂_le_sum_posPart hXm hYm hXY hXid hYid hTm hTd ha₀m hc₀m (n k)
    (m k) hRL.integrable_sq
  set s := (n k : ℝ) * m k / (n k + m k) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsn : s * ((n k : ℝ)⁻¹) ^ 2 ≤ (n k : ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos (n k) with h0 | hpos
    · simp [h0]
    · have hn' : (0 : ℝ) < n k := by exact_mod_cast hpos
      have : s ≤ n k := by
        rw [hs, div_le_iff₀ (by positivity)]
        nlinarith [(m k).cast_nonneg (α := ℝ)]
      calc s * ((n k : ℝ)⁻¹) ^ 2 ≤ (n k : ℝ) * ((n k : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (n k : ℝ)⁻¹ := by field_simp
  have hsm : s * ((m k : ℝ)⁻¹) ^ 2 ≤ (m k : ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos (m k) with h0 | hpos
    · simp [h0]
    · have hm' : (0 : ℝ) < m k := by exact_mod_cast hpos
      have : s ≤ m k := by
        rw [hs, div_le_iff₀ (by positivity)]
        nlinarith [(n k).cast_nonneg (α := ℝ)]
      calc s * ((m k : ℝ)⁻¹) ^ 2 ≤ (m k : ℝ) * ((m k : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m k : ℝ)⁻¹ := by field_simp
  have eX : ∀ i ∈ range (n k), ∫ ω, max (remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
      (fun j => Y j ω) - remainder₂ T a₀ c₀ (n k) (m k)
        (Function.update (fun j => X j ω) i (X (n k + i) ω)) (fun j => Y j ω)) 0 ^ 2 ∂μ =
      ((n k : ℝ)⁻¹) ^ 2 * ∫ ω, max (remainderIncrX₂ T a₀ c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)) 0 ^ 2 ∂μ := by
    intro i _
    rcases Nat.eq_zero_or_pos (n k) with h0 | hpos
    · simp [h0] at *
    have hn' : (n k : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [remainderIncrX₂]
    rw [← max_mul_sq_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← mul_assoc,
      inv_mul_cancel₀ hn', one_mul]
  have eY : ∀ i ∈ range (m k), ∫ ω, max (remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
      (fun j => Y j ω) - remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
        (Function.update (fun j => Y j ω) i (Y (m k + i) ω))) 0 ^ 2 ∂μ =
      ((m k : ℝ)⁻¹) ^ 2 * ∫ ω, max (remainderIncrY₂ T a₀ c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)) 0 ^ 2 ∂μ := by
    intro i _
    rcases Nat.eq_zero_or_pos (m k) with h0 | hpos
    · simp [h0] at *
    have hm' : (m k : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [remainderIncrY₂]
    rw [← max_mul_sq_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← mul_assoc,
      inv_mul_cancel₀ hm', one_mul]
  rw [sum_congr rfl eX, sum_congr rfl eY, ← mul_sum, ← mul_sum] at hES
  have hSX : 0 ≤ ∑ i ∈ range (n k), ∫ ω, max (remainderIncrX₂ T a₀ c₀ (n k) (m k) i
      (fun j => X j ω) (fun j => Y j ω)) 0 ^ 2 ∂μ :=
    sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hSY : 0 ≤ ∑ i ∈ range (m k), ∫ ω, max (remainderIncrY₂ T a₀ c₀ (n k) (m k) i
      (fun j => X j ω) (fun j => Y j ω)) 0 ^ 2 ∂μ :=
    sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  calc s * Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ]
      ≤ s * (((n k : ℝ)⁻¹) ^ 2 * _ + ((m k : ℝ)⁻¹) ^ 2 * _) :=
        mul_le_mul_of_nonneg_left hES hs0
    _ = (s * ((n k : ℝ)⁻¹) ^ 2) * _ + (s * ((m k : ℝ)⁻¹) ^ 2) * _ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsn hSX) (mul_le_mul_of_nonneg_right hsm hSY)

end MomentRemainder

/-! ### Theorem 4.1, second part, for square-integrable statistics -/

section Linearization

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ}
  {a₀ c₀ : 𝒳 → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The remainder is square integrable when `T`, `a₀(X₀)` and `c₀(Y₀)` are. -/
theorem memLp_remainder₂_of_memLp (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (ha₀m : Measurable a₀) (hc₀m : Measurable c₀)
    {n m : ℕ} (hTL : MemLp (fun ω => T n m (fun j => X j ω) (fun j => Y j ω)) 2 μ)
    (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ) (hc₀2 : MemLp (fun ω => c₀ (Y 0 ω)) 2 μ) :
    MemLp (fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun j => Y j ω)) 2 μ :=
  (hTL.sub ((memLp_finsetSum _ fun j _ =>
    memLp_two_comp_of_identDistrib hXid ha₀m ha₀2 j).const_mul _)).sub
    ((memLp_finsetSum _ fun j _ => memLp_two_comp_of_identDistrib hYid hc₀m hc₀2 j).const_mul _)

omit [IsProbabilityMeasure μ] in
/-- The expectation of the remainder: `E T − E a₀(X₀) − E c₀(Y₀)`. -/
theorem integral_remainder₂_of_integrable (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (ha₀m : Measurable a₀) (hc₀m : Measurable c₀)
    {n m : ℕ} (hTi : Integrable (fun ω => T n m (fun j => X j ω) (fun j => Y j ω)) μ)
    (ha₀1 : Integrable (fun ω => a₀ (X 0 ω)) μ) (hc₀1 : Integrable (fun ω => c₀ (Y 0 ω)) μ) :
    ∫ ω, remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun l => Y l ω) ∂μ =
      ∫ ω, T n m (fun j => X j ω) (fun l => Y l ω) ∂μ -
        (n : ℝ)⁻¹ * (n * ∫ ω, a₀ (X 0 ω) ∂μ) - (m : ℝ)⁻¹ * (m * ∫ ω, c₀ (Y 0 ω) ∂μ) := by
  have hai : ∀ j, Integrable (fun ω => a₀ (X j ω)) μ := fun j =>
    ((hXid j).comp ha₀m).symm.integrable_snd ha₀1
  have hci : ∀ k, Integrable (fun ω => c₀ (Y k ω)) μ := fun k =>
    ((hYid k).comp hc₀m).symm.integrable_snd hc₀1
  have hA : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (X j ω)) μ :=
    (integrable_finsetSum _ fun j _ => hai j).const_mul _
  have hB : Integrable (fun ω => (m : ℝ)⁻¹ * ∑ k ∈ range m, c₀ (Y k ω)) μ :=
    (integrable_finsetSum _ fun k _ => hci k).const_mul _
  simp only [remainder₂]
  rw [integral_sub (f := fun ω => T n m (fun j => X j ω) (fun l => Y l ω) -
      (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (X j ω)) (hTi.sub hA) hB,
    integral_sub hTi hA, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hai j, integral_finsetSum _ fun k _ => hci k]
  have ha : ∀ j, ∫ ω, a₀ (X j ω) ∂μ = ∫ ω, a₀ (X 0 ω) ∂μ := fun j =>
    ((hXid j).comp ha₀m).integral_eq
  have hc : ∀ k, ∫ ω, c₀ (Y k ω) ∂μ = ∫ ω, c₀ (Y 0 ω) ∂μ := fun k =>
    ((hYid k).comp hc₀m).integral_eq
  simp only [ha, hc, sum_const, card_range, nsmul_eq_mul]

/-- **The two-sample `L²` linearization** for square-integrable statistics: along
`n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`, if `nm/(n+m) Var Rₙ,ₘ → 0` (`hR`), then
`E[√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) − (√(1−ρ) Uₙ + √ρ Vₘ)]² → 0`, where `Uₙ` and `Vₘ` are the
normalized sums of `a₀(Xⱼ)` and `c₀(Yₗ)`. -/
theorem tendsto_integral_sq_linearization₂_of_remainder
    (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ)
    (hc₀2 : MemLp (fun ω => c₀ (Y 0 ω)) 2 μ) {n m : ℕ → ℕ}
    (hTL : ∀ k, MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun j => Y j ω)) 2 μ)
    {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hR : Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ) -
      (Real.sqrt (1 - ρ) * normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k) ω +
        Real.sqrt ρ * normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k) ω)) ^ 2 ∂μ) atTop
      (𝓝 0) := by
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hXid ha₀m ha₀2
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hYid hc₀m hc₀2
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  have hρ' : Tendsto (fun k => (m k : ℝ) / (n k + m k)) atTop (𝓝 (1 - ρ)) := by
    refine (tendsto_const_nhds.sub hρ).congr' ?_
    filter_upwards [hpos] with k ⟨hnk, _⟩
    have : (0 : ℝ) < n k + m k := by positivity
    field_simp
    ring
  have hγ : Tendsto (fun k => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((n k : ℝ))⁻¹ *
      Real.sqrt (n k)) atTop (𝓝 (Real.sqrt (1 - ρ))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρ').congr' ?_
    filter_upwards [hpos] with k ⟨hnk, hmk⟩
    exact (sqrt_mul_div_add_mul_inv_mul_sqrt (by exact_mod_cast hnk)
      (by exact_mod_cast hmk)).symm
  have hδ : Tendsto (fun k => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((m k : ℝ))⁻¹ *
      Real.sqrt (m k)) atTop (𝓝 (Real.sqrt ρ)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρ).congr' ?_
    filter_upwards [hpos] with k ⟨hnk, hmk⟩
    have h := sqrt_mul_div_add_mul_inv_mul_sqrt (n := (m k : ℝ)) (m := (n k : ℝ))
      (by exact_mod_cast hmk) (by exact_mod_cast hnk)
    rw [mul_comm (m k : ℝ), add_comm (m k : ℝ)] at h
    exact h.symm
  have hup : Tendsto (fun k => 3 * ((n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ] +
      (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((n k : ℝ))⁻¹ * Real.sqrt (n k) -
        Real.sqrt (1 - ρ)) ^ 2 * Var[fun ω => a₀ (X 0 ω); μ] +
      (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((m k : ℝ))⁻¹ * Real.sqrt (m k) -
        Real.sqrt ρ) ^ 2 * Var[fun ω => c₀ (Y 0 ω); μ])) atTop (𝓝 0) := by
    have h1 := ((hγ.sub_const (Real.sqrt (1 - ρ))).pow 2).mul_const
      (Var[fun ω => a₀ (X 0 ω); μ])
    have h2 := ((hδ.sub_const (Real.sqrt ρ)).pow 2).mul_const (Var[fun ω => c₀ (Y 0 ω); μ])
    simpa using ((hR.add h1).add h2).const_mul 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [hpos] with k ⟨hnk, hmk⟩
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hnk
  have hm' : (0 : ℝ) < m k := by exact_mod_cast hmk
  have hRL : MemLp (fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
      (fun l => Y l ω)) 2 μ :=
    memLp_remainder₂_of_memLp hXid hYid ha₀m hc₀m (hTL k) ha₀2 hc₀2
  set s := (n k : ℝ) * m k / (n k + m k) with hs
  set R := fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω) with hRdef
  set U := normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k) with hUdef
  set V := normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k) with hVdef
  set γ := Real.sqrt s * ((n k : ℝ))⁻¹ * Real.sqrt (n k) - Real.sqrt (1 - ρ) with hγdef
  set δ := Real.sqrt s * ((m k : ℝ))⁻¹ * Real.sqrt (m k) - Real.sqrt ρ with hδdef
  have hA1 : MemLp (fun ω => Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) 2 μ :=
    (hRL.sub (memLp_const _)).const_mul _
  have hUL : MemLp U 2 μ := memLp_normalizedSum hξ2 _
  have hVL : MemLp V 2 μ := memLp_normalizedSum hη2 _
  have hpt : ∀ ω, (Real.sqrt s * (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ) -
      (Real.sqrt (1 - ρ) * U ω + Real.sqrt ρ * V ω)) =
      Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) + γ * U ω + δ * V ω := by
    intro ω
    simp only [hRdef, hUdef, hVdef, hγdef, hδdef, normalizedSumCentered]
    rw [integral_remainder₂_of_integrable hXid hYid ha₀m hc₀m ((hTL k).integrable one_le_two)
      (ha₀2.integrable one_le_two) (hc₀2.integrable one_le_two)]
    exact sqrt_mul_sub_linear_eq hn' hm'
  simp_rw [hpt]
  have hsq : ∀ ω, (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) + γ * U ω + δ * V ω) ^ 2 ≤
      3 * ((Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) ^ 2 + γ ^ 2 * U ω ^ 2 +
        δ ^ 2 * V ω ^ 2) := fun ω => by
    nlinarith [sq_nonneg (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) - γ * U ω),
      sq_nonneg (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) - δ * V ω), sq_nonneg (γ * U ω - δ * V ω)]
  have hi1 := hA1.integrable_sq
  have hi2 := (hUL.integrable_sq).const_mul (γ ^ 2)
  have hi3 := (hVL.integrable_sq).const_mul (δ ^ 2)
  refine (integral_mono ((((hA1.add (hUL.const_mul γ)).add (hVL.const_mul δ))).integrable_sq)
    (((hi1.add hi2).add hi3).const_mul 3) hsq).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add' (hi1.add hi2) hi3, integral_add' hi1 hi2]
  simp only [integral_const_mul]
  have hU2 : ∫ ω, U ω ^ 2 ∂μ = Var[fun ω => a₀ (X 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hnk
  have hV2 : ∫ ω, V ω ^ 2 ∂μ = Var[fun ω => c₀ (Y 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hη2 0) hηind hηid hmk
  have hA2 : ∫ ω, (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) ^ 2 ∂μ = s * Var[R; μ] := by
    rw [variance_eq_integral hRL.aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    congr 1
    funext ω
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hU2, hV2, hA2]

/-- **Theorem 4.1** (p. 944), third display, for square-integrable statistics: along
`n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`, if `nm/(n+m) Var Rₙ,ₘ → 0`, then
`nm/(n+m) Var Tₙ,ₘ → (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀)`. -/
theorem tendsto_mul_variance₂_of_remainder (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ)
    (hc₀2 : MemLp (fun ω => c₀ (Y 0 ω)) 2 μ) {n m : ℕ → ℕ}
    (hTL : ∀ k, MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun j => Y j ω)) 2 μ)
    {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hR : Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ]) atTop
      (𝓝 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] + ρ * Var[fun ω => c₀ (Y 0 ω); μ])) := by
  have hlin := tendsto_integral_sq_linearization₂_of_remainder hXY hXid hYid ha₀m hc₀m
    ha₀2 hc₀2 hTL hn hm hρ hR
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun k => by positivity
  have hρ1 : ρ ≤ 1 := le_of_tendsto' hρ fun k =>
    div_le_one_of_le₀ (by linarith [(m k).cast_nonneg (α := ℝ)]) (by positivity)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hXid ha₀m ha₀2
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hYid hc₀m hc₀2
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  let U : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k)
  let V : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k)
  let S : ℕ → Ω → ℝ := fun k ω => Real.sqrt (1 - ρ) * U k ω + Real.sqrt ρ * V k ω
  let W : ℕ → Ω → ℝ := fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
    (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
      ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)
  have hUL : ∀ k, MemLp (U k) 2 μ := fun k => memLp_normalizedSum hξ2 _
  have hVL : ∀ k, MemLp (V k) 2 μ := fun k => memLp_normalizedSum hη2 _
  have hSL : ∀ k, MemLp (S k) 2 μ := fun k =>
    ((hUL k).const_mul _).add ((hVL k).const_mul _)
  have hWL : ∀ k, MemLp (W k) 2 μ := fun k => ((hTL k).sub (memLp_const _)).const_mul _
  have hvar : ∀ k, (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ] =
      ∫ ω, (S k ω + (W k ω - S k ω)) ^ 2 ∂μ := by
    intro k
    rw [variance_eq_integral (hTL k).aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [W, add_sub_cancel]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hvar]
  refine tendsto_integral_sq_add (fun k => (hSL k).integrable_sq)
    (fun k => ((hWL k).sub (hSL k)).integrable_sq)
    (fun k => ((hSL k).add ((hWL k).sub (hSL k))).integrable_sq) ?_ hlin
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hpos] with k ⟨hnk, hmk⟩
  have hUV : Integrable (fun ω => U k ω * V k ω) μ := by
    refine (((((hUL k).add (hVL k)).integrable_sq.sub (hUL k).integrable_sq).sub
      (hVL k).integrable_sq).div_const 2).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hE0 : ∫ ω, U k ω * V k ω ∂μ = 0 := by
    rw [(indepFun_normalizedSum hXm hYm hXY ha₀m hc₀m (n k) (m k)).integral_fun_mul_eq_mul_integral
      (hUL k).aestronglyMeasurable (hVL k).aestronglyMeasurable]
    rw [integral_normalizedSum (fun j => (hξ2 j).integrable one_le_two)
      (fun j => (hξid j).integral_eq)]
    simp
  have he : (fun ω => S k ω ^ 2) = fun ω => (1 - ρ) * U k ω ^ 2 + ρ * V k ω ^ 2 +
      2 * (Real.sqrt (1 - ρ) * Real.sqrt ρ) * (U k ω * V k ω) := by
    funext ω
    simp only [S]
    have h1 := Real.sq_sqrt (sub_nonneg.2 hρ1)
    have h2 := Real.sq_sqrt hρ0
    linear_combination U k ω ^ 2 * h1 + V k ω ^ 2 * h2
  have hU2 : ∫ ω, U k ω ^ 2 ∂μ = Var[fun ω => a₀ (X 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hnk
  have hV2 : ∫ ω, V k ω ^ 2 ∂μ = Var[fun ω => c₀ (Y 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hη2 0) hηind hηid hmk
  rw [he, integral_add (f := fun ω => (1 - ρ) * U k ω ^ 2 + ρ * V k ω ^ 2)
      (g := fun ω => 2 * (Real.sqrt (1 - ρ) * Real.sqrt ρ) * (U k ω * V k ω))
      (((hUL k).integrable_sq.const_mul _).add ((hVL k).integrable_sq.const_mul _))
      (hUV.const_mul _),
    integral_add (f := fun ω => (1 - ρ) * U k ω ^ 2) (g := fun ω => ρ * V k ω ^ 2)
      ((hUL k).integrable_sq.const_mul _) ((hVL k).integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hE0, hU2, hV2]
  ring

/-- **Theorem 4.1** (p. 944), fourth display, for square-integrable statistics: along
`n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`, if `nm/(n+m) Var Rₙ,ₘ → 0`, then
`√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) ⇝ N(0, (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀))`. -/
theorem tendstoInDistribution_two_sample_of_remainder (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ)
    (hc₀2 : MemLp (fun ω => c₀ (Y 0 ω)) 2 μ) {n m : ℕ → ℕ}
    (hTL : ∀ k, MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun j => Y j ω)) 2 μ)
    {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hR : Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] +
      ρ * Var[fun ω => c₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)) atTop Z (fun _ => μ) P' := by
  have hlin := tendsto_integral_sq_linearization₂_of_remainder hXY hXid hYid ha₀m hc₀m
    ha₀2 hc₀2 hTL hn hm hρ hR
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun k => by positivity
  have hρ1 : ρ ≤ 1 := le_of_tendsto' hρ fun k =>
    div_le_one_of_le₀ (by linarith [(m k).cast_nonneg (α := ℝ)]) (by positivity)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hXid ha₀m ha₀2
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ :=
    memLp_two_comp_of_identDistrib hYid hc₀m hc₀2
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  set α := Real.sqrt (1 - ρ) with hαdef
  set β := Real.sqrt ρ with hβdef
  set σ2 := Var[fun ω => a₀ (X 0 ω); μ] with hσ2
  set τ2 := Var[fun ω => c₀ (Y 0 ω); μ] with hτ2
  let U : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k)
  let V : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k)
  let S : ℕ → Ω → ℝ := fun k ω => α * U k ω + β * V k ω
  let W : ℕ → Ω → ℝ := fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
    (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
      ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)
  have hUL : ∀ k, MemLp (U k) 2 μ := fun k => memLp_normalizedSum hξ2 _
  have hVL : ∀ k, MemLp (V k) 2 μ := fun k => memLp_normalizedSum hη2 _
  have hSL : ∀ k, MemLp (S k) 2 μ := fun k =>
    ((hUL k).const_mul _).add ((hVL k).const_mul _)
  have hWL : ∀ k, MemLp (W k) 2 μ := fun k => ((hTL k).sub (memLp_const _)).const_mul _
  have hcf : ∀ k t, charFun (μ.map (S k)) t =
      charFun (μ.map (U k)) (α * t) * charFun (μ.map (V k)) (β * t) := by
    intro k t
    have hind := (indepFun_normalizedSum hXm hYm hXY ha₀m hc₀m (n k) (m k)).comp
      (measurable_const_mul α) (measurable_const_mul β)
    have h := IndepFun.charFun_map_fun_add_eq_mul
      ((hUL k).aestronglyMeasurable.aemeasurable.const_mul α)
      ((hVL k).aestronglyMeasurable.aemeasurable.const_mul β) hind
    simp only [S]
    rw [h, Pi.mul_apply, charFun_map_mul_comp (hUL k).aestronglyMeasurable.aemeasurable,
      charFun_map_mul_comp (hVL k).aestronglyMeasurable.aemeasurable]
  have hσ0 : 0 ≤ σ2 := variance_nonneg _ _
  have hτ0 : 0 ≤ τ2 := variance_nonneg _ _
  have hv0 : 0 ≤ (1 - ρ) * σ2 + ρ * τ2 := by
    have : 0 ≤ 1 - ρ := sub_nonneg.2 hρ1
    positivity
  have hconv : TendstoInDistribution S atTop Z (fun _ => μ) P' := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun k => (hSL k).aestronglyMeasurable.aemeasurable) hZ.aemeasurable fun t => ?_
    have h1 := (tendsto_charFun_normalizedSum (hξ2 0) hξind hξid (α * t)).comp hn
    have h2 := (tendsto_charFun_normalizedSum (hη2 0) hηind hηid (β * t)).comp hm
    have hlim : charFun (gaussianReal 0 σ2.toNNReal) (α * t) *
        charFun (gaussianReal 0 τ2.toNNReal) (β * t) = charFun (P'.map Z) t := by
      rw [hZ.map_eq, charFun_gaussianReal_zero _ hσ0, charFun_gaussianReal_zero _ hτ0,
        charFun_gaussianReal_zero _ hv0, ← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      rw [mul_pow, mul_pow, hαdef, hβdef, Real.sq_sqrt (sub_nonneg.2 hρ1), Real.sq_sqrt hρ0]
      ring
    rw [← hlim]
    exact (h1.mul h2).congr fun k => (hcf k t).symm
  refine tendstoInDistribution_of_tendstoInMeasure_sub W Z hconv ?_
    fun k => (hWL k).aestronglyMeasurable.aemeasurable
  refine tendstoInMeasure_zero_of_integral_sq (fun k => ((hWL k).sub (hSL k)).integrable_sq) ?_
  exact hlin

end Linearization

end EmpiricalProcess.DelBarrioLoubes
