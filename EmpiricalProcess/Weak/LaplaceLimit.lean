/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.DeterminingClassesTransforms

/-!
# The limit constructed from a limiting Laplace transform: Example 1.3.5 (B)

van der Vaart and Wellner (2023), Example 1.3.5 (B) (p. 19): if `D = [0, ∞)ᵏ` and
`E e^{⟨t, Xₙ⟩} → ψ(t)` for every `t ≤ 0`, for a function `ψ : (−∞, 0]ᵏ → [0, ∞)` with
`ψ(t) → 1` as `t ↑ 0`, then there is a probability measure `L` on `[0, ∞)ᵏ` with
`ψ(t) = ∫ e^{⟨t, x⟩} dL(x)` for every `t ≤ 0`, and `Xₙ ⇝ L`.

The library already has (B) when the limit function is the Laplace transform of a given `L`
(`tendsto_of_tendsto_integral_expNegPos`, `Weak.DeterminingClasses`). Here the limit `L` is
constructed from `ψ`.

## Main declarations

* `expNegAbsPos t`: the bounded continuous function `x ↦ exp(−Σᵢ |tᵢ| max(xᵢ, 0))`, equal to
  `exp(Σᵢ tᵢ xᵢ)` on `[0, ∞)ᵏ` when `t ≤ 0`.
* `isTightMeasureSet_of_tendsto_integral_exp_sum`: tightness from convergence of the Laplace
  transforms along the coordinate axes to limits tending to `1` (Markov's inequality applied to
  `1 − e^{−s xⱼ}`).
* `exists_tendsto_of_tendsto_integral_exp_sum`: **Example 1.3.5 (B)** with the construction of
  the limit.

## Deviations

* The measures live on `ℝᵏ = EuclideanSpace ℝ ι` and are concentrated on `[0, ∞)ᵏ` (the
  library's convention in `Weak.DeterminingClasses`); the maps `Xₙ` are represented by their
  laws `νₙ`.
* The continuity hypothesis on `ψ` is needed only along the coordinate axes:
  `ψ(−s eⱼ) → 1` as `s ↓ 0` for every `j`, which is implied by the book's `ψ(t) → 1` as
  `t ↑ 0`. The values `ψ(t) ≥ 0` are a consequence, not a hypothesis.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal

variable {ι : Type*} [Fintype ι]

/-- The bounded continuous function `x ↦ exp(−Σᵢ |tᵢ| max(xᵢ, 0))`. For `t ≤ 0` it equals the
Laplace kernel `x ↦ exp(Σᵢ tᵢ xᵢ)` on `[0, ∞)ᵏ` (`expNegAbsPos_eq_of_mem`). -/
noncomputable def expNegAbsPos (t : ι → ℝ) : EuclideanSpace ℝ ι →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.exp (-∑ i, |t i| * max (x i) 0), by fun_prop⟩ 1 fun x y => by
      have h1 : ∀ z : EuclideanSpace ℝ ι, 0 < Real.exp (-∑ i, |t i| * max (z i) 0) ∧
          Real.exp (-∑ i, |t i| * max (z i) 0) ≤ 1 := fun z =>
        ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ =>
          mul_nonneg (abs_nonneg _) (le_max_right _ _)))⟩
      obtain ⟨hx0, hx1⟩ := h1 x
      obtain ⟨hy0, hy1⟩ := h1 y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith

theorem expNegAbsPos_apply (t : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    expNegAbsPos t x = Real.exp (-∑ i, |t i| * max (x i) 0) := rfl

theorem expNegAbsPos_eq_of_mem {t : ι → ℝ} (ht : ∀ i, t i ≤ 0) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ nonnegOrthant) : expNegAbsPos t x = Real.exp (∑ i, t i * x i) := by
  rw [expNegAbsPos_apply, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonpos (ht i), max_eq_left (hx i)]
  ring

theorem expNegAbsPos_neg_natCast (m : ι → ℕ) :
    expNegAbsPos (fun i => -(m i : ℝ)) = expNegPos m := by
  ext x
  rw [expNegAbsPos_apply, expNegPos_apply]
  simp

/-- For a measure concentrated on `[0, ∞)ᵏ` and `t ≤ 0`, the Laplace transform at `t` is the
integral of `expNegAbsPos t`. -/
theorem integral_exp_sum_eq_integral_expNegAbsPos {ρ : Measure (EuclideanSpace ℝ ι)}
    (hρ : ρ nonnegOrthantᶜ = 0) {t : ι → ℝ} (ht : ∀ i, t i ≤ 0) :
    ∫ x, Real.exp (∑ i, t i * x i) ∂ρ = ∫ x, expNegAbsPos t x ∂ρ :=
  integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hρ).mono fun x hx =>
    (expNegAbsPos_eq_of_mem ht (by simpa using hx)).symm)

variable [DecidableEq ι]

/-- The point `−s eⱼ` of `(−∞, 0]ᵏ`. -/
noncomputable def negAxis (j : ι) (s : ℝ) : ι → ℝ := fun i => if i = j then -s else 0

/-- **Tightness from Laplace transforms along the axes** (the first step of Example 1.3.5 (B),
p. 19): if the `νₙ` are probability measures on `[0, ∞)ᵏ` and, for every coordinate `j` and
every `s > 0`, the Laplace transforms `∫ e^{−s xⱼ} dνₙ` converge to a limit `ψⱼ(s)` with
`ψⱼ(s) → 1` as `s ↓ 0`, then `{νₙ}` is tight. -/
theorem isTightMeasureSet_of_tendsto_integral_exp_sum {ν : ℕ → Measure (EuclideanSpace ℝ ι)}
    [∀ n, IsProbabilityMeasure (ν n)] (hν : ∀ n, ν n nonnegOrthantᶜ = 0) {ψ : ι → ℝ → ℝ}
    (h : ∀ j, ∀ s : ℝ, 0 < s → Tendsto (fun n => ∫ x, Real.exp (∑ i, negAxis j s i * x i) ∂ν n)
      atTop (𝓝 (ψ j s)))
    (hψ : ∀ j, Tendsto (ψ j) (𝓝[>] 0) (𝓝 1)) :
    IsTightMeasureSet (range ν) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with h' | h'
    · exact ⟨1, one_pos, h' ▸ le_top⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h', (ENNReal.ofReal_toReal h').le⟩
  set k : ℕ := Fintype.card ι
  set η : ℝ := δ / (4 * (k + 1)) with hηdef
  have hη : 0 < η := by positivity
  -- a common `s > 0` with `1 − ψⱼ(s) < η` for all `j`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (∀ j, 1 - ψ j s < η) ∧ 0 < s := by
    have h1 := (Filter.eventually_all (ι := ι)).2 fun j =>
      (hψ j).eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith)
        (show (1 : ℝ) < 1 + η by linarith))
    obtain ⟨s, hs1, hs2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨s, fun j => by linarith [(hs1 j).1], hs2⟩
  have hs0 : 0 < s := hs.2
  set M : ℝ := 1 / s with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hsM : s * M = 1 := by rw [hMdef]; field_simp
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  -- Markov's inequality for `1 − e^{−s max(xⱼ, 0)}`
  have hmarkov : ∀ (ρ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ] (j : ι),
      ρ {x | M < x j} ≤ ENNReal.ofReal (2 * (1 - ∫ x, expNegAbsPos (negAxis j s) x ∂ρ)) := by
    intro ρ _ j
    set g : EuclideanSpace ℝ ι → ℝ := fun x => 1 - expNegAbsPos (negAxis j s) x with hg
    have hgapp : ∀ x, g x = 1 - Real.exp (-(s * max (x j) 0)) := fun x => by
      show 1 - expNegAbsPos (negAxis j s) x = _
      rw [expNegAbsPos_apply]
      congr 3
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [negAxis, hij]) (by simp)]
      simp [negAxis, abs_of_pos hs0]
    have hg0 : ∀ x, 0 ≤ g x := fun x => by
      rw [hgapp]
      have : Real.exp (-(s * max (x j) 0)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs0.le (le_max_right _ _)))
      linarith
    have hgi : Integrable g ρ :=
      (integrable_const (μ := ρ) (1 : ℝ)).sub ((expNegAbsPos (negAxis j s)).integrable (μ := ρ))
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg0) hgi (1 / 2)
    have hsub : {x : EuclideanSpace ℝ ι | M < x j} ⊆ {x | 1 / 2 ≤ g x} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      rw [hgapp]
      have hx' : 1 ≤ s * max (x j) 0 := by
        rw [← hsM]; exact mul_le_mul_of_nonneg_left (hx.le.trans (le_max_left _ _)) hs0.le
      have : Real.exp (-(s * max (x j) 0)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      linarith
    have h2 : ρ.real {x | M < x j} ≤ ρ.real {x | 1 / 2 ≤ g x} := measureReal_mono hsub
    have h3 : ∫ x, g x ∂ρ = 1 - ∫ x, expNegAbsPos (negAxis j s) x ∂ρ := by
      rw [hg, integral_sub (integrable_const (μ := ρ) (1 : ℝ))
        ((expNegAbsPos (negAxis j s)).integrable (μ := ρ))]
      simp
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set R : ℝ := (k + 1) * M
  have hsub : ∀ r, R ≤ r → {x : EuclideanSpace ℝ ι | r < ‖x‖} ⊆
      nonnegOrthantᶜ ∪ ⋃ j, {x | M < x j} := by
    intro r hr x hx
    by_contra hno
    simp only [mem_union, mem_compl_iff, not_not, mem_iUnion, not_or, not_exists, mem_ofPred_eq,
      not_lt] at hno
    obtain ⟨hxO, hxM⟩ := hno
    have hnorm : ‖x‖ ≤ R := by
      calc ‖x‖ ≤ ∑ i, |x i| := norm_le_sum_abs_coord x
        _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => by
            rw [abs_of_nonneg (hxO i)]; exact hxM i
        _ = k * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ R := by nlinarith
    exact absurd hx (not_lt.2 (hnorm.trans hr))
  have hlimj : ∀ j, Tendsto (fun n => ∫ x, expNegAbsPos (negAxis j s) x ∂ν n) atTop
      (𝓝 (ψ j s)) := fun j => by
    refine (h j s hs0).congr fun n => integral_exp_sum_eq_integral_expNegAbsPos (hν n) ?_
    intro i
    by_cases hij : i = j <;> simp [negAxis, hij, hs0.le]
  set G : ℕ → ENNReal :=
    fun n => ENNReal.ofReal (∑ j, 2 * (1 - ∫ x, expNegAbsPos (negAxis j s) x ∂ν n))
  have hG : Tendsto G atTop (𝓝 (ENNReal.ofReal (∑ j, 2 * (1 - ψ j s)))) :=
    ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun j _ =>
      ((tendsto_const_nhds.sub (hlimj j)).const_mul 2))
  have hlim : ENNReal.ofReal (∑ j, 2 * (1 - ψ j s)) ≤ ε' := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδε
    calc ∑ j, 2 * (1 - ψ j s) ≤ ∑ _j : ι, 2 * η :=
          Finset.sum_le_sum fun j _ => by linarith [hs.1 j]
      _ = k * (2 * η) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ δ := by
          rw [hηdef]
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          rw [show (k : ℝ) * (2 * (δ / (4 * (k + 1)))) = δ * (k / (2 * (k + 1))) by
            field_simp; ring]
          refine mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  filter_upwards [eventually_ge_atTop R] with r hr
  calc limsup (fun n => ν n {x | r < ‖x‖}) atTop ≤ limsup G atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        calc ν n {x | r < ‖x‖} ≤ ν n nonnegOrthantᶜ + ν n (⋃ j, {x | M < x j}) :=
              (measure_mono (hsub r hr)).trans (measure_union_le _ _)
          _ ≤ 0 + ∑ j, ν n {x | M < x j} := by
              rw [hν n]; gcongr; exact measure_iUnion_fintype_le _ _
          _ ≤ ∑ j, ENNReal.ofReal (2 * (1 - ∫ x, expNegAbsPos (negAxis j s) x ∂ν n)) := by
              rw [zero_add]; exact Finset.sum_le_sum fun j _ => hmarkov (ν n) j
          _ = G n := by
              refine (ENNReal.ofReal_sum_of_nonneg fun j _ => ?_).symm
              have : ∫ x, expNegAbsPos (negAxis j s) x ∂ν n ≤ 1 := by
                calc ∫ x, expNegAbsPos (negAxis j s) x ∂ν n ≤ ∫ _x, (1 : ℝ) ∂ν n :=
                      integral_mono ((expNegAbsPos _).integrable (μ := ν n)) (integrable_const 1)
                        fun x => by
                          rw [expNegAbsPos_apply]
                          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg
                            fun i _ => mul_nonneg (abs_nonneg _) (le_max_right _ _)))
                  _ = 1 := by simp
              linarith
    _ = _ := hG.limsup_eq
    _ ≤ ε' := hlim

/-- **Example 1.3.5 (B)** (p. 19), **with the construction of the limit**: let `νₙ` be
probability measures on `[0, ∞)ᵏ` (as measures on `ℝᵏ` concentrated on the orthant) whose
Laplace transforms `∫ exp(Σᵢ tᵢ xᵢ) dνₙ(x)` converge to `ψ(t)` for every `t ≤ 0`. If
`ψ(−s eⱼ) → 1` as `s ↓ 0` for every coordinate `j` (in particular if `ψ(t) → 1` as `t ↑ 0`), then
there is a probability measure `L` on `[0, ∞)ᵏ` with `ψ(t) = ∫ exp(Σᵢ tᵢ xᵢ) dL(x)` for every
`t ≤ 0`, and `νₙ → L` weakly. -/
theorem exists_tendsto_of_tendsto_integral_exp_sum
    {ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0) {ψ : (ι → ℝ) → ℝ}
    (h : ∀ t : ι → ℝ, (∀ i, t i ≤ 0) → Tendsto (fun n => ∫ x, Real.exp (∑ i, t i * x i)
      ∂(ν n : Measure (EuclideanSpace ℝ ι))) atTop (𝓝 (ψ t)))
    (hψ : ∀ j, Tendsto (fun s => ψ (negAxis j s)) (𝓝[>] 0) (𝓝 1)) :
    ∃ L : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (L : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0 ∧
      (∀ t : ι → ℝ, (∀ i, t i ≤ 0) →
        ψ t = ∫ x, Real.exp (∑ i, t i * x i) ∂(L : Measure (EuclideanSpace ℝ ι))) ∧
      Tendsto ν atTop (𝓝 L) := by
  have hneg : ∀ j : ι, ∀ s : ℝ, 0 < s → ∀ i, negAxis j s i ≤ 0 := fun j s hs i => by
    by_cases hij : i = j <;> simp [negAxis, hij, hs.le]
  -- tightness and a limit point along the hyperfilter
  have htight : IsTightMeasureSet {x | ∃ n, (ν n : Measure (EuclideanSpace ℝ ι)) = x} := by
    have := isTightMeasureSet_of_tendsto_integral_exp_sum
      (ν := fun n => (ν n : Measure (EuclideanSpace ℝ ι))) hν
      (ψ := fun j s => ψ (negAxis j s)) (fun j s hs => h _ (hneg j s hs)) hψ
    simpa [range] using this
  have htight' : IsTightMeasureSet
      {((m : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) |
        m ∈ range ν} := by
    refine htight.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet htight'
  set U := hyperfilter ℕ
  have hUat : (U : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  obtain ⟨L, -, hL⟩ := (isCompact_iff_ultrafilter_le_nhds.1 hc) (U.map ν) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  have hLt : Tendsto ν U (𝓝 L) := by rwa [Ultrafilter.coe_map] at hL
  -- the limit is concentrated on the orthant
  have hLO : (L : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLt
      isClosed_nonnegOrthant.isOpen_compl).trans ?_
    simp [hν]
  -- identification of the Laplace transform of the limit
  have hid : ∀ t : ι → ℝ, (∀ i, t i ≤ 0) →
      ψ t = ∫ x, expNegAbsPos t x ∂(L : Measure (EuclideanSpace ℝ ι)) := by
    intro t ht
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hLt) (expNegAbsPos t)
    have h2 : Tendsto (fun n => ∫ x, expNegAbsPos t x ∂(ν n : Measure (EuclideanSpace ℝ ι))) U
        (𝓝 (ψ t)) :=
      ((h t ht).congr fun n => integral_exp_sum_eq_integral_expNegAbsPos (hν n) ht).mono_left
        hUat
    exact tendsto_nhds_unique h2 h1
  refine ⟨L, hLO, fun t ht => (hid t ht).trans
    (integral_exp_sum_eq_integral_expNegAbsPos hLO ht).symm, ?_⟩
  refine tendsto_of_tendsto_integral_expNegPos hν hLO fun m => ?_
  have hm : ∀ i, -(m i : ℝ) ≤ 0 := fun i => neg_nonpos.2 (Nat.cast_nonneg _)
  rw [← expNegAbsPos_neg_natCast, ← hid _ hm]
  exact (h _ hm).congr fun n => integral_exp_sum_eq_integral_expNegAbsPos (hν n) hm

/-- Non-vacuity of `exists_tendsto_of_tendsto_integral_exp_sum`: the constant sequence of Dirac
measures at `0 ∈ ℝ²` and `ψ ≡ 1`. -/
example : ∃ L : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
    (L : Measure (EuclideanSpace ℝ (Fin 2))) nonnegOrthantᶜ = 0 ∧
    (∀ t : Fin 2 → ℝ, (∀ i, t i ≤ 0) →
      (1 : ℝ) = ∫ x, Real.exp (∑ i, t i * x i) ∂(L : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
    Tendsto (fun _ : ℕ => diracProba (0 : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 L) := by
  have h0 : (diracProba (0 : EuclideanSpace ℝ (Fin 2)) :
      Measure (EuclideanSpace ℝ (Fin 2))) nonnegOrthantᶜ = 0 := by
    rw [diracProba_toMeasure_apply' _ isClosed_nonnegOrthant.isOpen_compl.measurableSet]
    simp [nonnegOrthant]
  refine exists_tendsto_of_tendsto_integral_exp_sum (fun _ => h0) (ψ := fun _ => 1)
    (fun t _ => ?_) fun j => tendsto_const_nhds
  simp only [diracProba, ProbabilityMeasure.coe_mk]
  rw [integral_dirac]
  simp

end EmpiricalProcess
