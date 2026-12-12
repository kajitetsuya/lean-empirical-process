/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.DeterminingClassesTransforms

/-!
# The limit constructed from limiting moment generating functions: Example 1.3.5 (C)

van der Vaart and Wellner (2023), Example 1.3.5 (C) (p. 19): if `E e^{⟨t, Xₙ⟩} → ψ(t)` for every
`t` in a neighbourhood `G` of `0 ∈ ℝᵏ` and some function `ψ : G → ℝ`, then there is a unique
probability distribution `L` on `ℝᵏ` with `ψ(t) = ∫ e^{⟨t, x⟩} dL(x)` for every `t ∈ G`, and
`Xₙ ⇝ L`. The book refers to Problems 1.3.12–1.3.14 (p. 28) for the proof.

The library already has (C) when the limit function is the moment generating function of a given
`L` (`tendsto_of_tendsto_integral_exp_inner`) and the uniqueness of a measure with a given moment
generating function on a ball (`ext_of_integral_exp_inner_eq`). Here the limit `L` is
constructed from `ψ`: the sequence is tight (exponential Markov inequality), a weakly convergent
subsequence has a limit `ρ`, and `ψ(t) = ∫ e^{⟨t, x⟩} dρ(x)` for every `t ∈ G` by uniform
integrability: for `t ∈ G` there is `s > 1` with `s t ∈ G`, and `E e^{⟨s t, Xₙ⟩}` is bounded.

## Main declarations

* `integrable_and_integral_eq_of_tendsto_of_tail_le`: identification of `lim ∫ f dνₙ` as
  `∫ f dρ` along a weakly convergent sequence, for continuous `f ≥ 0` whose tails
  `f − min(f, K)` are dominated by `g / m` for a continuous `g ≥ 0` with convergent integrals.
* `isTightMeasureSet_of_tendsto_integral_exp_inner`: tightness from convergence of the moment
  generating functions on a neighbourhood of `0`.
* `exists_tendsto_of_tendsto_integral_exp_inner`: **Example 1.3.5 (C)** with the construction
  and uniqueness of the limit (Bochner integrals, with eventual integrability).
* `exists_tendsto_of_tendsto_lintegral_exp_inner`: the same with the book's expectations
  `E e^{⟨t, Xₙ⟩} ∈ [0, ∞]` (lower Lebesgue integrals); finiteness is then a consequence.

## Deviations

* The space is a finite-dimensional real inner product space `E` (for example
  `ℝᵏ = EuclideanSpace ℝ ι`); the maps `Xₙ` are represented by their laws `νₙ`.
* `G` is an **open** set containing `0`. The book's "neighborhood" must be read this way: for a
  non-open neighbourhood the identity `ψ = ∫ e^{⟨t, x⟩} dL` can fail at boundary points of `G`.
  For example, on `ℝ` let `Xₙ = n` with probability `e^{−n}` and `Xₙ = 0` otherwise, and
  `G = [−1, 1]`. Then `E e^{t Xₙ} = 1 − e^{−n} + e^{n (t − 1)} → 1` for `t < 1` but `→ 2` at
  `t = 1`, while `Xₙ ⇝ δ₀` and `∫ e^{x} dδ₀ = 1`; no `L` has moment generating function `ψ` on
  `G`. With `G` replaced by its interior the theorem applies.
* In the Bochner form the integrability of `e^{⟨t, ·⟩}` under `νₙ` for `t ∈ G` is assumed for
  all large `n` (Bochner integrals vanish on non-integrable functions). The lower-integral form
  `exists_tendsto_of_tendsto_lintegral_exp_inner` is the book's statement and needs no such
  assumption.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace BoundedContinuousFunction ENNReal

/-! ### Uniform integrability along a weakly convergent sequence -/

section Truncation

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Fatou's lemma for weak convergence**: if `νₙ → ρ` weakly and `f ≥ 0` is continuous with
`∫ f dνₙ → a` (the integrals eventually being of integrable functions), then `f` is
`ρ`-integrable. -/
theorem integrable_of_tendsto_integral {ν : ℕ → ProbabilityMeasure E} {ρ : ProbabilityMeasure E}
    (hρ : Tendsto ν atTop (𝓝 ρ)) {f : E → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f)
    (hfi : ∀ᶠ n in atTop, Integrable f (ν n : Measure E)) {a : ℝ}
    (hfa : Tendsto (fun n => ∫ x, f x ∂(ν n : Measure E)) atTop (𝓝 a)) :
    Integrable f (ρ : Measure E) := by
  have hopen : ∀ O : Set E, IsOpen O →
      (ρ : Measure E) O ≤ atTop.liminf fun i => (ν i : Measure E) O :=
    fun O hO => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hO
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂(ρ : Measure E) ≤ ENNReal.ofReal a := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
      hopen).trans (le_of_eq ?_)
    refine Tendsto.liminf_eq ((ENNReal.tendsto_ofReal hfa).congr' ?_)
    filter_upwards [hfi] with i hi
    exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)
  exact ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).2
    (hlin.trans_lt ENNReal.ofReal_lt_top)⟩

/-- **Identification of limits of integrals under uniform integrability.** Let `νₙ → ρ` weakly,
and let `f, g ≥ 0` be continuous with `∫ f dνₙ → a` and `∫ g dνₙ → b` (the functions being
eventually `νₙ`-integrable). If for every `m ≥ 1` there is a level `K ≥ 0` with
`f − min(f, K) ≤ g / m`, then `f` is `ρ`-integrable and `∫ f dρ = a`. -/
theorem integrable_and_integral_eq_of_tendsto_of_tail_le {ν : ℕ → ProbabilityMeasure E}
    {ρ : ProbabilityMeasure E} (hρ : Tendsto ν atTop (𝓝 ρ)) {f g : E → ℝ} (hf : Continuous f)
    (hf0 : 0 ≤ f) (hg : Continuous g) (hg0 : 0 ≤ g)
    (htail : ∀ m : ℕ, 0 < m → ∃ K : ℝ, 0 ≤ K ∧ ∀ x, f x - min (f x) K ≤ g x / m)
    (hfi : ∀ᶠ n in atTop, Integrable f (ν n : Measure E))
    (hgi : ∀ᶠ n in atTop, Integrable g (ν n : Measure E)) {a b : ℝ}
    (hfa : Tendsto (fun n => ∫ x, f x ∂(ν n : Measure E)) atTop (𝓝 a))
    (hgb : Tendsto (fun n => ∫ x, g x ∂(ν n : Measure E)) atTop (𝓝 b)) :
    Integrable f (ρ : Measure E) ∧ ∫ x, f x ∂(ρ : Measure E) = a := by
  have hfρ := integrable_of_tendsto_integral hρ hf hf0 hfi hfa
  have hgρ := integrable_of_tendsto_integral hρ hg hg0 hgi hgb
  refine ⟨hfρ, ?_⟩
  set Gρ : ℝ := ∫ x, g x ∂(ρ : Measure E)
  -- the truncation error under a measure for which `f` and `g` are integrable
  have htr : ∀ (π : Measure E) [IsFiniteMeasure π], Integrable f π → Integrable g π →
      ∀ m : ℕ, ∀ K : ℝ, 0 ≤ K → (∀ x, f x - min (f x) K ≤ g x / m) →
        |∫ x, f x ∂π - ∫ x, min (f x) K ∂π| ≤ (∫ x, g x ∂π) / m := by
    intro π _ hfπ hgπ m K hK hKt
    have hm : Integrable (fun x => min (f x) K) π :=
      hfπ.mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 x) hK)]
        exact min_le_left _ _)
    rw [← integral_sub hfπ hm, ← integral_div]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hfπ.sub hm).abs
      (hgπ.div_const _) fun x => ?_)
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    exact hKt x
  have hbound : ∀ m : ℕ, 0 < m → |∫ x, f x ∂(ρ : Measure E) - a| ≤ (Gρ + b) / m := by
    intro m hm
    obtain ⟨K, hK, hKt⟩ := htail m hm
    set fK : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (f x) K, by fun_prop⟩ K fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := min_le_right (f x) K
        have h2 := min_le_right (f y) K
        have h3 := le_min (show (0 : ℝ) ≤ f x from hf0 x) hK
        have h4 := le_min (show (0 : ℝ) ≤ f y from hf0 y) hK
        rw [abs_le]; constructor <;> linarith
    have hfK : ∀ x, fK x = min (f x) K := fun x => rfl
    have hconvK : Tendsto (fun i => ∫ x, fK x ∂(ν i : Measure E)) atTop
        (𝓝 (∫ x, fK x ∂(ρ : Measure E))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) fK
    have hlim : Tendsto (fun i => Gρ / m + (|∫ x, fK x ∂(ρ : Measure E) -
        ∫ x, fK x ∂(ν i : Measure E)| + (∫ x, g x ∂(ν i : Measure E)) / m +
        |∫ x, f x ∂(ν i : Measure E) - a|)) atTop
        (𝓝 (Gρ / m + (|∫ x, fK x ∂(ρ : Measure E) - ∫ x, fK x ∂(ρ : Measure E)| + b / m +
          |a - a|))) :=
      tendsto_const_nhds.add ((((tendsto_const_nhds.sub hconvK).abs).add
        (hgb.div_const _)).add ((hfa.sub tendsto_const_nhds).abs))
    simp only [sub_self, abs_zero, zero_add, add_zero] at hlim
    rw [show (Gρ + b) / m = Gρ / m + b / m by ring]
    refine ge_of_tendsto hlim ?_
    filter_upwards [hfi, hgi] with i hfi' hgi'
    have h1 := htr (ρ : Measure E) hfρ hgρ m K hK hKt
    have h2 := htr (ν i : Measure E) hfi' hgi' m K hK hKt
    simp only [← hfK] at h1 h2
    have i1 := abs_sub_le (∫ x, f x ∂(ρ : Measure E)) (∫ x, fK x ∂(ρ : Measure E)) a
    have i2 := abs_sub_le (∫ x, fK x ∂(ρ : Measure E)) (∫ x, fK x ∂(ν i : Measure E)) a
    have i3 := abs_sub_le (∫ x, fK x ∂(ν i : Measure E)) (∫ x, f x ∂(ν i : Measure E)) a
    rw [abs_sub_comm] at h2
    have h1' : |∫ x, f x ∂(ρ : Measure E) - ∫ x, fK x ∂(ρ : Measure E)| ≤ Gρ / m := h1
    linarith
  have hzero : |∫ x, f x ∂(ρ : Measure E) - a| ≤ 0 := by
    refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (Gρ + b)) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm using hbound m hm
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hzero)

end Truncation

/-! ### Moment generating functions on an open neighbourhood of `0` -/

section MGF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Tightness from moment generating functions** (the first step of Example 1.3.5 (C),
p. 19): if, for every `t` in a neighbourhood `G` of `0`, `e^{⟨t, ·⟩}` is eventually
`νₙ`-integrable and `∫ e^{⟨t, x⟩} dνₙ(x)` converges, then `{νₙ}` is tight. -/
theorem isTightMeasureSet_of_tendsto_integral_exp_inner {G : Set E} (hG : G ∈ 𝓝 0)
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)] {ψ : E → ℝ}
    (hint : ∀ t ∈ G, ∀ᶠ n in atTop, Integrable (fun x => Real.exp ⟪t, x⟫) (ν n))
    (h : ∀ t ∈ G, Tendsto (fun n => ∫ x, Real.exp ⟪t, x⟫ ∂ν n) atTop (𝓝 (ψ t))) :
    IsTightMeasureSet (range ν) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    have : ∀ n, ν n {x | r < ‖x‖} = 0 := fun n => by
      have : {x : E | r < ‖x‖} = ∅ := by
        ext x
        simp [Subsingleton.elim x 0, not_lt.2 hr]
      simp [this]
    simp [this]
  obtain ⟨ρ₀, v, hρ₀, -, hvG, hvb⟩ := exists_exp_norm_le_sum_exp_inner hG subset_closure
  set H : E → ℝ := fun x => ∑ i, Real.exp ⟪v i, x⟫ with hHdef
  have hH0 : ∀ x, 0 ≤ H x := fun x => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  set C : ℝ := ∑ i, ψ (v i)
  have hev : ∀ᶠ n in atTop, Integrable H (ν n) := by
    filter_upwards [(Filter.eventually_all (ι := Fin (Module.finrank ℝ E) × Bool)).2
      fun i => hint _ (hvG i)] with n hn using integrable_finsetSum _ fun i _ => hn i
  have hHν : Tendsto (fun n => ∫ x, H x ∂ν n) atTop (𝓝 C) := by
    refine (tendsto_finsetSum _ fun i _ => h _ (hvG i)).congr' ?_
    filter_upwards [(Filter.eventually_all (ι := Fin (Module.finrank ℝ E) × Bool)).2
      fun i => hint _ (hvG i)] with n hn
    exact (integral_finsetSum _ fun i _ => hn i).symm
  have hmarkov : ∀ r : ℝ, ∀ᶠ n in atTop, ν n {x | r < ‖x‖} ≤
      ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * ∫ x, H x ∂ν n) := by
    intro r
    filter_upwards [hev] with n hn
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hH0) hn
      (Real.exp (ρ₀ * r))
    have h2 : (ν n).real {x | r < ‖x‖} ≤ (ν n).real {x | Real.exp (ρ₀ * r) ≤ H x} :=
      measureReal_mono fun x hx => (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (le_of_lt hx) hρ₀.le)).trans (hvb x)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    nlinarith [Real.exp_pos (ρ₀ * r)]
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * C)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => Real.exp (-(ρ₀ * r)) * C) atTop (𝓝 (0 * C)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ₀)).mul_const C
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun r => zero_le) fun r => ?_
  calc limsup (fun n => ν n {x | r < ‖x‖}) atTop
      ≤ limsup (fun n => ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * ∫ x, H x ∂ν n)) atTop :=
        limsup_le_limsup (hmarkov r)
    _ = ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * C) :=
        (ENNReal.tendsto_ofReal (hHν.const_mul _)).limsup_eq

/-- The tail bound `e^{u} − min(e^{u}, K) ≤ e^{s u} / m` for `s > 1`, `m ≥ 1` and the level
`K = exp(log m / (s − 1))`. -/
theorem exp_sub_min_le_exp_mul_div {s : ℝ} (hs : 1 < s) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    Real.exp u - min (Real.exp u) (Real.exp (Real.log m / (s - 1))) ≤
      Real.exp (s * u) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs' : 0 < s - 1 := by linarith
  by_cases hle : Real.exp u ≤ Real.exp (Real.log m / (s - 1))
  · rw [min_eq_left hle, sub_self]; positivity
  · have hu : Real.log m / (s - 1) < u := by
      by_contra hcon
      exact hle (Real.exp_le_exp.2 (not_lt.1 hcon))
    have hlog : Real.log m ≤ (s - 1) * u := by
      rw [div_lt_iff₀ hs'] at hu; linarith
    rw [le_div_iff₀ hm']
    have : Real.exp u * m ≤ Real.exp (s * u) := by
      calc Real.exp u * m = Real.exp (u + Real.log m) := by
            rw [Real.exp_add, Real.exp_log hm']
        _ ≤ Real.exp (s * u) := Real.exp_le_exp.2 (by nlinarith)
    have h0 : 0 ≤ min (Real.exp u) (Real.exp (Real.log m / (s - 1))) := by positivity
    nlinarith

/-- **Example 1.3.5 (C)** (p. 19), **with the construction of the limit**. Let `G` be an open
neighbourhood of `0` in a finite-dimensional inner product space `E` and `νₙ` probability
measures on `E` such that, for every `t ∈ G`, `e^{⟨t, ·⟩}` is eventually `νₙ`-integrable and
`∫ e^{⟨t, x⟩} dνₙ(x) → ψ(t)`. Then there is a probability measure `L` such that `e^{⟨t, ·⟩}` is
`L`-integrable with `ψ(t) = ∫ e^{⟨t, x⟩} dL(x)` for every `t ∈ G`, and `νₙ → L` weakly; `L` is
the only probability measure whose moment generating function equals `ψ` on `G`. -/
theorem exists_tendsto_of_tendsto_integral_exp_inner {G : Set E} (hGo : IsOpen G)
    (hG0 : (0 : E) ∈ G) {ν : ℕ → ProbabilityMeasure E} {ψ : E → ℝ}
    (hint : ∀ t ∈ G, ∀ᶠ n in atTop, Integrable (fun x => Real.exp ⟪t, x⟫) (ν n : Measure E))
    (h : ∀ t ∈ G, Tendsto (fun n => ∫ x, Real.exp ⟪t, x⟫ ∂(ν n : Measure E)) atTop
      (𝓝 (ψ t))) :
    ∃ L : ProbabilityMeasure E,
      (∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (L : Measure E) ∧
        ψ t = ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E)) ∧
      Tendsto ν atTop (𝓝 L) ∧
      ∀ L' : ProbabilityMeasure E,
        (∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (L' : Measure E) ∧
          ψ t = ∫ x, Real.exp ⟪t, x⟫ ∂(L' : Measure E)) → L' = L := by
  have hG : G ∈ 𝓝 (0 : E) := hGo.mem_nhds hG0
  -- tightness and a weakly convergent subsequence
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure E) : Measure E) | m ∈ range ν} := by
    refine (isTightMeasureSet_of_tendsto_integral_exp_inner (ν := fun n => (ν n : Measure E))
      hG hint h).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ρ, -, hρc⟩ := (isCompact_closure_of_isTightMeasureSet htight).exists_mapClusterPt
    (f := atTop) (u := ν) (by
      rw [le_principal_iff, mem_map]
      exact univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨φ, hφ, hρ⟩ := hρc.tendsto_subseq
  -- identification of the moment generating function of `ρ` on `G`
  have hid : ∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (ρ : Measure E) ∧
      ψ t = ∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hGo.preimage (continuous_id.smul continuous_const : Continuous fun c : ℝ => c • t)) 1
      (by simpa using ht)
    set s : ℝ := 1 + ε / 2
    have hs : 1 < s := by simp only [s]; linarith
    have hst : s • t ∈ G := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show s - 1 = ε / 2 by simp only [s]; ring,
        abs_of_pos (by positivity)]
      linarith)
    have hsx : ∀ x, ⟪s • t, x⟫ = s * ⟪t, x⟫ := fun x => real_inner_smul_left _ _ _
    have key := integrable_and_integral_eq_of_tendsto_of_tail_le (ν := ν ∘ φ) hρ
      (f := fun x => Real.exp ⟪t, x⟫) (g := fun x => Real.exp ⟪s • t, x⟫) (by fun_prop)
      (fun x => (Real.exp_pos _).le) (by fun_prop) (fun x => (Real.exp_pos _).le)
      (fun m hm => ⟨_, (Real.exp_pos _).le, fun x => by
        simp only [hsx]
        exact exp_sub_min_le_exp_mul_div hs hm _⟩)
      (hφ.tendsto_atTop.eventually (hint t ht)) (hφ.tendsto_atTop.eventually (hint _ hst))
      ((h t ht).comp hφ.tendsto_atTop) ((h _ hst).comp hφ.tendsto_atTop)
    exact ⟨key.1, key.2.symm⟩
  obtain ⟨a, ha, hballG⟩ := Metric.mem_nhds_iff.1 hG
  refine ⟨ρ, hid, ?_, fun L' hL' => ?_⟩
  · refine tendsto_of_tendsto_integral_exp_inner hG subset_rfl subset_closure
      (fun t ht => (hid t ht).1) fun t ht => ?_
    rw [← (hid t ht).2]
    exact h t ht
  · have hmem : ∀ t : E, ‖t‖ < a → t ∈ G := fun t ht => hballG (mem_ball_zero_iff.2 ht)
    exact Subtype.ext (ext_of_integral_exp_inner_eq (π₁ := (L' : Measure E))
      (π₂ := (ρ : Measure E)) ha (fun t ht => (hL' t (hmem t ht)).1)
      (fun t ht => (hid t (hmem t ht)).1)
      fun t ht => ((hL' t (hmem t ht)).2.symm.trans (hid t (hmem t ht)).2))

/-- **Example 1.3.5 (C)** (p. 19) in the book's form, with the expectations `E e^{⟨t, Xₙ⟩}`
taken in `[0, ∞]` (lower Lebesgue integrals): if `G` is an open set containing `0` and
`∫⁻ e^{⟨t, x⟩} dνₙ(x) → ψ(t)` (a finite limit) for every `t ∈ G`, then there is a unique
probability measure `L` with `ψ(t) = ∫ e^{⟨t, x⟩} dL(x)` for every `t ∈ G` (the integrals being
finite), and `νₙ → L` weakly. -/
theorem exists_tendsto_of_tendsto_lintegral_exp_inner {G : Set E} (hGo : IsOpen G)
    (hG0 : (0 : E) ∈ G) {ν : ℕ → ProbabilityMeasure E} {ψ : E → ℝ}
    (h : ∀ t ∈ G, Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂(ν n : Measure E))
      atTop (𝓝 (ENNReal.ofReal (ψ t)))) :
    ∃ L : ProbabilityMeasure E,
      (∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (L : Measure E) ∧
        ψ t = ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E)) ∧
      Tendsto ν atTop (𝓝 L) ∧
      ∀ L' : ProbabilityMeasure E,
        (∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (L' : Measure E) ∧
          ψ t = ∫ x, Real.exp ⟪t, x⟫ ∂(L' : Measure E)) → L' = L := by
  have hint : ∀ t ∈ G, ∀ᶠ n in atTop,
      Integrable (fun x => Real.exp ⟪t, x⟫) (ν n : Measure E) := by
    intro t ht
    filter_upwards [(h t ht).eventually (gt_mem_nhds ENNReal.ofReal_lt_top)] with n hn
    exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => (Real.exp_pos _).le)).2 hn⟩
  have hconv : ∀ t ∈ G, Tendsto (fun n => ∫ x, Real.exp ⟪t, x⟫ ∂(ν n : Measure E)) atTop
      (𝓝 (max (ψ t) 0)) := by
    intro t ht
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (h t ht)
    rw [ENNReal.toReal_ofReal'] at this
    refine this.congr' ?_
    filter_upwards [hint t ht] with n hn
    simp only [Function.comp_apply]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (by fun_prop)]
  obtain ⟨L, hL, hconvL, huniq⟩ := exists_tendsto_of_tendsto_integral_exp_inner hGo hG0 hint hconv
  have hψ : ∀ t ∈ G, ψ t = max (ψ t) 0 := by
    intro t ht
    have hpos : 0 < max (ψ t) 0 := by
      rw [(hL t ht).2]; exact integral_exp_pos (hL t ht).1
    rcases le_or_gt (ψ t) 0 with h0 | h0
    · rw [max_eq_right h0] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact (max_eq_left h0.le).symm
  refine ⟨L, fun t ht => ⟨(hL t ht).1, (hψ t ht).trans (hL t ht).2⟩, hconvL,
    fun L' hL' => huniq L' fun t ht => ⟨(hL' t ht).1, (hψ t ht).symm.trans (hL' t ht).2⟩⟩

end MGF

/-! ### Non-vacuity -/

/-- Non-vacuity of `exists_tendsto_of_tendsto_lintegral_exp_inner`: on `ℝ`, the Dirac measures
at `(n + 1)⁻¹` have moment generating functions `e^{t / (n + 1)} → 1 = ψ(t)` on `G = ℝ`, and
the constructed limit is `δ₀`. -/
example : ∃ L : ProbabilityMeasure ℝ,
    (∀ t ∈ (univ : Set ℝ), Integrable (fun x => Real.exp ⟪t, x⟫) (L : Measure ℝ) ∧
      (1 : ℝ) = ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure ℝ)) ∧
    Tendsto (fun n : ℕ => diracProba ((n + 1 : ℝ)⁻¹)) atTop (𝓝 L) ∧
    ∀ L' : ProbabilityMeasure ℝ,
      (∀ t ∈ (univ : Set ℝ), Integrable (fun x => Real.exp ⟪t, x⟫) (L' : Measure ℝ) ∧
        (1 : ℝ) = ∫ x, Real.exp ⟪t, x⟫ ∂(L' : Measure ℝ)) → L' = L := by
  refine exists_tendsto_of_tendsto_lintegral_exp_inner isOpen_univ (mem_univ 0)
    (ψ := fun _ => 1) fun t _ => ?_
  simp only [diracProba, ProbabilityMeasure.coe_mk]
  have e : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp ⟪t, x⟫) ∂(Measure.dirac ((n + 1 : ℝ)⁻¹)) =
      ENNReal.ofReal (Real.exp (t * (n + 1 : ℝ)⁻¹)) := fun n => by
    rw [lintegral_dirac' _ (by fun_prop)]
    simp [mul_comm]
  simp only [e]
  refine ENNReal.tendsto_ofReal ?_
  have : Tendsto (fun n : ℕ => t * (n + 1 : ℝ)⁻¹) atTop (𝓝 (t * 0)) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul t
  rw [mul_zero] at this
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp this

end EmpiricalProcess
