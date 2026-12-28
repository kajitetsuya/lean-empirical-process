/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.SequentialFidi
import DependentEmpiricalProcess.StationaryUniformLaw

/-!
# Averages of functions of blocks

* `exists_integral_sq_tail_le`: weak convergence with convergence of the second moments makes the squared norms uniformly
  integrable.
* `integral_sq_average_sub_le`: the mean squared error of an average whose terms are nearly uncorrelated except for a
  small share of the pairs.
* `tendsto_integral_abs_average_sub`: a weak law of large numbers for averages of `φ (W i)`, where `φ` is continuous and
  grows at most quadratically and the laws of the `W i` converge.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DependentEmpiricalProcess

section Tail

variable {ι E : Type*} {l : Filter ι} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem max_sub_eq_sub_min (x T : ℝ) : max (x - T) 0 = x - min x T := by
  rcases le_total x T with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
  · rw [max_eq_left (by linarith), min_eq_right h]

omit [BorelSpace E] in
theorem integrable_max_sq_norm_sub {Q : Measure E} [IsFiniteMeasure Q] (h : Integrable (fun x => ‖x‖ ^ 2) Q) (T : ℝ) :
    Integrable (fun x => max (‖x‖ ^ 2 - T) 0) Q := (h.sub (integrable_const T)).sup (integrable_const 0)

/-- If probability measures converge weakly and their second moments converge, then the squared norms are uniformly
integrable. -/
theorem exists_integral_sq_tail_le {P : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto P l (𝓝 ν))
    (hP : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure E)) (hν : Integrable (fun x => ‖x‖ ^ 2) (ν : Measure E))
    (hm : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure E)) l (𝓝 (∫ x, ‖x‖ ^ 2 ∂(ν : Measure E)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∫ x, max (‖x‖ ^ 2 - T) 0 ∂(ν : Measure E) ≤ ε ∧
      ∀ᶠ n in l, ∫ x, max (‖x‖ ^ 2 - T) 0 ∂(P n : Measure E) ≤ ε := by
  have h1 : Tendsto (fun T : ℕ => ∫ x, max (‖x‖ ^ 2 - (T : ℝ)) 0 ∂(ν : Measure E)) atTop (𝓝 (∫ _, (0 : ℝ) ∂(ν : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x‖ ^ 2)
      (fun T => (integrable_max_sq_norm_sub hν _).aestronglyMeasurable) hν (fun T => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) T]) (sq_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖ ^ 2⌉₊] with T hT
      exact (max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hT))).symm
  rw [integral_zero] at h1
  obtain ⟨T, hT⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  refine ⟨T, Nat.cast_nonneg _, hT.le, ?_⟩
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (‖x‖ ^ 2) (T : ℝ))
    (by fun_prop) T fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]; exact min_le_right _ _
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h g
  have e : ∀ Q : ProbabilityMeasure E, Integrable (fun x => ‖x‖ ^ 2) (Q : Measure E) →
      ∫ x, max (‖x‖ ^ 2 - (T : ℝ)) 0 ∂(Q : Measure E) = ∫ x, ‖x‖ ^ 2 ∂(Q : Measure E) - ∫ x, g x ∂(Q : Measure E) :=
    fun Q hQ => by
      rw [← integral_sub hQ (g.integrable _)]
      exact integral_congr_ae (.of_forall fun x => max_sub_eq_sub_min _ _)
  have h3 := hm.sub h2
  rw [← e ν hν] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hT)] with n hn
  rw [e _ (hP n)]; exact hn.le

end Tail

section Average

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem abs_integral_le_of_bound {f : Ω → ℝ} {B : ℝ} (h : ∀ ω, |f ω| ≤ B) : |∫ ω, f ω ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B) (.of_forall h)
  simpa using this

private theorem integral_sub_add_const {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ) :
    ∫ ω, (f ω - g ω + c) ∂μ = ∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ + c := by
  have h1 : Integrable (fun ω => f ω - g ω) μ := hf.sub hg
  rw [integral_add h1 (integrable_const c), integral_sub hf hg]; simp

private theorem integral_add_add_const {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ) :
    ∫ ω, (f ω + g ω + c) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ + c := by
  have h1 : Integrable (fun ω => f ω + g ω) μ := hf.add hg
  rw [integral_add h1 (integrable_const c), integral_add hf hg]; simp

/-- **The mean squared error of an average.** The products of two terms have means close to `m ^ 2`, except for pairs that
are near, and every term has few near terms. -/
theorem integral_sq_average_sub_le {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {B D m c : ℝ}
    (hB : ∀ i ω, |Y i ω| ≤ B) (hm : ∀ i, ∫ ω, Y i ω ∂μ = m) (near : Fin M → Fin M → Prop) [∀ i j, Decidable (near i j)]
    (hD0 : 0 ≤ D) (hc : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ c * M)
    (hD : ∀ i j, ¬ near i j → |∫ ω, Y i ω * Y j ω ∂μ - m ^ 2| ≤ D) :
    ∫ ω, ((M : ℝ)⁻¹ * ∑ i, Y i ω - m) ^ 2 ∂μ ≤ 2 * B ^ 2 * c + D := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hM⟩ (Classical.arbitrary Ω))
  have hYi : ∀ i, Integrable (Y i) μ := fun i => .of_bound (hY i).aestronglyMeasurable B (.of_forall (hB i))
  have hYY : ∀ i j ω, |Y i ω * Y j ω| ≤ B ^ 2 := fun i j ω => by
    rw [abs_mul, sq]; exact mul_le_mul (hB i ω) (hB j ω) (abs_nonneg _) hB0
  have hYYi : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ := fun i j =>
    .of_bound ((hY i).mul (hY j)).aestronglyMeasurable (B ^ 2) (.of_forall (hYY i j))
  have hmB : m ^ 2 ≤ B ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> rw [← hm ⟨0, hM⟩]
    · exact (abs_le.1 (abs_integral_le_of_bound (hB ⟨0, hM⟩))).1
    · exact (abs_le.1 (abs_integral_le_of_bound (hB ⟨0, hM⟩))).2
  have h1 : ∀ i j, ∫ ω, Y i ω * Y j ω ∂μ - m ^ 2 ≤ (if near i j then 2 * B ^ 2 else 0) + D := fun i j => by
    split_ifs with h
    · have h2 := abs_integral_le_of_bound (μ := μ) (hYY i j)
      linarith [(abs_le.1 h2).2, sq_nonneg m, sq_nonneg B]
    · rw [zero_add]; exact (le_abs_self _).trans (hD i j h)
  have h2 : ∫ ω, ((M : ℝ)⁻¹ * ∑ i, Y i ω - m) ^ 2 ∂μ = (M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (∫ ω, Y i ω * Y j ω ∂μ - m ^ 2) := by
    have e1 : ∀ ω, ((M : ℝ)⁻¹ * ∑ i, Y i ω - m) ^ 2 =
        (M : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j, Y i ω * Y j ω) - 2 * m * (M : ℝ)⁻¹ * ∑ i, Y i ω + m ^ 2 := fun ω => by
      rw [← Finset.sum_mul_sum]; ring
    simp only [e1]
    have hI1 : Integrable (fun ω => (M : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j, Y i ω * Y j ω)) μ :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hYYi i j).const_mul _
    have hI2 : Integrable (fun ω => 2 * m * (M : ℝ)⁻¹ * ∑ i, Y i ω) μ :=
      (integrable_finsetSum _ fun i _ => hYi i).const_mul _
    rw [integral_sub_add_const hI1 hI2, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hYYi i j, integral_finsetSum _ fun i _ => hYi i]
    simp only [integral_finsetSum _ fun j _ => hYYi _ j, hm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [h2]
  calc (M : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (∫ ω, Y i ω * Y j ω ∂μ - m ^ 2)
      ≤ (M : ℝ)⁻¹ ^ 2 * ∑ i : Fin M, (2 * B ^ 2 * (c * M) + M * D) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        refine (Finset.sum_le_sum fun j _ => h1 i j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_comm (Finset.card _ : ℝ)]
        gcongr
        exact hc i
    _ = 2 * B ^ 2 * c + D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The mean absolute error of an average, under the conditions of `integral_sq_average_sub_le`. -/
theorem sq_integral_abs_average_sub_le {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {B D m c : ℝ}
    (hB : ∀ i ω, |Y i ω| ≤ B) (hm : ∀ i, ∫ ω, Y i ω ∂μ = m) (near : Fin M → Fin M → Prop) [∀ i j, Decidable (near i j)]
    (hD0 : 0 ≤ D) (hc : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ c * M)
    (hD : ∀ i j, ¬ near i j → |∫ ω, Y i ω * Y j ω ∂μ - m ^ 2| ≤ D) :
    (∫ ω, |(M : ℝ)⁻¹ * ∑ i, Y i ω - m| ∂μ) ^ 2 ≤ 2 * B ^ 2 * c + D := by
  refine le_trans ?_ (integral_sq_average_sub_le hM hY hB hm near hD0 hc hD)
  have hZ : MemLp (fun ω => (M : ℝ)⁻¹ * ∑ i, Y i ω - m) 2 μ :=
    ((memLp_finsetSum _ fun i _ => MemLp.of_bound (hY i).aestronglyMeasurable B (.of_forall (hB i))).const_mul _).sub
      (memLp_const _)
  have := variance_nonneg (fun ω => |(M : ℝ)⁻¹ * ∑ i, Y i ω - m|) μ
  have hZ' : MemLp (fun ω => |(M : ℝ)⁻¹ * ∑ i, Y i ω - m|) 2 μ := hZ.abs
  rw [variance_eq_sub hZ'] at this
  simpa [sq_abs] using this

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **A weak law of large numbers for functions of blocks.** The variables `W n i` in row `n` have the same law `P n`, which
converges weakly with its second moments. Bounded functions of two of them are nearly uncorrelated, unless the two are near,
and the share of the variables near a given one tends to zero. -/
theorem tendsto_integral_abs_average_sub {M : ℕ → ℕ} (hM : ∀ n, 0 < M n) {W : ∀ n, Fin (M n) → Ω → E}
    (hW : ∀ n i, Measurable (W n i)) {P : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hWP : ∀ n i, μ.map (W n i) = P n) (hP : Tendsto P atTop (𝓝 ν))
    (hP2 : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure E)) (hν2 : Integrable (fun x => ‖x‖ ^ 2) (ν : Measure E))
    (hm : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure E)) atTop (𝓝 (∫ x, ‖x‖ ^ 2 ∂(ν : Measure E))))
    (near : ∀ n, Fin (M n) → Fin (M n) → Prop) [∀ n i j, Decidable (near n i j)] {c D : ℕ → ℝ}
    (hc : ∀ n i, ((Finset.univ.filter (near n i)).card : ℝ) ≤ c n * M n) (hc0 : Tendsto c atTop (𝓝 0))
    (hD0 : ∀ n, 0 ≤ D n) (hDt : Tendsto D atTop (𝓝 0))
    (hD : ∀ n i j, ¬ near n i j → ∀ (f : E → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      |∫ ω, f (W n i ω) * f (W n j ω) ∂μ - (∫ x, f x ∂(P n : Measure E)) ^ 2| ≤ D n * B ^ 2)
    {φ : E → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hφC : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |((M n : ℝ)⁻¹ * ∑ i, φ (W n i ω)) - ∫ x, φ x ∂(ν : Measure E)| ∂μ) atTop (𝓝 0) := by
  have hφi : ∀ Q : ProbabilityMeasure E, Integrable (fun x => ‖x‖ ^ 2) (Q : Measure E) → Integrable φ (Q : Measure E) :=
    fun Q hQ => (((integrable_const (1 : ℝ)).add hQ).const_mul C).mono' hφ.measurable.aestronglyMeasurable
      (.of_forall hφC)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨T, hT0, hTν, hTP⟩ := exists_integral_sq_tail_le hP hP2 hν2 hm (show 0 < ε / (8 * (C + 1)) by positivity)
  have hCε : C * (ε / (8 * (C + 1))) ≤ ε / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set B := C * (1 + T) with hB
  have hB0 : 0 ≤ B := by positivity
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-B) (min B (φ x)))
    (by fun_prop) B fun x => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgB : ∀ x, |g x| ≤ B := fun x => by
    change |max (-B) (min B (φ x))| ≤ B
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hφg : ∀ x, |φ x - g x| ≤ C * max (‖x‖ ^ 2 - T) 0 := fun x => by
    change |φ x - max (-B) (min B (φ x))| ≤ _
    have h0 : 0 ≤ C * max (‖x‖ ^ 2 - T) 0 := mul_nonneg hC (le_max_right _ _)
    have h1 := abs_le.1 (hφC x)
    have h2 : C * (‖x‖ ^ 2 - T) ≤ C * max (‖x‖ ^ 2 - T) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hC
    have h3 : C * (1 + ‖x‖ ^ 2) - B = C * (‖x‖ ^ 2 - T) := by rw [hB]; ring
    rcases le_total B (φ x) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total (-B) (φ x) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]; exact h0
      · rw [max_eq_left h', abs_of_nonpos (by linarith)]; linarith
  have hgt := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hP g
  have hvar : Tendsto (fun n => 2 * B ^ 2 * c n + D n * B ^ 2) atTop (𝓝 0) := by
    simpa using (hc0.const_mul (2 * B ^ 2)).add (hDt.mul_const (B ^ 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hTP.and ((Metric.tendsto_nhds.1 hgt (ε / 8) (by positivity)).and
    (hvar.eventually (gt_mem_nhds (show 0 < (ε / 8) ^ 2 by positivity)))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n (le_of_lt hn)
  have hM0 : (0 : ℝ) < M n := by exact_mod_cast hM n
  have hgW : ∀ i, Integrable (fun ω => g (W n i ω)) μ := fun i =>
    .of_bound (g.continuous.measurable.comp (hW n i)).aestronglyMeasurable B (.of_forall fun ω => hgB _)
  have hmap : ∀ (f : E → ℝ), Measurable f → ∀ i, ∫ ω, f (W n i ω) ∂μ = ∫ x, f x ∂(P n : Measure E) := fun f hf i => by
    rw [← hWP n i, integral_map (hW n i).aemeasurable hf.aestronglyMeasurable]
  -- the bounded part
  have h4 : ∫ ω, |((M n : ℝ)⁻¹ * ∑ i, g (W n i ω)) - ∫ x, g x ∂(P n : Measure E)| ∂μ ≤ ε / 8 := by
    have h5 := sq_integral_abs_average_sub_le (μ := μ) (hM n) (Y := fun i ω => g (W n i ω)) (m := ∫ x, g x ∂(P n : Measure E))
      (fun i => g.continuous.measurable.comp (hW n i)) (fun i ω => hgB _) (hmap g g.continuous.measurable) (near n)
      (mul_nonneg (hD0 n) (sq_nonneg B)) (hc n) fun i j hij => hD n i j hij g B g.continuous.measurable hgB
    exact le_of_sq_le_sq (h5.trans h3.le) (by positivity)
  -- the tails
  have h7 : ∀ Q : ProbabilityMeasure E, Integrable (fun x => ‖x‖ ^ 2) (Q : Measure E) →
      ∫ x, max (‖x‖ ^ 2 - T) 0 ∂(Q : Measure E) ≤ ε / (8 * (C + 1)) → ∫ x, |φ x - g x| ∂(Q : Measure E) ≤ ε / 8 :=
    fun Q hQ h => by
      refine (integral_mono ((hφi Q hQ).sub (g.integrable _)).abs ((integrable_max_sq_norm_sub hQ T).const_mul C) hφg).trans ?_
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left h hC).trans hCε
  have h8 : |∫ x, g x ∂(ν : Measure E) - ∫ x, φ x ∂(ν : Measure E)| ≤ ε / 8 := by
    rw [abs_sub_comm, ← integral_sub (hφi ν hν2) (g.integrable _)]
    exact abs_integral_le_integral_abs.trans (h7 ν hν2 hTν)
  have hφW : ∀ i, Integrable (fun ω => φ (W n i ω)) μ := fun i => by
    have : Integrable φ (μ.map (W n i)) := by rw [hWP]; exact hφi _ (hP2 n)
    exact this.comp_measurable (hW n i)
  have hdi : ∀ i, Integrable (fun ω => |φ (W n i ω) - g (W n i ω)|) μ := fun i => ((hφW i).sub (hgW i)).abs
  have h9 : ∫ ω, (M n : ℝ)⁻¹ * ∑ i, |φ (W n i ω) - g (W n i ω)| ∂μ ≤ ε / 8 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hdi i]
    have e : ∀ i, ∫ ω, |φ (W n i ω) - g (W n i ω)| ∂μ = ∫ x, |φ x - g x| ∂(P n : Measure E) :=
      hmap (fun x => |φ x - g x|) (by fun_prop)
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hM0.ne']
    exact h7 _ (hP2 n) h1
  have h2' : |∫ x, g x ∂(P n : Measure E) - ∫ x, g x ∂(ν : Measure E)| < ε / 8 := h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hI1 : Integrable (fun ω => (M n : ℝ)⁻¹ * ∑ i, |φ (W n i ω) - g (W n i ω)|) μ :=
    (integrable_finsetSum _ fun i _ => hdi i).const_mul _
  have hI2 : Integrable (fun ω => |((M n : ℝ)⁻¹ * ∑ i, g (W n i ω)) - ∫ x, g x ∂(P n : Measure E)|) μ :=
    (((integrable_finsetSum _ fun i _ => hgW i).const_mul _).sub (integrable_const _)).abs
  have hfin : ∫ ω, |((M n : ℝ)⁻¹ * ∑ i, φ (W n i ω)) - ∫ x, φ x ∂(ν : Measure E)| ∂μ ≤
      ∫ ω, ((M n : ℝ)⁻¹ * ∑ i, |φ (W n i ω) - g (W n i ω)| +
        |((M n : ℝ)⁻¹ * ∑ i, g (W n i ω)) - ∫ x, g x ∂(P n : Measure E)| + (ε / 8 + ε / 8)) ∂μ := by
    refine integral_mono (((integrable_finsetSum _ fun i _ => hφW i).const_mul _).sub (integrable_const _)).abs
      ((hI1.add hI2).add (integrable_const _)) fun ω => ?_
    have h10 : |((M n : ℝ)⁻¹ * ∑ i, φ (W n i ω)) - (M n : ℝ)⁻¹ * ∑ i, g (W n i ω)| ≤
        (M n : ℝ)⁻¹ * ∑ i, |φ (W n i ω) - g (W n i ω)| := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hM0)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hM0).le
    have h11 := abs_sub_le ((M n : ℝ)⁻¹ * ∑ i, φ (W n i ω)) ((M n : ℝ)⁻¹ * ∑ i, g (W n i ω)) (∫ x, φ x ∂(ν : Measure E))
    have h12 := abs_sub_le ((M n : ℝ)⁻¹ * ∑ i, g (W n i ω)) (∫ x, g x ∂(P n : Measure E)) (∫ x, φ x ∂(ν : Measure E))
    have h13 := abs_sub_le (∫ x, g x ∂(P n : Measure E)) (∫ x, g x ∂(ν : Measure E)) (∫ x, φ x ∂(ν : Measure E))
    dsimp only
    linarith
  rw [integral_add_add_const hI1 hI2] at hfin
  linarith

end Average

end DependentEmpiricalProcess
