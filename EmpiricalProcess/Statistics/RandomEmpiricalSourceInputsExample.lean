/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSourceInputs
import EmpiricalProcess.Probability.KleinRio
import EmpiricalProcess.Maximal.UniformEntropyMore

/-!
# A Donsker union with unbounded means and an infinite early second-moment supremum

The literal Lemma 3.13.12 frontend is applied to fair Boolean observations. The
original uncountable union consists of `c + b h`, `c > 0`, `|b| ≤ 1`, where `h`
is the nonconstant true-indicator. It contains no zero, has unbounded means and
no finite envelope, but is Donsker because the empirical process removes constants.

The initial class is the WHOLE union; subsequent classes are the singleton
`(1 + h)/(n+1)`. Its initial second-moment supremum is infinite. The source limit
and the original empirical conclusion are derived, not supplied as hypotheses.
-/

namespace EmpiricalProcess.RandomEmpiricalSourceInputsBool

open MeasureTheory ProbabilityTheory Filter Topology Set RandomEmpiricalSourceInputs
open scoped ENNReal NNReal

/-- The actual nonconstant Boolean observation. -/
def indicator (z : Bool) : ℝ := if z then 1 else 0

/-- An unrestricted positive constant shift of a bounded indicator coefficient. -/
noncomputable def shifted (c b : ℝ) (z : Bool) : ℝ := c + b * indicator z

/-- The ORIGINAL class, including all positive constants. -/
def shiftClass : Set (Bool → ℝ) :=
  {f | ∃ c b : ℝ, 0 < c ∧ |b| ≤ 1 ∧ f = shifted c b}

/-- The actual shrinking function, equal to `(1+h)/(n+1)`. -/
noncomputable def shrinking (n : ℕ) (z : Bool) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * (1 + indicator z)

/-- The whole class at zero, followed by actual shrinking singleton classes. -/
noncomputable def classes (n : ℕ) : Set (Bool → ℝ) :=
  if n = 0 then shiftClass else {shrinking n}

private theorem memLp_indicator : MemLp indicator 2 KleinRio.fairCoin := by
  apply MemLp.of_bound (measurable_of_countable indicator).aestronglyMeasurable 1
  exact ae_of_all _ fun z => by cases z <;> norm_num [indicator]

/-- The actual original class is Donsker. The constant shifts are NOT bounded;
the public linear-image owner requires only bounded coefficients of the base class. -/
theorem isDonsker_shiftClass : IsDonsker KleinRio.fairCoin shiftClass := by
  have hD := isDonsker_singleton (measurable_of_countable indicator) memLp_indicator
  let a : shiftClass → Fin 1 → ℝ := fun f _ => f.1 true - f.1 false
  let h : shiftClass → Fin 1 → ({indicator} : Set (Bool → ℝ)) :=
    fun _ _ => ⟨indicator, mem_singleton indicator⟩
  let c : shiftClass → ℝ := fun f => f.1 false
  have ha : ∀ f j, |a f j| ≤ 1 := by
    intro f j
    obtain ⟨c₀, b₀, _, hb, he⟩ := f.2
    dsimp [a]
    rw [he]
    simpa [shifted, indicator] using hb
  refine hD.linearImage a h c ha (fun _ _ => memLp_indicator.integrable one_le_two) ?_
  intro f z
  cases z <;> simp [a, h, c, indicator]

/-- The original class is uncountable, by its distinct positive constant functions. -/
theorem shiftClass_uncountable : ¬ shiftClass.Countable := by
  intro hc
  let e : ℝ → shiftClass := fun r =>
    ⟨shifted (Real.exp r) 0, ⟨Real.exp r, 0, Real.exp_pos r, by simp, rfl⟩⟩
  have he : Function.Injective e := by
    intro r s hrs
    have h := congrArg (fun f : shiftClass => f.1 false) hrs
    exact Real.exp_injective (by simpa [e, shifted, indicator] using h)
  let : Countable shiftClass := hc.to_subtype
  let : Countable ℝ := he.countable
  have hI : (Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.1 inferInstance
  have hbad := Cardinal.Real.Icc_countable_iff.1 hI
  norm_num at hbad

/-- Zero is absent from the ORIGINAL union. -/
theorem zero_not_mem_shiftClass : (0 : Bool → ℝ) ∉ shiftClass := by
  rintro ⟨c, b, hc, _, he⟩
  have h := congrFun he false
  have hz : c = 0 := by simpa [shifted, indicator] using h.symm
  exact hc.ne' hz

private theorem integral_shifted (c b : ℝ) :
    (∫ z, shifted c b z ∂KleinRio.fairCoin) = c + b / 2 := by
  rw [KleinRio.integral_fairCoin]
  simp only [shifted, indicator, Bool.false_eq_true, ite_false, ite_true, mul_one,
    mul_zero, add_zero]
  ring

/-- No global bound on the ORIGINAL means can be used as a client hypothesis. -/
theorem unbounded_means : ∀ M : ℝ, ∃ f ∈ shiftClass,
    M < |∫ z, f z ∂KleinRio.fairCoin| := by
  intro M
  refine ⟨shifted (|M| + 1) 0, ⟨|M| + 1, 0, by positivity, by simp, rfl⟩, ?_⟩
  rw [integral_shifted]
  simp only [zero_div, add_zero, abs_of_pos (show 0 < |M| + 1 by positivity)]
  linarith [le_abs_self M]

/-- There is not even a finite pointwise real envelope of the ORIGINAL class. -/
theorem no_finite_envelope : ¬ ∃ G : Bool → ℝ, ∀ f ∈ shiftClass, ∀ z, |f z| ≤ G z := by
  rintro ⟨G, hG⟩
  have h := hG (shifted (|G false| + 1) 0)
    ⟨|G false| + 1, 0, by positivity, by simp, rfl⟩ false
  simp only [shifted, zero_mul, add_zero,
    abs_of_pos (show 0 < |G false| + 1 by positivity)] at h
  linarith [le_abs_self (G false)]

private theorem shrinking_mem (n : ℕ) : shrinking n ∈ shiftClass := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨((n : ℝ) + 1)⁻¹, ((n : ℝ) + 1)⁻¹, inv_pos.2 hp, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.2 hp)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · funext z
    simp only [shrinking, shifted]
    ring

/-- The source union is EXACTLY the full unbounded-shift class, not a smaller surrogate. -/
theorem iUnion_classes : (⋃ n, classes n) = shiftClass := by
  apply subset_antisymm
  · intro f hf
    obtain ⟨n, hn⟩ := mem_iUnion.1 hf
    by_cases h0 : n = 0
    · simpa only [classes, ite_eq_left h0] using hn
    · rw [classes, ite_eq_right h0, mem_singleton_iff] at hn
      rw [hn]
      exact shrinking_mem n
  · intro f hf
    refine mem_iUnion.2 ⟨0, ?_⟩
    change f ∈ shiftClass
    exact hf

private theorem lintegral_square (f : Bool → ℝ) :
    (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂KleinRio.fairCoin) =
      ENNReal.ofReal ((f true ^ 2 + f false ^ 2) / 2) := by
  have hi : Integrable (fun z => f z ^ 2) KleinRio.fairCoin := Integrable.of_finite
  calc
    _ = eLpNorm f 2 KleinRio.fairCoin ^ 2 :=
      (eLpNorm_two_sq_eq_lintegral (measurable_of_countable f).aestronglyMeasurable).symm
    _ = eLpNorm f 2 KleinRio.fairCoin ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
    _ = ENNReal.ofReal (∫ z, f z ^ 2 ∂KleinRio.fairCoin) :=
      eLpNorm_rpow_two_eq_ofReal_integral (measurable_of_countable f) hi
    _ = _ := by rw [KleinRio.integral_fairCoin]

/-- The actual extended second moment of each shrinking member. -/
theorem lintegral_square_shrinking (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (shrinking n z ^ 2) ∂KleinRio.fairCoin) =
      ENNReal.ofReal ((5 / 2 : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2) := by
  rw [lintegral_square]
  congr 1
  simp only [shrinking, indicator, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The SOURCE supremum at the initial index is infinity, although each member is proper. -/
theorem squareMomentSup_zero :
    (⨆ f ∈ classes 0, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂KleinRio.fairCoin) = ⊤ := by
  apply le_antisymm le_top
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun m => ?_
  let f := shifted ((m : ℝ) + 1) 0
  have hf : f ∈ classes 0 := by
    change f ∈ shiftClass
    exact ⟨(m : ℝ) + 1, 0, by positivity, by simp, rfl⟩
  have he : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂KleinRio.fairCoin) =
      ENNReal.ofReal (((m : ℝ) + 1) ^ 2) := by
    simp only [f, shifted, zero_mul, add_zero]
    rw [lintegral_const, measure_univ, mul_one]
  have hm : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hle : (m : ℝ≥0∞) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ 2) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hm
  exact hle.trans (he.symm.le.trans (le_iSup₂_of_le f hf le_rfl))

/-- All population second-moment hypotheses of the NEW source theorem are derived. -/
theorem tendsto_squareMomentSup :
    Tendsto (fun n => ⨆ f ∈ classes n,
      ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂KleinRio.fairCoin) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hi := (tendsto_inv_atTop_zero.comp hn).pow 2
  have h := ENNReal.tendsto_ofReal (hi.const_mul (5 / 2 : ℝ))
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : n ≠ 0 := by omega
  simp only [classes, ite_eq_right h0, iSup_singleton, lintegral_square_shrinking,
    Function.comp_apply]

/-- The NEW ANY-iid source frontend is actually invoked for the canonical fair sample. -/
theorem tendsto_measure_sup_classes {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw KleinRio.fairCoin {ω | ∃ f ∈ classes n,
      x < |empProc KleinRio.fairCoin f (fun i : Fin n => canonSample i ω)|})
      atTop (𝓝 0) := by
  apply tendsto_measure_sup_empProc_of_isDonsker_union_iid KleinRio.fairCoin
    (canonLaw KleinRio.fairCoin) measurable_canonSample (iIndepFun_canonSample _)
    (map_canonSample _) (fun n f _ => measurable_of_countable f)
  · rw [iUnion_classes]
    exact isDonsker_shiftClass
  · exact tendsto_squareMomentSup
  · exact hx

/-- The ORIGINAL signed process is nonconstant already at n1. -/
theorem empProc_one (ω : ℕ → Bool) :
    empProc KleinRio.fairCoin (shrinking 1) (fun i : Fin 1 => canonSample i ω) =
      if ω 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
  rw [empProc, KleinRio.integral_fairCoin]
  cases h : ω 0 <;> norm_num [shrinking, indicator, Fin.sum_univ_one, canonSample, h]

private theorem measure_first (b : Bool) :
    canonLaw KleinRio.fairCoin {ω | ω 0 = b} = 1 / 2 := by
  have he := Measure.map_apply (μ := canonLaw KleinRio.fairCoin)
    (measurable_canonSample 0) (measurableSet_singleton b)
  rw [map_canonSample KleinRio.fairCoin 0] at he
  change KleinRio.fairCoin {b} = canonLaw KleinRio.fairCoin {ω | ω 0 = b} at he
  rw [← he]
  cases b <;> simp [KleinRio.fairCoin]

/-- Both nonzero original n1 values have probability one half. -/
theorem measure_empProc_one_pos_neg :
    canonLaw KleinRio.fairCoin {ω | empProc KleinRio.fairCoin (shrinking 1)
      (fun i : Fin 1 => canonSample i ω) = (1 / 4 : ℝ)} = 1 / 2 ∧
    canonLaw KleinRio.fairCoin {ω | empProc KleinRio.fairCoin (shrinking 1)
      (fun i : Fin 1 => canonSample i ω) = -(1 / 4 : ℝ)} = 1 / 2 := by
  constructor
  · convert measure_first true using 1
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [empProc_one ω]
    cases ω 0 <;> norm_num
  · convert measure_first false using 1
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [empProc_one ω]
    cases ω 0 <;> norm_num

end EmpiricalProcess.RandomEmpiricalSourceInputsBool
