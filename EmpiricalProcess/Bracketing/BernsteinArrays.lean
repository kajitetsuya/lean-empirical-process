/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.BracketingArrays
import EmpiricalProcess.Bracketing.Transport

/-!
# Bernstein maximal inequality for independent arrays

Extension of van der Vaart and Wellner (2023), Lemma 2.2.10, p. 152
and Theorem 2.14.18′, p. 339 to the array convention of §2.11.2, p. 301.
Functions include their deterministic weights. There is no further normalization.
-/

namespace EmpiricalProcess
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- The squared Bernstein functional for the unnormalized sum measure on
the disjoint union of row coordinates (VW 2023, pp. 301, 338). -/
theorem bernsteinFunSq_arrayMeasure (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) :
    bernsteinFunSq (arrayMeasure P) g = ∑ i, bernsteinFunSq (P i) (fun y => g (i,y)) :=
  lintegral_arrayMeasure P (measurable_bernsteinKernel_comp hg).ennreal_ofReal

/-- Quadratic scaling of the array radius for signed weights in the unit ball.
This gives a weighted input to the Bernstein inequality of VW (2023), p. 339.
The weights are inside the summands, including any sample-size normalization. -/
theorem bernsteinFunSq_weighted_array_le (P : Fin m → Measure 𝒳) (w : Fin m → ℝ)
    (hw : ∀ i, |w i| ≤ 1) {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) :
    bernsteinFunSq (arrayMeasure P) (fun p => w p.1 * g p) ≤
      ∑ i, ENNReal.ofReal ((w i)^2) * bernsteinFunSq (P i) (fun y => g (i,y)) := by
  have hm : Measurable fun p : Fin m × 𝒳 => w p.1 * g p :=
    ((measurable_of_finite w).comp measurable_fst).mul hg
  rw [bernsteinFunSq_arrayMeasure P hm]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold bernsteinFunSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := exp_mul_sub_le_sq_mul (abs_nonneg _) (hw i) (abs_nonneg (g (i,y)))
  rw [sq_abs] at h
  simp only [bernsteinKernel, one_mul, abs_mul]
  linarith

private theorem slice_bound (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) {σ : ℝ} (hb : bernsteinFunSq (arrayMeasure P) g ≤ ENNReal.ofReal (σ^2)) :
    (∀ i, bernsteinFunSq (P i) (fun y => g (i,y)) < ⊤) ∧
    (∑ i, (bernsteinFunSq (P i) (fun y => g (i,y))).toReal) ≤ σ^2 := by
  rw [bernsteinFunSq_arrayMeasure P hg] at hb
  have ht := ENNReal.sum_lt_top.mp (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun i => ht i (Finset.mem_univ _), ?_⟩
  rw [← ENNReal.toReal_sum (fun i hi => (ht i hi).ne)]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hb

private theorem arraySq_of_bernstein (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) {σ : ℝ} (hb : bernsteinFunSq (arrayMeasure P) g ≤ ENNReal.ofReal (σ^2)) :
    arraySq P g ≤ σ^2 := by
  obtain ⟨ht,hs⟩ := slice_bound P hg hb
  exact (Finset.sum_le_sum fun i _ =>
    integral_sq_le_bernsteinFunSq (P i) (hg.comp measurable_prodMk_left) (ht i)).trans hs

private theorem lintegral_exp_array_bernstein (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) {σ : ℝ} (hb : bernsteinFunSq (arrayMeasure P) g ≤ ENNReal.ofReal (σ^2))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * arrayProc P g x)) ∂Measure.pi P ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2)) := by
  obtain ⟨ht,hs⟩ := slice_bound P hg hb
  let v i := (bernsteinFunSq (P i) (fun y => g (i,y))).toReal
  have hone (i : Fin m) :
      Integrable (fun y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i))) (P i) ∧
      ∫ y, Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i)) ∂P i ≤ Real.exp (l ^ 2 * v i) := by
    have hv : 0 ≤ v i := ENNReal.toReal_nonneg
    have hB : bernsteinFunSq (P i) (fun y => g (i,y)) ≤ ENNReal.ofReal (Real.sqrt (v i) ^ 2) := by
      rw [Real.sq_sqrt hv, ENNReal.ofReal_toReal (ht i).ne]
    have hh := mgf_le_of_bernstein (P i) (hg.comp measurable_prodMk_left) hB hl0 hl1
    rw [Real.sq_sqrt hv] at hh
    exact ⟨hh.1, hh.2.trans (Real.exp_le_exp.mpr (half_le_self (by positivity)))⟩
  have hexp : ∀ x, Real.exp (l * arrayProc P g x) =
      ∏ i, Real.exp (l * (g (i, x i) - ∫ z, g (i, z) ∂P i)) := by
    intro x
    rw [← Real.exp_sum, arrayProc, Finset.mul_sum]
  simp_rw [hexp]
  have hprod := Integrable.fintype_prod (μ := P)
    (f := fun i y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i))) (fun i => (hone i).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (fun i y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i)))]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs (sq_nonneg l))))
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun i _ => (hone i).2

/-- Unbounded finite-class Bernstein bound in the setting of VW (2023),
Lemma 2.2.10, p. 152, with independent heterogeneous coordinates. -/
theorem lintegral_iSup_arrayProc_le_bernstein {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (g : ι → Fin m × 𝒳 → ℝ)
    (hg : ∀ k, Measurable (g k)) {σ : ℝ} (hσ : 0 < σ)
    (hb : ∀ k, bernsteinFunSq (arrayMeasure P) (g k) ≤ ENNReal.ofReal (σ ^ 2)) :
    ∫⁻ x, (⨆ k, ENNReal.ofReal |arrayProc P (g k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * σ * √(1 + Real.log (Fintype.card ι)) +
        2 * (1 + Real.log (Fintype.card ι))) := by
  have hm : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (lintegral_iSup_abs_le_of_mgf (Measure.pi P) (fun k => arrayProc P (g k))
    (fun k => measurable_arrayProc P (hg k)) hσ one_pos ?_).trans
    (ENNReal.ofReal_le_ofReal (by simpa using bound_le_of_log_two_mul hm hσ one_pos))
  intro t ht ht1 k
  refine ⟨lintegral_exp_array_bernstein P (hg k) (hb k) ht.le ht1, ?_⟩
  have hneg : ∀ x, (-t) * arrayProc P (g k) x = t * arrayProc P (-g k) x := fun x => by
    rw [arrayProc_neg]; ring
  simp_rw [hneg]
  refine lintegral_exp_array_bernstein P (hg k).neg ?_ ht.le ht1
  exact (bernsteinFunSq_neg _ _).le.trans (hb k)

namespace BracketChain

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {H : Set (Fin m × 𝒳 → ℝ)}
  {C : BracketChain H} (t : ℕ → ℝ) {P : Fin m → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]
  {M δ : ℝ}

section ArrayBounds

variable (hF : ∀ f ∈ H, Measurable f ∧ (∀ p, |f p| ≤ M) ∧ arraySq P f ≤ δ ^ 2)
  (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
  (hb : ∀ q i p, |C.l q i p| ≤ M ∧ |C.u q i p| ≤ M)
  (hs : ∀ q i, arraySq P (C.u q i - C.l q i) ≤ (δ / 2 ^ q) ^ 2)


variable (hB : ∀ f ∈ H, bernsteinFunSq (arrayMeasure P) f ≤ ENNReal.ofReal (δ ^ 2))
  (hw : ∀ q i, bernsteinFunSq (arrayMeasure P) (C.u q i - C.l q i) <
    ENNReal.ofReal ((δ / 2 ^ q) ^ 2))

include hF hm hb hs hB hw in
private theorem array_chain_bernstein (hδ : 0 < δ) (ht : ∀ q, 0 < t q)
    (hne : ∀ q, Nonempty (Tup C.N q)) (Q : ℕ) :
    outerLIntegral (Measure.pi P) (arrayProcSup P H) ≤
      ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * (1 + Real.log (Fintype.card (Tup C.N 0))))
      + (ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * (1 + Real.log (Fintype.card (Tup C.N 0))))
        + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * (δ / 2 ^ q) *
            √(1 + Real.log (Fintype.card (Tup C.N q))) +
          2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q)))))
      + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * (δ / 2 ^ (q - 1)) *
            √(1 + Real.log (Fintype.card (Tup C.N q))) +
          2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q))))
      + ENNReal.ofReal (∑ q ∈ Finset.range (Q + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q)
          + 2 * m * t Q) := by
  have hFm : ∀ g ∈ H, Measurable g := fun g hg => (hF g hg).1
  have m0 := measurable_iSup_abs_arrayProc P (C.rep 0) (measurable_rep hFm 0)
  have mB : ∀ q, Measurable fun x : Fin m → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gB t q k) x| := fun q =>
    measurable_iSup_abs_arrayProc P (C.gB t q) (measurable_gB t hm q)
  have mL : ∀ q, Measurable fun x : Fin m → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gL t q k) x| := fun q =>
    measurable_iSup_abs_arrayProc P (C.gL t q) (measurable_gL_of_measurable t hFm hm q)
  have mSB := Finset.measurable_sum (Finset.range (Q + 1)) fun q _ => mB q
  have mSL := Finset.measurable_sum (Finset.Ico 1 (Q + 1)) fun q _ => mL q
  refine (outerLIntegral_le_lintegral (((m0.add mSB).add mSL).add measurable_const)
    fun x => arrayProcSup_le_majorant t hF hm hb hs ht Q x).trans ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ mSL,
    lintegral_add_right _ mSB, lintegral_finsetSum _ fun q _ => mB q,
    lintegral_finsetSum _ fun q _ => mL q, lintegral_const, measure_univ, mul_one]
  have hsplit : ∑ q ∈ Finset.range (Q + 1), ∫⁻ x, (⨆ k : Tup C.N q,
        ENNReal.ofReal |arrayProc P (C.gB t q k) x|) ∂Measure.pi P =
      ∫⁻ x, (⨆ k : Tup C.N 0, ENNReal.ofReal |arrayProc P (C.gB t 0 k) x|) ∂Measure.pi P
        + ∑ q ∈ Finset.Ico 1 (Q + 1), ∫⁻ x, (⨆ k : Tup C.N q,
          ENNReal.ofReal |arrayProc P (C.gB t q k) x|) ∂Measure.pi P := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit]
  have := hne 0
  gcongr with q hq q hq
  · refine lintegral_iSup_arrayProc_le_bernstein P _ (measurable_rep hFm 0) hδ fun k => ?_
    by_cases h : C.Realized 0 k
    · exact hB _ (C.rep_mem h)
    · rw [C.rep_of_not_realized h]
      simp [bernsteinFunSq, bernsteinKernel]
  · refine lintegral_iSup_arrayProc_le_bernstein P _ (measurable_gB t hm 0) hδ fun k => ?_
    unfold gB
    split_ifs with h
    · obtain ⟨f,rfl⟩ := h
      have hw0 := hw 0 (C.cell 0 f)
      rw [pow_zero, div_one] at hw0
      refine (bernsteinFunSq_mono _ fun x => ?_).trans hw0.le
      rw [abs_of_nonneg (C.termB_idx_nonneg t 0 f x)]
      exact (C.termB_idx_le t 0 f x).trans (le_abs_self _)
    · simp [bernsteinFunSq, bernsteinKernel]
  · have := hne q
    exact lintegral_iSup_arrayProc_gB_le t hm hb hs hδ (Finset.mem_Ico.1 hq).1 (ht _)
  · have := hne q
    exact lintegral_iSup_arrayProc_gL_le t hF hm hb hs hδ (ht _)

end ArrayBounds

end BracketChain

private theorem clipped_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (H : Set (Fin m × 𝒳 → ℝ))
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hH : ∀ h ∈ H, Measurable h ∧ (∀ p, |h p| ≤ M) ∧
      bernsteinFun (arrayMeasure P) h ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral (arrayMeasure P) δ H ≠ ⊤) :
    outerLIntegral (Measure.pi P) (arrayProcSup P H) ≤
      ENNReal.ofReal (77 * (bBracketingIntegral (arrayMeasure P) δ H).toReal +
        4 * (bBracketingIntegral (arrayMeasure P) δ H).toReal ^ 2 / δ ^ 2) := by
  rcases Set.eq_empty_or_nonempty H with rfl | ⟨f₀, hf₀⟩
  · refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const fun x => ?_).trans ?_
    · simp [arrayProcSup]
    · simp
  set ν := arrayMeasure P with hν
  have hJ' : bracketingIntegral (BernsteinAdmissible ν) (bernsteinBracketSize ν) δ H ≠ ⊤ := hJ
  let N : ℕ → ℕ := dyadicCount (BernsteinAdmissible ν) (bernsteinBracketSize ν) δ H
  have hcov : ∀ q, ∃ b : Fin (N q) → (Fin m × 𝒳 → ℝ) × (Fin m × 𝒳 → ℝ),
      IsBracketCover (BernsteinAdmissible ν) (bernsteinBracketSize ν) (ENNReal.ofReal (δ / 2 ^ q)) H b :=
    fun q => exists_cover_of_bracketingNumber_ne_top
      (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ' (by positivity))
  choose b hb using hcov
  set cl : ℝ → ℝ := fun v => max (-M) (min v M) with hcl
  have hclb : ∀ v, |cl v| ≤ M := fun v =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclf : ∀ f ∈ H, ∀ p, cl (f p) = f p := fun f hf p => by
    have := abs_le.1 ((hH f hf).2.1 p)
    simp only [hcl]
    rw [min_eq_left this.2, max_eq_right this.1]
  have hclmono : Monotone cl := fun a b hab => max_le_max le_rfl (min_le_min hab le_rfl)
  let C : BracketChain H :=
    ⟨N, fun q i p => cl ((b q i).1 p), fun q i p => cl ((b q i).2 p), fun q f hf => by
      obtain ⟨i, hl, hu⟩ := (hb q).2 f hf
      refine ⟨i, fun p => ?_, fun p => ?_⟩
      · show cl ((b q i).1 p) ≤ f p
        rw [← hclf f hf p]
        exact hclmono (hl p)
      · show f p ≤ cl ((b q i).2 p)
        rw [← hclf f hf p]
        exact hclmono (hu p)⟩
  have hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i) := fun q i =>
    ⟨measurable_const.max (((hb q).1 i).1.1.min measurable_const),
      measurable_const.max (((hb q).1 i).1.2.1.min measurable_const)⟩
  have hbd : ∀ q i p, |C.l q i p| ≤ M ∧ |C.u q i p| ≤ M := fun q i p => ⟨hclb _, hclb _⟩
  have hw : ∀ q i, bernsteinFunSq ν (C.u q i - C.l q i) <
      ENNReal.ofReal ((δ / 2 ^ q) ^ 2) := by
    intro q i
    refine lt_of_le_of_lt (bernsteinFunSq_mono ν fun p => ?_)
      ((bernsteinFun_lt_ofReal_iff ν _ (by positivity)).1 ((hb q).1 i).2.2)
    exact abs_clamp_sub_clamp_le M _ _
  have hs : ∀ q i, arraySq P (C.u q i - C.l q i) ≤ (δ / 2 ^ q) ^ 2 :=
    fun q i => arraySq_of_bernstein P ((hm q i).2.sub (hm q i).1) (hw q i).le
  have hBsq : ∀ f ∈ H, bernsteinFunSq ν f ≤ ENNReal.ofReal (δ ^ 2) :=
    fun f hf => (bernsteinFun_le_ofReal_iff ν f hδ.le).1 (hH f hf).2.2
  have hF : ∀ f ∈ H, Measurable f ∧ (∀ p, |f p| ≤ M) ∧ arraySq P f ≤ δ ^ 2 := fun f hf =>
    ⟨(hH f hf).1, (hH f hf).2.1, arraySq_of_bernstein P (hH f hf).1 (hBsq f hf)⟩
  have hne : ∀ q, Nonempty (Tup C.N q) := fun q => ⟨C.idx q ⟨f₀, hf₀⟩⟩
  have hcard : ∀ q, Fintype.card (Tup C.N q) =
      dyadicProd (BernsteinAdmissible ν) (bernsteinBracketSize ν) δ H q := fun q => by
    rw [Tup.card]; exact Fin.prod_univ_eq_prod_range N (q + 1)
  set Mq := dyadicProd (BernsteinAdmissible ν) (bernsteinBracketSize ν) δ H with hMq
  set J := (bBracketingIntegral ν δ H).toReal with hJdef
  have hL1 : ∀ q, 1 ≤ entropyLog (Mq q) := fun q => one_le_entropyLog _
  have hsL1 : ∀ q, 1 ≤ √(entropyLog (Mq q)) := fun q => by
    rw [Real.one_le_sqrt]; exact hL1 q
  have hsL : ∀ q, 0 < √(entropyLog (Mq q)) := fun q => zero_lt_one.trans_le (hsL1 q)
  let t : ℕ → ℝ := fun q => (δ / 2 ^ q) / √(entropyLog (Mq (q + 1)))
  have ht : ∀ q, 0 < t q := fun q => by
    have := hsL (q + 1)
    show 0 < (δ / 2 ^ q) / √(entropyLog (Mq (q + 1)))
    positivity
  have hmain := BracketChain.array_chain_bernstein t hF hm hbd hs hBsq hw hδ ht hne
    (m + 1)
  have hE : ∀ k : ℕ, 1 + Real.log (k : ℝ) = entropyLog k := fun k => rfl
  simp only [hcard, hE] at hmain
  refine hmain.trans ?_
  have hthr : ∀ r, 2 * t r * entropyLog (Mq (r + 1)) =
      2 * (δ / 2 ^ r * √(entropyLog (Mq (r + 1)))) := by
    intro r
    show 2 * ((δ / 2 ^ r) / √(entropyLog (Mq (r + 1)))) * entropyLog (Mq (r + 1)) = _
    calc 2 * ((δ / 2 ^ r) / √(entropyLog (Mq (r + 1)))) * entropyLog (Mq (r + 1))
        = 2 * (δ / 2 ^ r * (entropyLog (Mq (r + 1)) / √(entropyLog (Mq (r + 1))))) := by ring
      _ = 2 * (δ / 2 ^ r * √(entropyLog (Mq (r + 1)))) := by rw [Real.div_sqrt]
  have hhalf : ∀ r, δ / 2 ^ r = 2 * (δ / 2 ^ (r + 1)) := fun r => by
    rw [pow_succ]; field_simp
  have hB : ∀ q ∈ Finset.Ico 1 (m + 1 + 1), 2 * (δ / 2 ^ q) * √(entropyLog (Mq q)) +
      2 * t (q - 1) * entropyLog (Mq q) ≤ 6 * (δ / 2 ^ q * √(entropyLog (Mq q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hthr r, hhalf r]
    have : 0 ≤ δ / 2 ^ (r + 1) * √(entropyLog (Mq (r + 1))) := by positivity
    linarith
  have hL : ∀ q ∈ Finset.Ico 1 (m + 1 + 1), 2 * (δ / 2 ^ (q - 1)) * √(entropyLog (Mq q)) +
      2 * t (q - 1) * entropyLog (Mq q) ≤ 8 * (δ / 2 ^ q * √(entropyLog (Mq q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hthr r, hhalf r]
    have : 0 ≤ δ / 2 ^ (r + 1) * √(entropyLog (Mq (r + 1))) := by positivity
    linarith
  have hc : ∑ q ∈ Finset.range (m + 1 + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q)
      + 2 * m * t (m + 1) ≤
      2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ := by
    have h1 : ∑ q ∈ Finset.range (m + 1 + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q) =
        2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := hsL (q + 1)
      show 2 * ((δ / 2 ^ q) ^ 2 / ((δ / 2 ^ q) / √(entropyLog (Mq (q + 1))))) = _
      field_simp
    rw [h1]
    have h2 := two_mul_natCast_mul_thr_le (m := m) hδ (hsL1 (m + 1 + 1))
    have h3 : 2 * (m : ℝ) * t (m + 1) =
        2 * (m : ℝ) * (δ / 2 ^ (m + 1) / √(entropyLog (Mq (m + 1 + 1)))) := rfl
    linarith
  calc _ ≤ ENNReal.ofReal (2 * δ * √(entropyLog (Mq 0)) + 2 * entropyLog (Mq 0)) +
        (ENNReal.ofReal (2 * δ * √(entropyLog (Mq 0)) + 2 * entropyLog (Mq 0)) +
          ∑ q ∈ Finset.Ico 1 (m + 1 + 1),
            ENNReal.ofReal (6 * (δ / 2 ^ q * √(entropyLog (Mq q))))) +
        ∑ q ∈ Finset.Ico 1 (m + 1 + 1),
          ENNReal.ofReal (8 * (δ / 2 ^ q * √(entropyLog (Mq q)))) +
        ENNReal.ofReal (2 * ∑ q ∈ Finset.range (m + 1 + 1),
          δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ) := by
        gcongr with q hq q hq
        · exact hB q hq
        · exact hL q hq
    _ = ENNReal.ofReal ((2 * δ * √(entropyLog (Mq 0)) + 2 * entropyLog (Mq 0)) +
        ((2 * δ * √(entropyLog (Mq 0)) + 2 * entropyLog (Mq 0)) +
          6 * ∑ q ∈ Finset.Ico 1 (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq q))) +
        8 * ∑ q ∈ Finset.Ico 1 (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq q)) +
        (2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ)) := by
        have hl0 := hL1 0
        rw [Finset.mul_sum _ _ (6 : ℝ), Finset.mul_sum _ _ (8 : ℝ),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hS := sum_dyadic_prod_entropy_le hδ hJ' (m + 1)
        have hS' := sum_Ico_dyadic_prod_entropy_le_half (adm := BernsteinAdmissible ν)
          (size := bernsteinBracketSize ν) hδ.le H (m + 1)
        have hF4 := mul_sqrt_entropyLog_dyadicCount_zero_le hδ hJ'
        have hδJ := le_toReal_bracketingIntegral (adm := BernsteinAdmissible ν)
          (size := bernsteinBracketSize ν) δ hJ'
        have hM0 : Mq 0 = dyadicCount (BernsteinAdmissible ν) (bernsteinBracketSize ν) δ H 0 := by
          simp [hMq, dyadicProd]
        rw [← hM0] at hF4
        rw [← hMq] at hS hS'
        change _ ≤ J at hF4 hδJ
        change _ ≤ 8 * J at hS
        have hl0 : 0 ≤ entropyLog (Mq 0) := zero_le_one.trans (hL1 0)
        have hsq : √(entropyLog (Mq 0)) ^ 2 = entropyLog (Mq 0) := Real.sq_sqrt hl0
        have hds : 0 ≤ δ * √(entropyLog (Mq 0)) := by positivity
        have hL0 : entropyLog (Mq 0) ≤ J ^ 2 / δ ^ 2 := by
          have hsq' : (δ * √(entropyLog (Mq 0))) ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ hds hF4 2
          rw [mul_pow, hsq] at hsq'
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [mul_div_assoc]
        nlinarith

private noncomputable def clipRow (n : ℕ) (f : Fin m × 𝒳 → ℝ) (p : Fin m × 𝒳) :=
  max (-((n : ℝ) + 1)) (min (f p) ((n : ℝ) + 1))

omit [MeasurableSpace 𝒳] in
private theorem clipRow_abs (n : ℕ) (f : Fin m × 𝒳 → ℝ) (p : Fin m × 𝒳) :
    |clipRow n f p| ≤ |f p| := by
  have h := abs_clamp_sub_clamp_le ((n : ℝ) + 1) (f p) 0
  simpa only [clipRow, min_eq_left (by positivity : (0:ℝ) ≤ n + 1),
    max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n:ℝ) + 1) ≤ 0), sub_zero] using h

private theorem clipRow_measurable (n : ℕ) {f : Fin m × 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (clipRow n f) := measurable_const.max (hf.min measurable_const)

private theorem clipRow_integral (ν : Measure (Fin m × 𝒳)) (n : ℕ) (δ : ℝ)
    (H : Set (Fin m × 𝒳 → ℝ)) :
    bBracketingIntegral ν δ (clipRow n '' H) ≤ bBracketingIntegral ν δ H := by
  have mono (f g : Fin m × 𝒳 → ℝ) (h : f ≤ g) : clipRow n f ≤ clipRow n g :=
    fun p => max_le_max le_rfl (min_le_min (h p) le_rfl)
  have bn (f : Fin m × 𝒳 → ℝ) : bernsteinFun ν (clipRow n f) ≤ bernsteinFun ν f :=
    ENNReal.rpow_le_rpow (bernsteinFunSq_mono ν (clipRow_abs n f)) (by norm_num)
  refine lintegral_mono fun ε => entropyIntegrand_mono
    (bracketingNumber_le_of_map (fun a b => (clipRow n a, clipRow n b)) ?_ ?_)
  · intro a b ha hab hsize
    refine ⟨⟨clipRow_measurable n ha.1, clipRow_measurable n ha.2.1,
      (bn a).trans_lt ha.2.2.1, (bn b).trans_lt ha.2.2.2⟩, mono a b hab,
      lt_of_le_of_lt ?_ hsize⟩
    exact ENNReal.rpow_le_rpow (bernsteinFunSq_mono ν fun p =>
      abs_clamp_sub_clamp_le ((n : ℝ) + 1) (b p) (a p)) (by norm_num)
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,fun a b _ h1 h2 => ⟨mono _ _ h1, mono _ _ h2⟩⟩

omit [MeasurableSpace 𝒳] in
private theorem tendsto_clipRow (f : Fin m × 𝒳 → ℝ) (p : Fin m × 𝒳) :
    Tendsto (fun n => clipRow n f p) atTop (𝓝 (f p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f p|)] with n hn
  have h := abs_le.mp (show |f p| ≤ (n : ℝ) + 1 by linarith)
  exact (show clipRow n f p = f p by rw [clipRow, min_eq_left h.2, max_eq_right h.1]).symm

private theorem tendsto_arrayProc_clipRow (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {f : Fin m × 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hb : bernsteinFunSq (arrayMeasure P) f ≤ ENNReal.ofReal (δ ^ 2))
    (x : Fin m → 𝒳) :
    Tendsto (fun n => arrayProc P (clipRow n f) x) atTop (𝓝 (arrayProc P f x)) := by
  refine tendsto_finsetSum _ fun i _ => (tendsto_clipRow f (i, x i)).sub ?_
  have hi := integrable_of_bernsteinFunSq_lt_top (P i)
    (hf.comp measurable_prodMk_left) ((slice_bound P hf hb).1 i)
  exact tendsto_integral_of_dominated_convergence (fun y => |f (i,y)|)
    (fun n => ((clipRow_measurable n hf).comp measurable_prodMk_left).aestronglyMeasurable)
    hi.abs (fun n => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact clipRow_abs n f (i,y))
    (ae_of_all _ fun y => tendsto_clipRow f (i,y))

/-- Independent, non-identically distributed version of VW (2023), Theorem 2.14.18′,
p. 339, with the unnormalized sum of §2.11.2, p. 301. The squared functional sums
the coordinate kernels. No uniform pointwise bound is assumed. -/
theorem outerLIntegral_arrayProcSup_le_bernstein (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] (H : Set (Fin m × 𝒳 → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hH : ∀ h ∈ H, Measurable h ∧ bernsteinFun (arrayMeasure P) h ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral (arrayMeasure P) δ H ≠ ⊤) :
    outerLIntegral (Measure.pi P) (arrayProcSup P H) ≤
      ENNReal.ofReal (77 * (bBracketingIntegral (arrayMeasure P) δ H).toReal +
        4 * (bBracketingIntegral (arrayMeasure P) δ H).toReal ^ 2 / δ ^ 2) := by
  let ν := arrayMeasure P
  let U (n : ℕ) := measurableCover (Measure.pi P) (arrayProcSup P (clipRow n '' H))
  have hm : ∀ n, Measurable (U n) := fun _ => measurable_measurableCover _ _
  refine (outerLIntegral_le_lintegral (Measurable.liminf hm) ?_).trans
    ((lintegral_liminf_le hm).trans ?_)
  · intro x
    refine iSup₂_le fun f hf => ?_
    have hh := (bernsteinFun_le_ofReal_iff ν f hδ.le).mp (hH f hf).2
    have ht := (tendsto_arrayProc_clipRow P (hH f hf).1 hh x).abs
    have he := (ENNReal.continuous_ofReal.tendsto _).comp ht
    rw [← he.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      le_trans (le_iSup₂_of_le (clipRow n f) ⟨f,hf,rfl⟩ le_rfl)
        (le_measurableCover (Measure.pi P) (arrayProcSup P (clipRow n '' H)) x))
  · refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨n,hn⟩ := hc.exists
    refine hn.trans ?_
    unfold U
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    have hle := clipRow_integral ν n δ H
    refine (clipped_bound P _ (M := (n : ℝ)+1) (by positivity) hδ ?_
      (ne_top_of_le_ne_top hJ hle)).trans ?_
    · rintro _ ⟨f,hf,rfl⟩
      refine ⟨clipRow_measurable n (hH f hf).1, fun p => ?_, ?_⟩
      · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (min_le_right _ _)⟩
      · exact (ENNReal.rpow_le_rpow (bernsteinFunSq_mono ν (clipRow_abs n f))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (hH f hf).2
    · have hj := ENNReal.toReal_mono hJ hle
      gcongr

end EmpiricalProcess
