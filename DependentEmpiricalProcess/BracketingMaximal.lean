/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.Chain
import DependentEmpiricalProcess.Clip
import EmpiricalProcess.Bracketing.EntropySums
import EmpiricalProcess.Bracketing.L2Aux

/-!
# Maximal inequality with bracketing for absolutely regular sequences

* `betaBracketingIntegral`: the bracketing integral for the norm of Doukhan, Massart, and Rio.
* `exists_cells_majorant`: a class with a finite bracketing integral has finitely many cells such that the oscillation
  of the empirical process within the cells is bounded by the bracketing integral, plus a term from the part of
  finitely many functions above a level that grows with the sample size. No stationarity is assumed.
* `exists_cells_eventually_measure_le`: the oscillation within the cells of a fine enough finite partition is asymptotically
  small, for variables with the same distribution.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- Brackets with measurable endpoints. -/
def MeasurableBracket (l u : 𝒳 → ℝ) : Prop := Measurable l ∧ Measurable u

/-- The size of a bracket: the largest norm of `u - l` under the distributions `P i`. -/
noncomputable def betaBracketSize {ι : Type*} (P : ι → Measure 𝒳) (b : ℕ → ℝ) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  ⨆ i, betaNorm (P i) b (u - l)

/-- The bracketing integral for the norm of Doukhan, Massart, and Rio. -/
noncomputable def betaBracketingIntegral {ι : Type*} (P : ι → Measure 𝒳) (b : ℕ → ℝ) (δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegral MeasurableBracket (betaBracketSize P b) δ F

variable [IsProbabilityMeasure μ]

/-- **Maximal inequality along a chain of brackets**, for a family of absolutely regular sequences with the same mixing
rate. The brackets at level `q` have the norm at most `δ / 2 ^ q` for all sequences, and their numbers are the bracketing
numbers for some notion of size. Neither the cells nor the constants depend on the sequence or on the sample size. -/
theorem exists_cells_majorant_of_chain {κ : Type*} {Ω : κ → Type*} {mΩ : ∀ s, MeasurableSpace (Ω s)}
    {μ : ∀ s, Measure (Ω s)} [∀ s, IsProbabilityMeasure (μ s)] {𝒢 ℱ : ∀ s, ℕ → MeasurableSpace (Ω s)}
    {X : ∀ s, ℕ → Ω s → 𝒳} (hX : ∀ s, IsAbsolutelyRegular (μ s) (𝒢 s) (ℱ s) (X s) b) (hne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) {δ : ℝ} (hδ : 0 < δ) {size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞}
    (hJ' : bracketingIntegral MeasurableBracket size δ F ≠ ∞) (C : BracketChain F)
    (hCN : C.N = dyadicCount MeasurableBracket size δ F) (hCm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    (hCs : ∀ s q j i, betaNormSq ((μ s).map (X s i)) b (C.u q j - C.l q j) ≤ ENNReal.ofReal ((δ / 2 ^ q) ^ 2)) :
    ∃ (m : ℕ) (cell : F → Fin m) (rep : F → F) (L : ℝ), (∀ f g, cell f = cell g → rep f = rep g) ∧
      (∀ f s i, Integrable (fun ω => f.1 (X s i ω) - (rep f).1 (X s i ω)) (μ s)) ∧ 1 ≤ L ∧
      ∀ s n r, IsBlockLength b L n r → ∃ Ψ : Ω s → ℝ≥0∞, Measurable Ψ ∧
        (∀ (f : F) ω, ‖centeredSum (μ s) (X s) n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (880 * √n * (bracketingIntegral MeasurableBracket size δ F).toReal) +
          2 * ∑ k, ∑ i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |(C.u 0 k - C.l 0 k) x|},
            ‖(C.u 0 k - C.l 0 k) x‖ₑ ∂((μ s).map (X s i)) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  have hcard : ∀ q, Fintype.card (Tup C.N q) = dyadicProd MeasurableBracket size δ F q :=
    fun q => by
      rw [Tup.card, Fin.prod_univ_eq_prod_range C.N (q + 1), hCN]; rfl
  set M := dyadicProd MeasurableBracket size δ F with hM
  have hNpos : ∀ q, 1 ≤ dyadicCount MeasurableBracket size δ F q := fun q => by
    rw [← hCN]; exact Fin.pos (C.cell q ⟨f₀, hf₀⟩)
  have hMpos : ∀ q, 1 ≤ M q := fun q => Finset.one_le_prod fun p _ => hNpos p
  have hMm : Monotone M := monotone_nat_of_le_succ fun q => by
    have : M (q + 1) = M q * dyadicCount MeasurableBracket size δ F (q + 1) := Finset.prod_range_succ _ _
    rw [this]; exact Nat.le_mul_of_pos_right _ (hNpos _)
  let L : ℕ → ℝ := fun q => 2 * entropyLog (M q)
  have hLm : Monotone L := fun p q hpq => by
    have h1 : (0 : ℝ) < M p := by exact_mod_cast hMpos p
    have h2 : (M p : ℝ) ≤ M q := by exact_mod_cast hMm hpq
    have := Real.log_le_log h1 h2
    simp only [L, entropyLog]; linarith
  have hL : ∀ q, 1 + Real.log (2 * Fintype.card (Tup C.N q)) ≤ L q := fun q => by
    have h1 : (1 : ℝ) ≤ M q := by exact_mod_cast hMpos q
    rw [hcard, Real.log_mul two_ne_zero (by linarith)]
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have := Real.log_nonneg h1
    simp only [L, entropyLog]; linarith
  have hL1 : ∀ q, 1 ≤ L q := fun q => by have := one_le_entropyLog (M q); simp only [L]; linarith
  let e := Fintype.equivFin (Tup C.N 0)
  have hwi : ∀ (f : F) s i, Integrable (fun ω => f.1 (X s i ω) - (C.projF 0 f).1 (X s i ω)) (μ s) := fun f s i => by
    have : IsProbabilityMeasure ((μ s).map (X s i)) :=
      (Measure.isProbabilityMeasure_map_iff ((hX s).measurable i).aemeasurable).2 inferInstance
    have hm : Measurable fun x => f.1 x - (C.projF 0 f).1 x := (hFm _ f.2).sub (hFm _ (C.projF 0 f).2)
    have h1 : betaNorm ((μ s).map (X s i)) b (fun x => f.1 x - (C.projF 0 f).1 x) ≤ ENNReal.ofReal (δ / 2 ^ 0) := by
      refine (betaNorm_mono_ae (.of_forall fun x => ?_)).trans
        ((betaNorm_le_ofReal_iff (by positivity)).2 (hCs s 0 (C.cell 0 f) i))
      have h2 := C.abs_sub_proj_le 0 f x
      rw [C.proj_eq_projF] at h2
      exact h2.trans ((C.width_idx_le 0 f x).trans (le_abs_self _))
    exact ((memLp_two_of_betaNorm_ne_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).integrable
      one_le_two).comp_measurable ((hX s).measurable i)
  refine ⟨_, fun f => e (C.idx 0 f), C.projF 0, L 1, fun f g hfg => ?_, hwi, hL1 1, fun s n r hr => ?_⟩
  · have h1 : C.idx 0 f = C.idx 0 g := e.injective hfg
    refine Subtype.ext ?_
    rw [← C.proj_eq_projF, ← C.proj_eq_projF, C.proj_eq_rep, C.proj_eq_rep, h1]
  have hn1 : 1 ≤ n := hr.one_le.trans hr.le_nat
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn0
  have hex : ∀ q, ∃ r', IsBlockLength b (L q) n r' ∧ (q = 1 → r' = r) := fun q => by
    by_cases hq : q = 1
    · subst hq; exact ⟨r, hr, fun _ => rfl⟩
    · obtain ⟨r', hr'⟩ := exists_isBlockLength (hX s).rate_le_one (hL1 q) hn1
      exact ⟨r', hr', fun h => absurd h hq⟩
  choose ρ hρ hρ1 using hex
  -- the number of levels
  obtain ⟨Q, hQ⟩ := pow_unbounded_of_one_lt (√(n : ℝ)) (one_lt_two (α := ℝ))
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_chain_bound (C := C) (hX s) ⟨f₀, hf₀⟩ hFm hCm (s := fun q => δ / 2 ^ q)
    (fun q => by positivity) (hCs s) hL hLm hρ Q
  refine ⟨Ψ, h1, fun f ω => ?_, h3.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)⟩
  · have := h2 f ω
    rwa [C.proj_eq_projF] at this
  · set J := (bracketingIntegral MeasurableBracket size δ F).toReal with hJr
    have hδJ : δ ≤ J := le_toReal_bracketingIntegral δ hJ'
    have h4 := sum_dyadic_prod_entropy_le hδ hJ' Q
    have h5 : ∑ q ∈ Finset.range (Q + 1), δ / 2 ^ q * √(n * L (q + 1)) =
        √2 * √n * ∑ q ∈ Finset.range (Q + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [L]
      rw [show (n : ℝ) * (2 * entropyLog (M (q + 1))) = 2 * n * entropyLog (M (q + 1)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      ring
    have h6 : (n : ℝ) * (δ / 2 ^ Q) ≤ √n * δ := by
      have h7 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (by positivity)).symm
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc (n : ℝ) * δ = √n * δ * √n := by rw [mul_right_comm, ← h7]
        _ ≤ √n * δ * 2 ^ Q := mul_le_mul_of_nonneg_left hQ.le (by positivity)
    have h8 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hJ0 : 0 ≤ J := hδ.le.trans hδJ
    have h9 : ∑ q ∈ Finset.range (Q + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) ≤ 8 * J := h4
    change 73 * ∑ q ∈ Finset.range (Q + 1), δ / 2 ^ q * √(n * L (q + 1)) + 2 * (n * (δ / 2 ^ Q)) ≤ 880 * √n * J
    rw [h5]
    have h10 : √2 * √n * ∑ q ∈ Finset.range (Q + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) ≤
        3 / 2 * √n * (8 * J) := by gcongr
    have h11 : √n * δ ≤ √n * J := by gcongr
    nlinarith [mul_nonneg (zero_le_one.trans hsn) hJ0]
  · rw [hρ1 1 rfl]
    simp only [pow_zero, div_one]
    exact le_rfl

/-- **Maximal inequality with bracketing.** There are finitely many cells, a representative of every cell, and finitely
many functions `w` of norm at most `δ`, such that the centered sums of the differences between the members and the
representatives of their cells are bounded in mean by a multiple of `√n` times the bracketing integral, plus the
contribution of the functions `w` above the truncation level. The cells do not depend on the sample size. -/
theorem exists_cells_majorant (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (hJ : betaBracketingIntegral (fun i => μ.map (X i)) b δ F ≠ ∞) :
    ∃ (m m' : ℕ) (cell : F → Fin m) (rep : F → F) (w : Fin m' → 𝒳 → ℝ) (L : ℝ),
      (∀ f g, cell f = cell g → rep f = rep g) ∧ (∀ k, Measurable (w k)) ∧
      (∀ k i, betaNormSq (μ.map (X i)) b (w k) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      (∀ f i, Integrable (fun ω => f.1 (X i ω) - (rep f).1 (X i ω)) μ) ∧ 1 ≤ L ∧
      ∀ n r, IsBlockLength b L n r → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
        (∀ (f : F) ω, ‖centeredSum μ X n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ ≤
          ENNReal.ofReal (880 * √n * (betaBracketingIntegral (fun i => μ.map (X i)) b δ F).toReal) +
          2 * ∑ k, ∑ i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂(μ.map (X i)) := by
  have hJ' : bracketingIntegral MeasurableBracket (betaBracketSize (fun i => μ.map (X i)) b) δ F ≠ ∞ := hJ
  choose B hB using fun q : ℕ => exists_cover_of_bracketingNumber_ne_top
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ' (show 0 < δ / 2 ^ q by positivity))
  let C : BracketChain F := ⟨_, fun q i => (B q i).1, fun q i => (B q i).2, fun q f hf => (hB q).2 f hf⟩
  have hCs : ∀ q j i, betaNormSq (μ.map (X i)) b (C.u q j - C.l q j) ≤ ENNReal.ofReal ((δ / 2 ^ q) ^ 2) :=
    fun q j i => (betaNorm_le_ofReal_iff (by positivity)).1
      ((le_iSup (fun i => betaNorm (μ.map (X i)) b (C.u q j - C.l q j)) i).trans ((hB q).1 j).2.2.le)
  obtain ⟨m, cell, rep, L, h1, h2, h3, h4⟩ := exists_cells_majorant_of_chain (κ := Unit) (fun _ => hX) hne hFm hδ hJ' C rfl
    (fun q i => ((hB q).1 i).1) fun _ => hCs
  exact ⟨m, _, cell, rep, fun k => C.u 0 k - C.l 0 k, L, h1, fun k => ((hB 0).1 k).1.2.sub ((hB 0).1 k).1.1,
    fun k i => by simpa using hCs 0 k i, fun f => h2 f (), h3, h4 ()⟩

/-- **Maximal inequality with bracketing for a class with an envelope**, for a family of absolutely regular sequences
with the same mixing rate. The size of a bracket is the largest norm over the distributions `P j`, and the functions `w`
are at most `2 G`. -/
theorem exists_cells_majorant_family {κ κ' : Type*} {Ω : κ → Type*} {mΩ : ∀ s, MeasurableSpace (Ω s)}
    {μ : ∀ s, Measure (Ω s)} [∀ s, IsProbabilityMeasure (μ s)] {𝒢 ℱ : ∀ s, ℕ → MeasurableSpace (Ω s)}
    {X : ∀ s, ℕ → Ω s → 𝒳} (hX : ∀ s, IsAbsolutelyRegular (μ s) (𝒢 s) (ℱ s) (X s) b) {P : κ' → Measure 𝒳}
    (hP : ∀ s i, ∃ j, (μ s).map (X s i) = P j) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {G : 𝒳 → ℝ}
    (hG : Measurable G) (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x) {δ : ℝ} (hδ : 0 < δ) (hJ : betaBracketingIntegral P b δ F ≠ ∞) :
    ∃ (m m' : ℕ) (cell : F → Fin m) (rep : F → F) (w : Fin m' → 𝒳 → ℝ) (L : ℝ),
      (∀ f g, cell f = cell g → rep f = rep g) ∧ (∀ k, Measurable (w k)) ∧ (∀ k x, |w k x| ≤ 2 * G x) ∧
      (∀ k s i, betaNormSq ((μ s).map (X s i)) b (w k) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      (∀ f s i, Integrable (fun ω => f.1 (X s i ω) - (rep f).1 (X s i ω)) (μ s)) ∧ 1 ≤ L ∧
      ∀ s n r, IsBlockLength b L n r → ∃ Ψ : Ω s → ℝ≥0∞, Measurable Ψ ∧
        (∀ (f : F) ω, ‖centeredSum (μ s) (X s) n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (880 * √n * (betaBracketingIntegral P b δ F).toReal) +
          2 * ∑ k, ∑ i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂((μ s).map (X s i)) := by
  have hJ' : bracketingIntegral MeasurableBracket (betaBracketSize P b) δ F ≠ ∞ := hJ
  have hG0 : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hFG _ hne.some_mem x)
  choose B hB using fun q : ℕ => exists_cover_of_bracketingNumber_ne_top
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ' (show 0 < δ / 2 ^ q by positivity))
  -- the brackets are clipped at the envelope
  let C : BracketChain F := ⟨_, fun q i x => clip (G x) ((B q i).1 x), fun q i x => clip (G x) ((B q i).2 x),
    fun q f hf => by
      obtain ⟨i, h1, h2⟩ := (hB q).2 f hf
      refine ⟨i, fun x => ?_, fun x => ?_⟩
      · simpa only [clip_eq (hFG f hf x)] using monotone_clip (G x) (h1 x)
      · simpa only [clip_eq (hFG f hf x)] using monotone_clip (G x) (h2 x)⟩
  have hm : ∀ {h : 𝒳 → ℝ}, Measurable h → Measurable fun x => clip (G x) (h x) := fun hh => by
    unfold clip; fun_prop
  have hCs : ∀ s q j i, betaNormSq ((μ s).map (X s i)) b (C.u q j - C.l q j) ≤ ENNReal.ofReal ((δ / 2 ^ q) ^ 2) :=
    fun s q j i => by
      obtain ⟨j', hj'⟩ := hP s i
      rw [hj']
      refine (betaNorm_le_ofReal_iff (by positivity)).1 (le_trans (betaNorm_mono_ae (.of_forall fun x => ?_))
        ((le_iSup (fun i => betaNorm (P i) b ((B q j).2 - (B q j).1)) j').trans ((hB q).1 j).2.2.le))
      have h1 := ((hB q).1 j).2.1 x
      have h2 : 0 ≤ clip (G x) ((B q j).2 x) - clip (G x) ((B q j).1 x) := sub_nonneg.2 (monotone_clip _ h1)
      change |clip (G x) ((B q j).2 x) - clip (G x) ((B q j).1 x)| ≤ |(B q j).2 x - (B q j).1 x|
      rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.2 h1)]
      exact clip_sub_clip_le _ h1
  obtain ⟨m, cell, rep, L, h1, h2, h3, h4⟩ := exists_cells_majorant_of_chain hX hne hFm hδ hJ' C rfl
    (fun q i => ⟨hm ((hB q).1 i).1.1, hm ((hB q).1 i).1.2⟩) hCs
  exact ⟨m, _, cell, rep, fun k => C.u 0 k - C.l 0 k, L, h1, fun k => (hm ((hB 0).1 k).1.2).sub (hm ((hB 0).1 k).1.1),
    fun k x => abs_clip_sub_clip_le (hG0 x) _ _, fun k s i => by simpa using hCs s 0 k i, h2, h3, h4⟩

/-- The integral of the squared quantile functions near zero is small, uniformly over finitely many functions. -/
theorem exists_sum_setLIntegral_le {P : Measure 𝒳} {κ : Type*} [Fintype κ] {w : κ → 𝒳 → ℝ}
    (hw : ∀ k, betaNormSq P b (w k) ≠ ∞) {τ : ℝ≥0∞} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∑ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile P (w k) u ^ 2 ≤ τ := by
  have h1 : Tendsto (fun j : ℕ => ∑ k, ∫⁻ u in Ioo 0 (1 / ((j : ℝ) + 1)),
      betaLength b u * normQuantile P (w k) u ^ 2) atTop (𝓝 0) := by
    have : ∀ k, Tendsto (fun j : ℕ => ∫⁻ u in Ioo 0 (1 / ((j : ℝ) + 1)),
        betaLength b u * normQuantile P (w k) u ^ 2) atTop (𝓝 0) := fun k => by
      have h2 := tendsto_setLIntegral_zero (μ := volume.restrict (Ioo (0 : ℝ) 1)) (hw k) (l := atTop)
        (s := fun j : ℕ => Ioo 0 (1 / ((j : ℝ) + 1))) ?_
      · refine h2.congr fun j => ?_
        rw [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_eq_left]
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (h := fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ?_ (fun _ => zero_le) fun j => ?_
        · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        · refine (Measure.restrict_apply_le _ _).trans ?_
          simp [Real.volume_Ioo]
    simpa using tendsto_finsetSum Finset.univ fun k _ => this k
  obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds hτ)).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

/-- **The mean of the majorant.** If the bracketing integral is small compared with `y`, and the functions `w` have
uniformly small tails, the majorant has a mean of at most `y √n / 2` for all large sample sizes, uniformly over the family
of sequences. -/
theorem exists_forall_lintegral_le_of_majorant {κ : Type*} {Ω : κ → Type*} {mΩ : ∀ s, MeasurableSpace (Ω s)}
    {μ : ∀ s, Measure (Ω s)} [∀ s, IsProbabilityMeasure (μ s)] {X : ∀ s, ℕ → Ω s → 𝒳} {P : κ → Measure 𝒳}
    [∀ s, IsProbabilityMeasure (P s)] (hba : Antitone b) (hb1 : ∀ k, b k ≤ 1)
    (hb : Tendsto b atTop (𝓝 0)) {δ J y : ℝ} (hδ : 0 < δ) (hy0 : 0 < y) (hJr : J ≤ y / 3520)
    {m' : ℕ} {rep : F → F} {w : Fin m' → 𝒳 → ℝ} {L : ℝ}
    (hwm : ∀ k, Measurable (w k)) (hws' : ∀ s k, betaNormSq (P s) b (w k) ≤ ENNReal.ofReal (δ ^ 2))
    (hL : 1 ≤ L)
    (hsmall : ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
      ∀ s, ∑ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P s) (w k) u ^ 2 ≤ ENNReal.ofReal τ)
    (hmain : ∀ s n r, IsBlockLength b L n r → ∃ Ψ : Ω s → ℝ≥0∞, Measurable Ψ ∧
      (∀ (f : F) ω, ‖centeredSum (μ s) (X s) n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (880 * √n * J) +
        2 * ∑ k, ∑ _i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂P s) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s, ∃ Ψ : Ω s → ℝ≥0∞, Measurable Ψ ∧
      (∀ (f : F) ω, ‖centeredSum (μ s) (X s) n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (√n * (y / 2)) := by
  have hL0 : 0 < L := by linarith
  -- the part above the truncation level
  set τ : ℝ := y * δ / (4 * √L) with hτ
  have hτ0 : 0 < τ := by have := Real.sqrt_pos.2 hL0; positivity
  obtain ⟨c, hc, hcτ⟩ := hsmall τ hτ0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((IsBlockLength.eventually_div_le hL hb (show 0 < 4 * c / L by positivity)).and
    (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn s => ?_⟩
  obtain ⟨hn, hn1⟩ := hn₀ n hn
  obtain ⟨r, hr⟩ := exists_isBlockLength hb1 hL hn1
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := hmain s n r hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hrc : r * L / (4 * n) ≤ c := by
    have := hn r hr
    rw [div_le_div_iff₀ hn0 hL0] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hT : 2 * ∑ k, ∑ _i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂P s ≤
      ENNReal.ofReal (√n * (y / 4)) := by
    calc 2 * ∑ k, ∑ _i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂P s
        ≤ 2 * ∑ k, ∑ _i ∈ Finset.range n, ENNReal.ofReal (√(L / n) / (2 * δ)) *
          ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P s) (w k) u ^ 2 := by
          gcongr with k _ i _
          refine (setLIntegral_lt_le_mul hba hδ hL hr (hwm k) (hws' s k)).trans ?_
          gcongr
      _ = ENNReal.ofReal (2 * (n * (√(L / n) / (2 * δ)))) *
          ∑ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P s) (w k) u ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast,
            ENNReal.ofReal_ofNat, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ENNReal.ofReal (2 * (n * (√(L / n) / (2 * δ)))) * ENNReal.ofReal τ := by gcongr; exact hcτ s
      _ = ENNReal.ofReal (√n * (y / 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.sqrt_div hL0.le, hτ]
          have h1 := Real.sqrt_pos.2 hL0
          have h2 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn0.le).symm
          field_simp
          nlinarith [h2]
  refine ⟨Ψ, hΨm, hΨ, hΨi.trans ((add_le_add (ENNReal.ofReal_le_ofReal (q := √n * (y / 4)) ?_) hT).trans (le_of_eq ?_))⟩
  · calc 880 * √n * J ≤ 880 * √n * (y / 3520) := by gcongr
      _ = √n * (y / 4) := by ring
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

/-- **Markov's inequality for the majorant.** If the bracketing integral is small compared with `x η`, and the functions
`w` have uniformly small tails, the oscillation within the cells is small for all large sample sizes, uniformly over the
family of sequences. -/
theorem exists_forall_measure_le_of_majorant {κ : Type*} {Ω : κ → Type*} {mΩ : ∀ s, MeasurableSpace (Ω s)}
    {μ : ∀ s, Measure (Ω s)} [∀ s, IsProbabilityMeasure (μ s)] {X : ∀ s, ℕ → Ω s → 𝒳} {P : κ → Measure 𝒳}
    [∀ s, IsProbabilityMeasure (P s)] (hba : Antitone b) (hb1 : ∀ k, b k ≤ 1)
    (hb : Tendsto b atTop (𝓝 0)) {δ J x η : ℝ} (hδ : 0 < δ) (hx : 0 < x) (hη : 0 < η) (hJr : J ≤ x * η / 3520)
    {m m' : ℕ} {cell : F → Fin m} {rep : F → F} {w : Fin m' → 𝒳 → ℝ} {L : ℝ} (hrep : ∀ f g, cell f = cell g → rep f = rep g)
    (hwm : ∀ k, Measurable (w k)) (hws' : ∀ s k, betaNormSq (P s) b (w k) ≤ ENNReal.ofReal (δ ^ 2))
    (hint : ∀ f s i, Integrable (fun ω => f.1 (X s i ω) - (rep f).1 (X s i ω)) (μ s)) (hL : 1 ≤ L)
    (hsmall : ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
      ∀ s, ∑ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P s) (w k) u ^ 2 ≤ ENNReal.ofReal τ)
    (hmain : ∀ s n r, IsBlockLength b L n r → ∃ Ψ : Ω s → ℝ≥0∞, Measurable Ψ ∧
      (∀ (f : F) ω, ‖centeredSum (μ s) (X s) n (fun x => f.1 x - (rep f).1 x) ω‖ₑ ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (880 * √n * J) +
        2 * ∑ k, ∑ _i ∈ Finset.range n, ∫⁻ x in {x | truncLevel δ L n r < |w k x|}, ‖w k x‖ₑ ∂P s) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s,
      μ s {ω | ∃ f g : F, cell f = cell g ∧ x * √n < |centeredSum (μ s) (X s) n (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_le_of_majorant hba hb1 hb hδ (mul_pos hx hη) hJr hwm hws' hL hsmall hmain
  refine ⟨n₀ + 1, fun n hn s => ?_⟩
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := hn₀ n (by omega) s
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hI : ∫⁻ ω, Ψ ω ∂μ s ≤ ENNReal.ofReal (x * √n / 2) * ENNReal.ofReal η := by
    refine hΨi.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Markov's inequality
  have hy : ENNReal.ofReal (x * √n / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc μ s {ω | ∃ f g : F, cell f = cell g ∧ x * √n < |centeredSum (μ s) (X s) n (fun y => f.1 y - g.1 y) ω|}
      ≤ μ s {ω | ENNReal.ofReal (x * √n / 2) ≤ Ψ ω} := measure_mono fun ω hω => ?_
    _ ≤ (∫⁻ ω, Ψ ω ∂μ s) / ENNReal.ofReal (x * √n / 2) := meas_ge_le_lintegral_div hΨm.aemeasurable hy ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal η := ENNReal.div_le_of_le_mul' hI
  obtain ⟨f, g, hfg, hlt⟩ := hω
  have e : centeredSum (μ s) (X s) n (fun y => f.1 y - g.1 y) ω = centeredSum (μ s) (X s) n (fun y => f.1 y - (rep f).1 y) ω -
      centeredSum (μ s) (X s) n (fun y => g.1 y - (rep g).1 y) ω := by
    rw [← centeredSum_sub (f := fun y => f.1 y - (rep f).1 y) (g := fun y => g.1 y - (rep g).1 y) (hint f s) (hint g s),
      hrep f g hfg]
    congr 1; funext y; ring
  have h1 := hΨ f ω
  have h2 := hΨ g ω
  by_contra hcon
  have hcon : Ψ ω < ENNReal.ofReal (x * √n / 2) := not_le.1 hcon
  have h3 := h1.trans_lt hcon
  have h4 := h2.trans_lt hcon
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h3 h4
  rw [e] at hlt
  have := abs_sub (centeredSum (μ s) (X s) n (fun y => f.1 y - (rep f).1 y) ω) (centeredSum (μ s) (X s) n (fun y => g.1 y - (rep g).1 y) ω)
  linarith

/-- **Asymptotic equicontinuity with bracketing for absolutely regular sequences.** The observations have the same
distribution `P`, and `F` has a finite bracketing integral. For all `x, η > 0` there are finitely many cells such that,
for large `n`, the empirical process oscillates by more than `x` within a cell with outer probability at most `η`. -/
theorem exists_cells_eventually_measure_le (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) {P : Measure 𝒳}
    (hP : ∀ i, μ.map (X i) = P) (hb : Tendsto b atTop (𝓝 0)) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hJ : betaBracketingIntegral (fun _ : ℕ => P) b δ₀ F ≠ ∞) {x η : ℝ} (hx : 0 < x)
    (hη : 0 < η) : ∃ (m : ℕ) (cell : F → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f g : F, cell f = cell g ∧ x * √n < |centeredSum μ X n (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  -- the size of the brackets
  have hlim := tendsto_bracketingIntegral_zero (adm := MeasurableBracket) (size := betaBracketSize (fun _ : ℕ => P) b)
    hJ hδ₀
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (x * η / 3520) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ, hJδ, hδ⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hPe : (fun i => μ.map (X i)) = fun _ => P := funext hP
  have hJr : (betaBracketingIntegral (fun _ : ℕ => P) b δ F).toReal ≤ x * η / 3520 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hJδ.le
  obtain ⟨m, m', cell, rep, w, L, hrep, hwm, hws, hint, hL, hmain⟩ := exists_cells_majorant hX hne hFm hδ
    (by rw [hPe]; exact hJδ.ne_top)
  rw [hPe] at hmain
  simp only [hP] at hws hmain
  have hws' : ∀ k, betaNormSq P b (w k) ≤ ENNReal.ofReal (δ ^ 2) := fun k => hws k 0
  obtain ⟨n₀, hn₀⟩ := exists_forall_measure_le_of_majorant (κ := Unit) hX.rate_anti hX.rate_le_one hb hδ hx hη
    hJr hrep hwm (fun _ => hws') (fun f _ => hint f) hL (fun τ hτ => by
      obtain ⟨c, hc, h⟩ := exists_sum_setLIntegral_le (P := P) (b := b) (w := w)
        (fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hws' k)) (ENNReal.ofReal_pos.2 hτ)
      exact ⟨c, hc, fun _ => h⟩) fun _ => hmain
  exact ⟨m, cell, eventually_atTop.2 ⟨n₀, fun n hn => hn₀ n hn ()⟩⟩

end DependentEmpiricalProcess
