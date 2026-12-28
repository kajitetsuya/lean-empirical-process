/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.OneScale
import DependentEmpiricalProcess.CouplingMeasure
import DependentEmpiricalProcess.FiniteMaximal

/-!
# Independent blocks, and halving their length

* `blockSup μ X q u h`: the expected supremum over `t` of the centered sums of `h t` over independent blocks of length `q`,
  where block `B` has the distribution of `X (u B), …, X (u B + q - 1)`. The blocks need not have the same distribution.
  Only the marginal distribution is common, so that the bounds also serve for observations at arbitrary times.
* `blockSup_add_self_le`: blocks of length `2 q` may be replaced by twice as many blocks of length `q`. The two halves of
  a block are coupled with independent halves, and the cost is a sum over the points at which the coupling fails.
* `blockSup_one_le`: blocks of length one.
* `blockSup_comp_le`: finitely many functions.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {T : Type*}
  {lag : ℕ → Measure 𝒳}

/-- The expected supremum of the centered sums over independent blocks of length `q`, distributed as the blocks of `X` from
the times `u B` on. -/
noncomputable def blockSup (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (q : ℕ) {n : ℕ} (u : Fin n → ℕ) (h : T → 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ⨆ t, ‖∑ B, ∑ i, (h t (y B i) - ∫ x, h t x ∂μ.map (X 0))‖ₑ ∂Measure.pi fun B => μ.map (blockTuple X (u B) q)

theorem measurable_blockSum {q n : ℕ} {h : 𝒳 → ℝ} (hh : Measurable h) (c : ℝ) :
    Measurable fun y : Fin n → Fin q → 𝒳 => ∑ B, ∑ i, (h (y B i) - c) :=
  Finset.measurable_sum _ fun B _ => Finset.measurable_sum _ fun i _ =>
    (hh.comp ((measurable_pi_apply i).comp (measurable_pi_apply B))).sub measurable_const

theorem measurable_iSup_blockSum [Countable T] {q n : ℕ} {h : T → 𝒳 → ℝ} (hh : ∀ t, Measurable (h t)) (c : T → ℝ) :
    Measurable fun y : Fin n → Fin q → 𝒳 => ⨆ t, ‖∑ B, ∑ i, (h t (y B i) - c t)‖ₑ :=
  .iSup fun t => (measurable_blockSum (hh t) (c t)).eNorm

theorem blockSup_add_le [Countable T] {q n : ℕ} {u : Fin n → ℕ} {h f g : T → 𝒳 → ℝ} (hfg : ∀ t x, h t x = f t x + g t x)
    (hgm : ∀ t, Measurable (g t)) (hf : ∀ t, Integrable (f t) (μ.map (X 0)))
    (hg : ∀ t, Integrable (g t) (μ.map (X 0))) :
    blockSup μ X q u h ≤ blockSup μ X q u f + blockSup μ X q u g := by
  rw [blockSup, blockSup, blockSup, ← lintegral_add_right _ (measurable_iSup_blockSum hgm _)]
  refine lintegral_mono fun y => iSup_le fun t => ?_
  have h1 : ∫ x, h t x ∂μ.map (X 0) = ∫ x, f t x ∂μ.map (X 0) + ∫ x, g t x ∂μ.map (X 0) := by
    rw [← integral_add (hf t) (hg t)]; exact integral_congr_ae (.of_forall fun x => hfg t x)
  have h2 : ∑ B, ∑ i, (h t (y B i) - ∫ x, h t x ∂μ.map (X 0)) =
      ∑ B, ∑ i, (f t (y B i) - ∫ x, f t x ∂μ.map (X 0)) + ∑ B, ∑ i, (g t (y B i) - ∫ x, g t x ∂μ.map (X 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfg, h1]; ring
  rw [h2]
  exact (eNorm_add_le _ _).trans (add_le_add
    (le_iSup (fun t => ‖∑ B, ∑ i, (f t (y B i) - ∫ x, f t x ∂μ.map (X 0))‖ₑ) t)
    (le_iSup (fun t => ‖∑ B, ∑ i, (g t (y B i) - ∫ x, g t x ∂μ.map (X 0))‖ₑ) t))

section Halving

variable [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳] [Countable T]

/-- The conditions on the dominating functions `d t` in one step of the halving: `d t` takes values in `[0, 1]`, has
integral at most `δ` under `Q`, and splits into `N` cells at every finite family of points, up to `η` times an envelope
`E`, with `η ∫ E dQ ≤ δ` and `1 + log (2 N) ≤ L`. -/
structure IsLevel (Q : Measure 𝒳) (E : 𝒳 → ℝ) (d : T → 𝒳 → ℝ) (δ L : ℝ) : Prop where
  measurable : ∀ t, Measurable (d t)
  nonneg : ∀ t x, 0 ≤ d t x
  le_envelope : ∀ t x, d t x ≤ E x
  integral_le : ∀ t, ∫ x, d t x ∂Q ≤ δ
  exists_partition : ∃ (N : ℕ) (η : ℝ), 0 ≤ η ∧ η * ∫ x, E x ∂Q ≤ δ ∧ 1 + Real.log (2 * N) ≤ L ∧ UniformlyPartitioned d E N η

/-- **Halving the block length.** -/
theorem blockSup_add_self_le (hXm : ∀ i, Measurable (X i))
    (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)]
    {h d : T → 𝒳 → ℝ} {E : 𝒳 → ℝ} (hh : ∀ t, Measurable (h t)) (hhd : ∀ t x, |h t x| ≤ d t x) (hE : Measurable E)
    (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1) {δ L : ℝ} (hδ0 : 0 ≤ δ) (hd : IsLevel (lagSum μ X lag) E d δ L)
    {q : ℕ} (hq : 0 < q) {n : ℕ} (u : Fin n → ℕ) :
    blockSup μ X (q + q) u h ≤ ENNReal.ofReal (6 * (n * δ) + 16 * (q * L)) + blockSup μ X q (Fin.append u fun B => u B + q) h := by
  classical
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  obtain ⟨N, η, hη, hηδ, hL, hN⟩ := hd.exists_partition
  choose γ hγ h1 h2 h3 using fun B => hcp.exists_blocks hXm (u B) q 0 q
  simp only [add_zero] at h1 h2
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hpl : ∀ s r, IsProbabilityMeasure (μ.map (blockTuple X s r)) := isProbabilityMeasure_map_blockTuple hXm
  set c : T → ℝ := fun t => ∫ x, h t x ∂μ.map (X 0) with hc
  -- the original blocks
  let φ : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) → (Fin (q + q) → 𝒳) := fun p => Fin.append p.1.1 p.1.2
  have happ : Measurable fun p : (Fin q → 𝒳) × (Fin q → 𝒳) => (Fin.append p.1 p.2 : Fin (q + q) → 𝒳) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact (measurable_pi_apply i).comp measurable_fst
    · simp only [Fin.append_right]; exact (measurable_pi_apply i).comp measurable_snd
  have hφ : ∀ B, MeasurePreserving φ (γ B) (μ.map (blockTuple X (u B) (q + q))) := fun B => by
    refine ⟨happ.comp measurable_fst, ?_⟩
    rw [show φ = (fun p : (Fin q → 𝒳) × (Fin q → 𝒳) => (Fin.append p.1 p.2 : Fin (q + q) → 𝒳)) ∘ Prod.fst from rfl,
      ← Measure.map_map happ measurable_fst, h1, Measure.map_map happ
        ((measurable_blockTuple hXm _ q).prodMk (measurable_blockTuple hXm _ q))]
    congr 1
    ext ω i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp, Fin.append_left]; rfl
    · simp only [Function.comp, Fin.append_right, blockTuple, Fin.val_natAdd]; rw [add_assoc]
  have hΦ := measurePreserving_pi γ (fun B => μ.map (blockTuple X (u B) (q + q))) hφ
  -- the independent halves
  let κ : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) → (Fin q → 𝒳) × (Fin q → 𝒳) := fun p => (p.1.1, p.2)
  have hκ : ∀ B, MeasurePreserving κ (γ B) ((μ.map (blockTuple X (u B) q)).prod (μ.map (blockTuple X (u B + q) q))) :=
    fun B => ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd, h2 B⟩
  have hK := measurePreserving_pi γ
    (fun B => (μ.map (blockTuple X (u B) q)).prod (μ.map (blockTuple X (u B + q) q))) hκ
  have hK2 := measurePreserving_arrowProdEquivProdArrow (Fin q → 𝒳) (Fin q → 𝒳) (Fin n)
    (fun B => μ.map (blockTuple X (u B) q)) (fun B => μ.map (blockTuple X (u B + q) q))
  have : ∀ i, SigmaFinite (Sum.elim (fun B => μ.map (blockTuple X (u B) q)) (fun B => μ.map (blockTuple X (u B + q) q)) i) := by
    rintro (B | B)
    · have := hpl (u B) q; exact IsFiniteMeasure.toSigmaFinite (μ.map (blockTuple X (u B) q))
    · have := hpl (u B + q) q; exact IsFiniteMeasure.toSigmaFinite (μ.map (blockTuple X (u B + q) q))
  have hK3 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n ⊕ Fin n => Fin q → 𝒳)
    (Sum.elim (fun B => μ.map (blockTuple X (u B) q)) fun B => μ.map (blockTuple X (u B + q) q))
  have hlaw : (fun B => μ.map (blockTuple X ((Fin.append u fun B => u B + q) (finSumFinEquiv (m := n) (n := n) B)) q)) =
      Sum.elim (fun B => μ.map (blockTuple X (u B) q)) fun B => μ.map (blockTuple X (u B + q) q) := by
    ext1 B
    rcases B with B | B
    · rw [finSumFinEquiv_apply_left, Fin.append_left]; rfl
    · rw [finSumFinEquiv_apply_right, Fin.append_right]; rfl
  have hK4 := measurePreserving_piCongrLeft (α := fun _ : Fin (n + n) => Fin q → 𝒳)
    (fun B => μ.map (blockTuple X ((Fin.append u fun B => u B + q) B) q)) (finSumFinEquiv (m := n) (n := n))
  rw [hlaw] at hK4
  have hΨ := hK4.comp (hK3.comp (hK2.comp hK))
  set Ψ : (Fin n → ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) → Fin (n + n) → Fin q → 𝒳 := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) => Fin q → 𝒳) (finSumFinEquiv (m := n) (n := n))) ∘
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => Fin q → 𝒳).symm ∘
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin q → 𝒳) (Fin q → 𝒳) (Fin n)) ∘ fun (a : Fin n → ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) i => κ (a i) with hΨdef
  have hΨl : ∀ (ξ : Fin n → ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) (B : Fin n), Ψ ξ (Fin.castAdd n B) = (ξ B).1.1 := fun ξ B => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + n) => Fin q → 𝒳)
      (finSumFinEquiv (m := n) (n := n)) ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => Fin q → 𝒳).symm
        ((MeasurableEquiv.arrowProdEquivProdArrow (Fin q → 𝒳) (Fin q → 𝒳) (Fin n)) fun i => κ (ξ i))) (Sum.inl B)
    rw [finSumFinEquiv_apply_left] at this
    exact this
  have hΨr : ∀ (ξ : Fin n → ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) (B : Fin n), Ψ ξ (Fin.natAdd n B) = (ξ B).2 := fun ξ B => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + n) => Fin q → 𝒳)
      (finSumFinEquiv (m := n) (n := n)) ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => Fin q → 𝒳).symm
        ((MeasurableEquiv.arrowProdEquivProdArrow (Fin q → 𝒳) (Fin q → 𝒳) (Fin n)) fun i => κ (ξ i))) (Sum.inr B)
    rw [finSumFinEquiv_apply_right] at this
    exact this
  -- the points at which the coupling fails
  let pt : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) → Fin q × Bool → 𝒳 := fun p l => bif l.2 then p.1.2 l.1 else p.2 l.1
  let act : Fin q × Bool → Set (((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) := fun l => {p | p.1.2 l.1 ≠ p.2 l.1}
  have hv : ∀ i, Measurable fun p : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) => p.1.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hw : ∀ i, Measurable fun p : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hact : ∀ l, MeasurableSet (act l) := fun l => (measurableSet_eq_fun (hv l.1) (hw l.1)).compl
  have hpt : ∀ l, Measurable fun p => pt p l := by
    rintro ⟨i, b⟩; cases b
    · exact hw i
    · exact hv i
  have hQ : ∀ B, ∀ g : 𝒳 → ℝ≥0∞, Measurable g → ∑ l, ∫⁻ p in act l, g (pt p l) ∂γ B ≤ ∫⁻ x, g x ∂lagSum μ X lag := by
    intro B g hg
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ b, ∫⁻ p in act (i, b), g (pt p (i, b)) ∂γ B
        = ∑ i : Fin q, ∫⁻ p in {p | p.1.2 i ≠ p.2 i}, (g (p.1.2 i) + g (p.2 i)) ∂γ B :=
          Finset.sum_congr rfl fun i _ => by
            rw [Fintype.sum_bool, lintegral_add_left (show Measurable fun p : ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) =>
              g (p.1.2 i) from hg.comp (hv i))]; rfl
      _ ≤ ∑ i : Fin q, ∫⁻ x, g x ∂lag i := Finset.sum_le_sum fun i _ => by
          have := h3 B i g hg; rwa [zero_add] at this
      _ = ∑ i ∈ Finset.range q, ∫⁻ x, g x ∂lag i := Fin.sum_univ_eq_sum_range (fun i => ∫⁻ x, g x ∂lag i) q
      _ ≤ _ := lintegral_lag_le g q
  have key := lintegral_iSup_sum_points_le (P := γ) hpt hact hQ hd.measurable hE hd.nonneg
    (fun t x => (hd.le_envelope t x).trans (hE1 x)) hE0 hE1 hδ0 hd.integral_le hη hηδ hL hN
  have hF' : Measurable fun y : Fin (n + n) → Fin q → 𝒳 => ⨆ t, ‖∑ B, ∑ i, (h t (y B i) - c t)‖ₑ :=
    measurable_iSup_blockSum hh c
  rw [blockSup, ← hΦ.lintegral_comp (measurable_iSup_blockSum hh _)]
  have hpw : ∀ ξ : Fin n → ((Fin q → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳),
      ⨆ t, ‖∑ B, ∑ i, (h t (φ (ξ B) i) - c t)‖ₑ ≤
        (⨆ t, ENNReal.ofReal (∑ B, ∑ l, (act l).indicator (fun p => d t (pt p l)) (ξ B))) +
          ⨆ t, ‖∑ B, ∑ i, (h t (Ψ ξ B i) - c t)‖ₑ := fun ξ => iSup_le fun t => by
    have h4 : ∑ B, ∑ i, (h t (φ (ξ B) i) - c t) =
        ∑ B, ∑ i, (h t ((ξ B).1.2 i) - h t ((ξ B).2 i)) + ∑ B, ∑ i, (h t (Ψ ξ B i) - c t) := by
      rw [Fin.sum_univ_add (f := fun B => ∑ i, (h t (Ψ ξ B i) - c t))]
      simp only [hΨl, hΨr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Fin.sum_univ_add]
      simp only [φ, Fin.append_left, Fin.append_right, Finset.sum_sub_distrib]
      ring
    rw [h4]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ (le_iSup (fun t => ‖∑ B, ∑ i, (h t (Ψ ξ B i) - c t)‖ₑ) t))
    refine le_trans ?_ (le_iSup (fun t => ENNReal.ofReal (∑ B, ∑ l, (act l).indicator (fun p => d t (pt p l)) (ξ B))) t)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_))
    rw [Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Fintype.sum_bool]
    by_cases hvw : (ξ B).1.2 i = (ξ B).2 i
    · have : ∀ b, ξ B ∉ act (i, b) := fun b hb => hb hvw
      rw [indicator_of_notMem (this _), indicator_of_notMem (this _), hvw]; simp
    · have : ∀ b, ξ B ∈ act (i, b) := fun b => hvw
      rw [indicator_of_mem (this _), indicator_of_mem (this _)]
      exact (abs_sub _ _).trans (add_le_add (hhd _ _) (hhd _ _))
  refine (lintegral_mono hpw).trans ?_
  rw [lintegral_add_right _ (show Measurable fun ξ => ⨆ t, ‖∑ B, ∑ i, (h t (Ψ ξ B i) - c t)‖ₑ from hF'.comp hΨ.measurable),
    hΨ.lintegral_comp hF']
  refine add_le_add (key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))) le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring

omit [StandardBorelSpace 𝒳] in
/-- **Blocks of length one.** -/
theorem blockSup_one_le (hXm : ∀ i, Measurable (X i)) [IsFiniteMeasure (lagSum μ X lag)]
    {h d : T → 𝒳 → ℝ} {E : 𝒳 → ℝ} (hhd : ∀ t x, |h t x| ≤ d t x) (hE : Measurable E)
    (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1) {δ L : ℝ} (hδ0 : 0 ≤ δ) (hd : IsLevel (lagSum μ X lag) E d δ L)
    (hid : ∀ i, μ.map (X i) = μ.map (X 0)) {n : ℕ} (u : Fin n → ℕ) :
    blockSup μ X 1 u h ≤ ENNReal.ofReal (7 * (n * δ) + 8 * L) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [blockSup]
  obtain ⟨N, η, hη, hηδ, hL, hN⟩ := hd.exists_partition
  have hpl : ∀ s, IsProbabilityMeasure (μ.map (blockTuple X s 1)) := fun s => isProbabilityMeasure_map_blockTuple hXm s 1
  have hd1 : ∀ t x, d t x ≤ 1 := fun t x => (hd.le_envelope t x).trans (hE1 x)
  have hdi : ∀ t (σ : Measure 𝒳) [IsFiniteMeasure σ], Integrable (d t) σ := fun t σ _ =>
    .of_bound (hd.measurable t).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd.nonneg _ _)]; exact hd1 _ _)
  have hQ : ∀ B, ∀ g : 𝒳 → ℝ≥0∞, Measurable g →
      ∑ _l : Fin 1, ∫⁻ y in univ, g (y 0) ∂μ.map (blockTuple X (u B) 1) ≤ ∫⁻ x, g x ∂lagSum μ X lag := fun B g hg => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Measure.restrict_univ,
      lintegral_map (show Measurable fun y : Fin 1 → 𝒳 => g (y 0) from hg.comp (measurable_pi_apply _))
        (measurable_blockTuple hXm _ 1)]
    refine le_trans (le_of_eq ?_) (lintegral_mono' (map_le_lagSum (μ := μ) (X := X) (lag := lag)) le_rfl)
    rw [← hid (u B), lintegral_map hg (hXm _)]; rfl
  have key := lintegral_iSup_sum_points_le (P := fun B => μ.map (blockTuple X (u B) 1)) (pt := fun y (_ : Fin 1) => y 0)
    (act := fun _ => univ) (fun _ => measurable_pi_apply _) (fun _ => .univ) hQ hd.measurable hE hd.nonneg hd1
    hE0 hE1 hδ0 hd.integral_le hη hηδ hL hN
  have hL' : 0 ≤ n * δ := by positivity
  have hpw : ∀ y : Fin n → Fin 1 → 𝒳, ⨆ t, ‖∑ B, ∑ i, (h t (y B i) - ∫ x, h t x ∂μ.map (X 0))‖ₑ ≤
      (⨆ t, ENNReal.ofReal (∑ B, ∑ _l : Fin 1, univ.indicator (fun y : Fin 1 → 𝒳 => d t (y 0)) (y B))) +
        ENNReal.ofReal (n * δ) := fun y => iSup_le fun t => by
    refine le_trans ?_ (add_le_add (le_iSup (fun t => ENNReal.ofReal
      (∑ B, ∑ _l : Fin 1, univ.indicator (fun y : Fin 1 → 𝒳 => d t (y 0)) (y B))) t) le_rfl)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun _ _ =>
      indicator_nonneg (fun _ _ => hd.nonneg _ _) _) hL']
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |∫ x, h t x ∂μ.map (X 0)| ≤ δ := by
      refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hd.integral_le t))
      have h2 : ∫ x, |h t x| ∂μ.map (X 0) ≤ ∫ x, d t x ∂μ.map (X 0) :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hdi t _) (.of_forall (hhd t))
      exact h2.trans (integral_mono_measure map_le_lagSum (.of_forall (hd.nonneg t)) (hdi t _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ B, |∑ i : Fin 1, (h t (y B i) - ∫ x, h t x ∂μ.map (X 0))|
        ≤ ∑ B, (∑ _l : Fin 1, univ.indicator (fun y : Fin 1 → 𝒳 => d t (y 0)) (y B) + δ) :=
          Finset.sum_le_sum fun B _ => by
            simp only [Finset.univ_unique, Finset.sum_singleton, indicator_univ, Fin.default_eq_zero]
            exact (abs_sub _ _).trans (add_le_add (hhd _ _) h1)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  refine (lintegral_mono hpw).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add key le_rfl).trans ?_
  have hL0 : 0 ≤ L := by
    obtain ⟨c, -⟩ := hN PUnit ∅ fun _ => X 0 (Classical.choice (nonempty_of_isProbabilityMeasure μ))
    have : (1 : ℝ) ≤ N := by exact_mod_cast (c (Classical.arbitrary T)).pos
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)]
  rw [Fintype.card_fin, ← ENNReal.ofReal_add (by positivity) hL']
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))

omit [StandardBorelSpace 𝒳] [Countable T] in
/-- **Finitely many functions.** -/
theorem blockSup_comp_le (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)]
    {U : Type*} [Fintype U] [Nonempty U] (c : T → U) {g : U → 𝒳 → ℝ} (hg : ∀ u, Measurable (g u)) {M δ L : ℝ} (hM : 0 < M)
    (hgM : ∀ u x, |g u x| ≤ M) (hδ0 : 0 < δ) (hδ : ∀ u, ∫ x, |g u x| ∂lagSum μ X lag ≤ δ)
    (hL : 1 + Real.log (2 * Fintype.card U) ≤ L) {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    (s : Fin n → ℕ) : blockSup μ X q s (fun t => g (c t)) ≤ ENNReal.ofReal (2 * √(n * (q * (4 * (M * δ))) * L) + 2 * (q * M) * L) := by
  have hpl : ∀ s, IsProbabilityMeasure (μ.map (blockTuple X s q)) := fun s => isProbabilityMeasure_map_blockTuple hXm s q
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  set m : U → ℝ := fun u => ∫ x, g u x ∂μ.map (X 0) with hm
  have hmM : ∀ u, |m u| ≤ M := fun u => by
    have := norm_integral_le_of_norm_le_const (μ := μ.map (X 0)) (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hgM u x))
    simpa using this
  let Z : (Fin q → 𝒳) → U → ℝ := fun y u => ∑ i, (g u (y i) - m u)
  have hZm : Measurable Z := measurable_pi_iff.2 fun u => Finset.measurable_sum _ fun i _ =>
    ((hg u).comp (measurable_pi_apply i)).sub measurable_const
  have hZu : ∀ u, Measurable fun y => Z y u := fun u => (measurable_pi_apply u).comp hZm
  have hind : iIndepFun (fun (B : Fin n) (y : Fin n → Fin q → 𝒳) => Z (y B)) (Measure.pi fun B => μ.map (blockTuple X (s B) q)) :=
    iIndepFun_pi fun _ => hZm.aemeasurable
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hgi : ∀ u i, Integrable (fun ω => g u (X i ω)) μ := fun u i =>
    .of_bound ((hg u).comp (hXm i)).aestronglyMeasurable M (.of_forall fun ω => hgM _ _)
  have hZ0 : ∀ r u, ∫ y, Z y u ∂μ.map (blockTuple X r q) = 0 := fun r u => by
    rw [integral_map (measurable_blockTuple hXm r q).aemeasurable (hZu u).aestronglyMeasurable]
    change ∫ ω, ∑ i : Fin q, (g u (X (r + i) ω) - m u) ∂μ = 0
    rw [integral_finsetSum _ fun (i : Fin q) _ =>
      (show Integrable (fun ω => g u (X (r + i) ω) - m u) μ from (hgi u _).sub (integrable_const _))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_sub (hgi u _) (integrable_const _), integral_const, probReal_univ, one_smul, sub_eq_zero, hm]
    change _ = ∫ x, g u x ∂μ.map (X 0)
    rw [← hid (r + i), integral_map (hXm _).aemeasurable (hg u).aestronglyMeasurable]
  have hZ2 : ∀ r u, ∫ y, Z y u ^ 2 ∂μ.map (blockTuple X r q) ≤ q * (4 * (M * δ)) := fun r u => by
    rw [integral_map (measurable_blockTuple hXm r q).aemeasurable ((hZu u).pow_const 2).aestronglyMeasurable]
    change ∫ ω, (∑ i : Fin q, (g u (X (r + i) ω) - m u)) ^ 2 ∂μ ≤ _
    have h1 : ∀ ω, ∑ i : Fin q, (g u (X (r + i) ω) - m u) = ∑ i ∈ Finset.range q, (g u (X (r + i) ω) - m u) := fun ω =>
      Fin.sum_univ_eq_sum_range (fun i => g u (X (r + i) ω) - m u) q
    simp only [h1]
    refine (integral_sum_add_sub_sq_le_lagSum hXm hid hcp (hg u) (hgM u) r q).trans ?_
    have := hδ u
    gcongr
  have key := lintegral_iSup_sum_le_of_iIndepFun hind (fun B => hZm.comp (measurable_pi_apply B)) Finset.univ
    (A := n * (q * (4 * (M * δ)))) (B := 2 * (q * M)) (by positivity) (by positivity) hL
    (fun B u => .of_forall fun y => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (abs_sub _ _).trans (add_le_add (hgM _ _) (hmM _))).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    (fun B u => (integral_comp_eval (μ := fun B => μ.map (blockTuple X (s B) q)) (i := B)
      (hZu u).aestronglyMeasurable).trans (hZ0 _ u))
    (fun u => (Finset.sum_le_sum fun B _ => ((integral_comp_eval (μ := fun B => μ.map (blockTuple X (s B) q)) (i := B)
      ((hZu u).pow_const 2).aestronglyMeasurable).le.trans (hZ2 _ u))).trans (by simp))
  refine le_trans (lintegral_mono fun y => iSup_le fun t => ?_) key
  exact le_iSup (fun u => ‖∑ B, Z (y B) u‖ₑ) (c t)

end Halving

end DependentEmpiricalProcess
