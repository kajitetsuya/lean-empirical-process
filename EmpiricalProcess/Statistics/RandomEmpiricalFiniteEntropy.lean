/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Donsker.SequentialArray

/-!
# Small-radius continuity of finite uniform entropy

The entropy integral of van der Vaart and Wellner (2023), p. 330, has its supremum
over discrete measures outside the integral. The finite-mixture argument below
uses that convention, with the library's strict packing and inverse-psi transform.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem isFinitelyDiscrete_sum_smul {N : ℕ} (Q : Fin N → Measure 𝒳)
    (hQ : ∀ i, IsFinitelyDiscrete (Q i)) (w : Fin N → ℝ≥0) :
    IsFinitelyDiscrete (∑ i, (w i : ℝ≥0∞) • Q i) := by
  classical
  choose m x a ha using hQ
  let I := (i : Fin N) × Fin (m i)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => x (e.symm j).1 (e.symm j).2,
    fun j => w (e.symm j).1 * a (e.symm j).1 (e.symm j).2, ?_⟩
  simp_rw [ha, Finset.smul_sum, smul_smul]
  have he := Equiv.sum_comp e.symm (fun p : I =>
    ((w p.1 * a p.1 p.2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x p.1 p.2))
  rw [he, Fintype.sum_sigma]
  simp only [ENNReal.coe_mul]

private theorem lpPackingNumber_le_of_smul_le {Q R : Measure 𝒳} {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hQR : a • Q ≤ R)
    (𝓕 : Set (𝒳 → ℝ)) (c : ℝ≥0∞) :
    lpPackingNumber 2 Q c 𝓕 ≤ lpPackingNumber 2 R (a ^ (1 / 2 : ℝ) * c) 𝓕 := by
  refine iSup_mono fun S => iSup_mono fun hS => iSup_mono' fun hsep => ⟨?_, le_rfl⟩
  intro f hf g hg hfg
  have hn : a ^ (1 / 2 : ℝ) * eLpNorm (f - g) 2 Q ≤ eLpNorm (f - g) 2 R := by
    have h := eLpNorm_mono_measure (p := 2) (f - g) hQR
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top,
      show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num] at h
    exact h
  calc a ^ (1 / 2 : ℝ) * c = c * a ^ (1 / 2 : ℝ) := mul_comm _ _
    _ < eLpNorm (f - g) 2 Q * a ^ (1 / 2 : ℝ) :=
      ENNReal.mul_lt_mul_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hat).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hat)
        (hsep hf hg hfg)
    _ = a ^ (1 / 2 : ℝ) * eLpNorm (f - g) 2 Q := mul_comm _ _
    _ ≤ eLpNorm (f - g) 2 R := hn

private theorem eLpNorm_inverseSquare_sum_sq {N : ℕ} (Q : Fin N → Measure 𝒳)
    {F : 𝒳 → ℝ} (hF : Measurable F) (a : Fin N → ℝ≥0)
    (ha : ∀ i, a i ≠ 0) (hQa : ∀ i, eLpNorm F 2 (Q i) = (a i : ℝ≥0∞)) :
    eLpNorm F 2 (∑ i, (((a i)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q i) ^ 2 = N := by
  rw [eLpNorm_two_sq_eq_lintegral hF.aestronglyMeasurable, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul,
    ← eLpNorm_two_sq_eq_lintegral hF.aestronglyMeasurable, hQa,
    ENNReal.coe_pow, ENNReal.coe_inv (ha _), ← mul_pow,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (ha _)) ENNReal.coe_ne_top,
    one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem lpPackingNumber_inverseSquare_sum_le {N : ℕ}
    (Q : Fin N → Measure 𝒳) (a : Fin N → ℝ≥0) (ha : ∀ i, a i ≠ 0)
    (𝓕 : Set (𝒳 → ℝ)) (i : Fin N) (u : ℝ≥0∞) :
    lpPackingNumber 2 (Q i) ((a i : ℝ≥0∞) * u) 𝓕 ≤
      lpPackingNumber 2 (∑ j, (((a j)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q j) u 𝓕 := by
  have hw0 : (((a i)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (inv_ne_zero (ha i))
  have hQR : (((a i)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q i ≤
      ∑ j, (((a j)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q j :=
    Finset.single_le_sum (f := fun j : Fin N =>
      (((a j)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q j) (fun j _ => bot_le) (Finset.mem_univ i)
  have hs : (((a i)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) = (a i : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [ENNReal.coe_inv (ha i)]
  have h := lpPackingNumber_le_of_smul_le hw0 ENNReal.coe_ne_top hQR 𝓕
    ((a i : ℝ≥0∞) * u)
  simpa only [hs, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (ha i)) ENNReal.coe_ne_top,
    one_mul] using h

private theorem exists_normalized_packing_mixture {N : ℕ} (hN : 0 < N)
    (Q : Fin N → Measure 𝒳) (hQ : ∀ i, IsFinitelyDiscrete (Q i))
    {F : 𝒳 → ℝ} (hF : Measurable F) (hFQ : ∀ i, eLpNorm F 2 (Q i) ≠ 0)
    (𝓕 : Set (𝒳 → ℝ)) :
    ∃ R : Measure 𝒳, IsFinitelyDiscrete R ∧ eLpNorm F 2 R ≠ 0 ∧
      ∀ i u, lpPackingNumber 2 (Q i)
        ((u * (eLpNorm F 2 (Q i)).toReal).toNNReal : ℝ≥0∞) 𝓕 ≤
        lpPackingNumber 2 R
          (((u / Real.sqrt N) * (eLpNorm F 2 R).toReal).toNNReal : ℝ≥0∞) 𝓕 := by
  let a : Fin N → ℝ≥0 := fun i => (eLpNorm F 2 (Q i)).toNNReal
  have ht : ∀ i, eLpNorm F 2 (Q i) ≠ ⊤ := fun i =>
    (hQ i).eLpNorm_ne_top hF two_ne_zero ENNReal.ofNat_ne_top
  have he : ∀ i, eLpNorm F 2 (Q i) = (a i : ℝ≥0∞) := fun i =>
    (ENNReal.coe_toNNReal (ht i)).symm
  have ha : ∀ i, a i ≠ 0 := fun i h => hFQ i (by rw [he i, h, ENNReal.coe_zero])
  let R : Measure 𝒳 := ∑ i, (((a i)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) • Q i
  have hR : IsFinitelyDiscrete R := isFinitelyDiscrete_sum_smul Q hQ _
  have hRsq : eLpNorm F 2 R ^ 2 = N := eLpNorm_inverseSquare_sum_sq Q hF a ha he
  have hR0 : eLpNorm F 2 R ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hRsq
    exact (Nat.cast_ne_zero.2 hN.ne') hRsq.symm
  have hroot : eLpNorm F 2 R = (N : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [← hRsq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hroot' : (eLpNorm F 2 R).toReal = Real.sqrt N := by
    rw [hroot, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨R, hR, hR0, fun i u => ?_⟩
  rw [hroot', div_mul_cancel₀ u hs.ne', coe_toNNReal_mul_toReal_eq (ht i)]
  change lpPackingNumber 2 (Q i) (ENNReal.ofReal u * eLpNorm F 2 (Q i)) 𝓕 ≤
    lpPackingNumber 2 R (ENNReal.ofReal u) 𝓕
  simpa only [he i, mul_comm] using lpPackingNumber_inverseSquare_sum_le Q a ha 𝓕 i
    (ENNReal.ofReal u)

private noncomputable def measureEntropyIntegrand (𝓕 : Set (𝒳 → ℝ))
    (F : 𝒳 → ℝ) (Q : Measure 𝒳) (u : ℝ) : ℝ≥0∞ :=
  youngInv (psiExp 2)
    (lpPackingNumber 2 Q ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕)

private structure EntropyBand (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (ε : ℝ≥0∞) where
  measure : Measure 𝒳
  finite : IsFinitelyDiscrete measure
  norm_ne_zero : eLpNorm F 2 measure ≠ 0
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  left_lt : left < right
  right_le_one : right ≤ 1
  mass : ε / 2 < ∫⁻ u in Ioc left right, measureEntropyIntegrand 𝓕 F measure u

private theorem exists_entropyBand_below (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (hF : Measurable F) (hJ : uniformEntropyIntegral 𝓕 F 1 ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hbad : ∀ δ : ℝ, 0 < δ → ε < uniformEntropyIntegral 𝓕 F δ)
    (b : ℝ) (hb : 0 < b) : ∃ e : EntropyBand 𝓕 F ε, e.right < b := by
  let r := min b 1 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : r < b := by dsimp [r]; have := min_le_left b 1; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; have := min_le_right b 1; linarith
  have hx := hbad r hr
  rw [← finitelyDiscreteUniformEntropyIntegral_eq 𝓕 hF r] at hx
  simp only [finitelyDiscreteUniformEntropyIntegral, lt_iSup_iff] at hx
  obtain ⟨Q, hQ, hProb, hFQ, hx⟩ := hx
  have hfin : measureEntropyIntegral 𝓕 F Q 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (measureEntropyIntegral_le_uniformEntropyIntegral hQ hF hFQ 𝓕 1)
  have hlim : Tendsto (fun δ : ℝ => measureEntropyIntegral 𝓕 F Q δ)
      (𝓝[>] 0) (𝓝 0) := tendsto_setLIntegral_Ioc_zero hfin
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨l, hlmass, hl⟩ := ((hlim.eventually (gt_mem_nhds hε2)).and
    (Ioo_mem_nhdsGT hr)).exists
  have hsplit : measureEntropyIntegral 𝓕 F Q r =
      measureEntropyIntegral 𝓕 F Q l +
        ∫⁻ u in Ioc l r, measureEntropyIntegrand 𝓕 F Q u := by
    change (∫⁻ u in Ioc 0 r, measureEntropyIntegrand 𝓕 F Q u) =
      (∫⁻ u in Ioc 0 l, measureEntropyIntegrand 𝓕 F Q u) +
        ∫⁻ u in Ioc l r, measureEntropyIntegrand 𝓕 F Q u
    rw [← lintegral_union measurableSet_Ioc
      (show Disjoint (Ioc 0 l) (Ioc l r) from
        disjoint_left.2 fun u h1 h2 => (not_lt_of_ge h1.2) h2.1),
      Ioc_union_Ioc_eq_Ioc hl.1.le hl.2.le]
  have hmass : ε / 2 < ∫⁻ u in Ioc l r, measureEntropyIntegrand 𝓕 F Q u := by
    by_contra hn
    have hn' := not_lt.1 hn
    have hlt : measureEntropyIntegral 𝓕 F Q r ≤ ε := by
      rw [hsplit, ← ENNReal.add_halves ε]
      exact add_le_add hlmass.le hn'
    exact (not_le_of_gt hx) hlt
  exact ⟨⟨Q, hQ, hFQ, l, r, hl.1, hl.2, hr1, hmass⟩, hrb⟩

private theorem setLIntegral_Ioc_mul_bounds {c : ℝ} (hc : 0 < c) (l r : ℝ)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioc (c * l) (c * r), g u =
      ENNReal.ofReal c * ∫⁻ u in Ioc l r, g (c * u) := by
  have hmap := Real.smul_map_volume_mul_left hc.ne'
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_lhs => rw [← hmap]
  rw [lintegral_smul_measure, abs_of_pos hc, smul_eq_mul]
  congr 1
  have he : Measure.map (c * ·) (volume : Measure ℝ) =
      Measure.map (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv volume := rfl
  rw [he, lintegral_map_equiv]
  refine lintegral_congr fun u => ?_
  change (Ioc (c * l) (c * r)).indicator g (c * u) =
    (Ioc l r).indicator (fun u => g (c * u)) u
  have hmem : c * u ∈ Ioc (c * l) (c * r) ↔ u ∈ Ioc l r := by
    simp only [mem_Ioc, mul_lt_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
  by_cases hu : u ∈ Ioc l r
  · rw [indicator_of_mem (hmem.2 hu), indicator_of_mem hu]
  · rw [indicator_of_notMem (fun h => hu (hmem.1 h)), indicator_of_notMem hu]

private theorem entropyBand_sequence (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (hF : Measurable F) (hJ : uniformEntropyIntegral 𝓕 F 1 ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hbad : ∀ δ : ℝ, 0 < δ → ε < uniformEntropyIntegral 𝓕 F δ) :
    ∃ s : ℕ → EntropyBand 𝓕 F ε, ∀ i j, i < j → (s j).right < (s i).left := by
  classical
  choose next hn using exists_entropyBand_below 𝓕 hF hJ hε hbad
  let s : ℕ → EntropyBand 𝓕 F ε := Nat.rec (next 1 one_pos)
    (fun _ prev => next prev.left prev.left_pos)
  have hstep : ∀ n, (s (n + 1)).right < (s n).left := fun n =>
    hn (s n).left (s n).left_pos
  have hanti : StrictAnti (fun n => (s n).right) := strictAnti_nat_of_succ_lt
    (fun n => (hstep n).trans (s n).left_lt)
  exact ⟨s, fun i j hij => (hanti.antitone (Nat.succ_le_of_lt hij)).trans_lt (hstep i)⟩

private theorem entropyBands_sqrt_bound (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (hF : Measurable F) {ε : ℝ≥0∞} (s : ℕ → EntropyBand 𝓕 F ε)
    (hsep : ∀ i j, i < j → (s j).right < (s i).left) {N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal (Real.sqrt N) * (ε / 2) ≤ uniformEntropyIntegral 𝓕 F 1 := by
  let Q : Fin N → Measure 𝒳 := fun i => (s i).measure
  obtain ⟨R, hR, hR0, hpack⟩ := exists_normalized_packing_mixture hN Q
    (fun i => (s i).finite) hF (fun i => (s i).norm_ne_zero) 𝓕
  let c : ℝ := (Real.sqrt N)⁻¹
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hc : 0 < c := inv_pos.2 hs
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.2 (by exact_mod_cast hN)
  let I : Fin N → Set ℝ := fun i => Ioc (c * (s i).left) (c * (s i).right)
  have hd : PairwiseDisjoint (univ : Set (Fin N)) I := by
    intro i _ j _ hij
    apply disjoint_left.2
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have hlt := mul_lt_mul_of_pos_left (hsep i j (by exact_mod_cast h)) hc
      exact (not_lt_of_ge hxi.1.le) (hxj.2.trans_lt hlt)
    · have hlt := mul_lt_mul_of_pos_left (hsep j i (by exact_mod_cast h)) hc
      exact (not_lt_of_ge hxj.1.le) (hxi.2.trans_lt hlt)
  have hsub : (⋃ i, I i) ⊆ Ioc 0 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨(mul_pos hc (s i).left_pos).trans hi.1,
      hi.2.trans ((mul_le_mul_of_nonneg_left (s i).right_le_one hc.le).trans
        (by simpa using hc1))⟩
  have hband : ∀ i : Fin N, ENNReal.ofReal c * (ε / 2) ≤
      ∫⁻ u in I i, measureEntropyIntegrand 𝓕 F R u := by
    intro i
    change ENNReal.ofReal c * (ε / 2) ≤
      ∫⁻ u in Ioc (c * (s i).left) (c * (s i).right), measureEntropyIntegrand 𝓕 F R u
    rw [setLIntegral_Ioc_mul_bounds hc]
    refine mul_le_mul_right ((s i).mass.le.trans ?_) _
    refine setLIntegral_mono' measurableSet_Ioc fun u _ => ?_
    unfold measureEntropyIntegrand
    exact youngInv_mono _ (ENat.toENNReal_le.2 (by
      simpa only [Q, c, div_eq_mul_inv, mul_comm u] using hpack i u))
  have hsum : (N : ℝ≥0∞) * (ENNReal.ofReal c * (ε / 2)) ≤
      measureEntropyIntegral 𝓕 F R 1 := by
    calc (N : ℝ≥0∞) * (ENNReal.ofReal c * (ε / 2))
        = ∑ _ : Fin N, ENNReal.ofReal c * (ε / 2) := by simp
      _ ≤ ∑ i : Fin N, ∫⁻ u in I i, measureEntropyIntegrand 𝓕 F R u :=
        Finset.sum_le_sum fun i _ => hband i
      _ = ∫⁻ u in ⋃ i, I i, measureEntropyIntegrand 𝓕 F R u := by
        simpa using (lintegral_biUnion_finset (s := Finset.univ) (t := I)
          (by simpa only [Finset.coe_univ] using hd)
          (fun i _ => measurableSet_Ioc) (measureEntropyIntegrand 𝓕 F R)).symm
      _ ≤ measureEntropyIntegral 𝓕 F R 1 := lintegral_mono_set hsub
  have hscalar : (N : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (Real.sqrt N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    dsimp [c]
    rw [mul_inv_eq_iff_eq_mul₀ hs.ne']
    exact (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
  rw [← mul_assoc, hscalar] at hsum
  exact hsum.trans (measureEntropyIntegral_le_uniformEntropyIntegral hR hF hR0 𝓕 1)

/-- For a fixed class and measurable normalization function, finiteness of the uniform entropy
integral at one implies small-radius convergence. The entropy convention of
van der Vaart and Wellner (2023), p. 330, keeps the supremum outside the integral;
here strict packing and the inverse-psi transform are used. No countability or
inside-sup entropy integrability is assumed. This applies in particular when the
normalization function is an envelope, without needing its envelope inequality. -/
theorem tendsto_uniformEntropyIntegral_zero_of_ne_top {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hJ : uniformEntropyIntegral 𝓕 F 1 ≠ ⊤) :
    Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hex : ∃ δ : ℝ, 0 < δ ∧ uniformEntropyIntegral 𝓕 F δ ≤ ε := by
    by_contra! hbad
    obtain ⟨s, hs⟩ := entropyBand_sequence 𝓕 hF hJ hε hbad
    have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top hJ (hbad 1 one_pos).le
    have hp : 0 < (ε / 2).toReal :=
      ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne'
        (ENNReal.div_ne_top hεt (by norm_num))
    set p : ℝ := (ε / 2).toReal
    set C : ℝ := (uniformEntropyIntegral 𝓕 F 1).toReal
    obtain ⟨N, hN⟩ := exists_nat_gt ((C / p + 1) ^ 2)
    have hN0 : 0 < N := by
      have : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
      exact_mod_cast this
    have hbound := entropyBands_sqrt_bound 𝓕 hF s hs hN0
    have hreal := ENNReal.toReal_mono hJ hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
    change Real.sqrt N * p ≤ C at hreal
    have hsq := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hroot := Real.sqrt_nonneg (N : ℝ)
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hratio : 0 ≤ C / p :=
      div_nonneg hC hp.le
    have hrootbig : C / p + 1 < Real.sqrt N := by nlinarith only [hN, hsq, hroot, hratio]
    have hprod : C < Real.sqrt N * p :=
      (div_lt_iff₀ hp).1 (by linarith only [hrootbig])
    exact (not_lt_of_ge hreal) hprod
  obtain ⟨δ, hδ, hδε⟩ := hex
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact (uniformEntropyIntegral_mono 𝓕 F hr.2.le).trans hδε

end EmpiricalProcess
