/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.FiniteMax
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The chaining maximal inequality

van der Vaart and Wellner (2023), §2.2.2, Theorem 2.2.4 and Corollary 2.2.5, pp. 147–149.

For a process `{X_t : t ∈ T}` on a semimetric space with `‖X_s − X_t‖_ψ ≤ C d(s, t)`,
`‖sup_{d(s,t) ≤ δ} |X_s − X_t|‖_ψ ≤ K [∫₀^η ψ⁻¹(D(ε, d)) dε + δ ψ⁻¹(D²(η, d))]`,
where `D(ε, d)` is the packing number (Definition 2.2.3; Mathlib's `Metric.packingNumber`, whose
separation is strict, as in the book).

## Main declarations

* `coveringIntegral ψ A η = ∫₀^η ψ⁻¹(D(ε, A)) dε`.
* `sum_le_four_coveringIntegral`: the dyadic comparison `∑ⱼ ηⱼ ψ⁻¹(D(ηⱼ₊₁)) ≤ 4 ∫₀^η`, used in
  (2.2.6).
* `IsYoung.exists_maximalInequality`: Theorem 2.2.4 with the strict `d(s, t) < δ` of the
  separability footnote; `IsYoung.exists_maximalInequality_le`: the book's display, with
  `d(s, t) ≤ δ` and `δ > 0`, from the strict form at radii `δ' ↓ δ`.
* `IsYoung.exists_maximalInequality_diam`: Corollary 2.2.5.
* `orliczNormENN_iSup_lt_le_finset`: Theorem 2.2.4 for a finite index set, with an explicit
  constant `16 K C`, where `K` is the constant of the finite-maximum inequality (Lemma 2.2.2).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ : ℝ → ℝ}
variable {T : Type*} [PseudoEMetricSpace T]

/-! ### Packing numbers and the covering integral -/

theorem packingNumber_anti {A : Set T} {ε δ : ℝ≥0} (h : ε ≤ δ) :
    packingNumber δ A ≤ packingNumber ε A :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hC =>
    ⟨hC.anti (by exact_mod_cast h), le_rfl⟩

theorem packingNumber_mono_set {A B : Set T} (h : A ⊆ B) (ε : ℝ≥0) :
    packingNumber ε A ≤ packingNumber ε B :=
  iSup_mono fun _ => iSup_mono' fun hCA => ⟨hCA.trans h, le_rfl⟩

/-- The covering integral `∫₀^η ψ⁻¹(D(ε, A)) dε` of Theorem 2.2.4. -/
noncomputable def coveringIntegral (ψ : ℝ → ℝ) (A : Set T) (η : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc (0 : ℝ) η, youngInv ψ (packingNumber ε.toNNReal A)

theorem antitone_youngInv_packingNumber (ψ : ℝ → ℝ) (A : Set T) :
    Antitone fun ε : ℝ => youngInv ψ (packingNumber ε.toNNReal A) := by
  intro ε δ h
  refine youngInv_mono ψ ?_
  exact_mod_cast packingNumber_anti (Real.toNNReal_le_toNNReal h)

theorem coveringIntegral_mono_set {A B : Set T} (h : A ⊆ B) (η : ℝ≥0) :
    coveringIntegral ψ A η ≤ coveringIntegral ψ B η :=
  lintegral_mono fun ε => youngInv_mono ψ (by exact_mod_cast packingNumber_mono_set h _)

/-- The dyadic comparison behind (2.2.6): with `ηⱼ = η / 2ʲ`,
`∑_{j < k} ηⱼ ψ⁻¹(D(ηⱼ₊₁)) ≤ 4 ∫₀^η ψ⁻¹(D(ε)) dε`. -/
theorem sum_le_four_coveringIntegral (ψ : ℝ → ℝ) (A : Set T) (η : ℝ≥0) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((η / 2 ^ j : ℝ≥0) : ℝ≥0∞) *
        youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A) ≤ 4 * coveringIntegral ψ A η := by
  set g : ℝ → ℝ≥0∞ := fun ε => youngInv ψ (packingNumber ε.toNNReal A) with hg
  have hgm : Measurable g := (antitone_youngInv_packingNumber ψ A).measurable
  set I : ℕ → Set ℝ := fun j => Ioc ((η : ℝ) / 2 ^ (j + 2)) ((η : ℝ) / 2 ^ (j + 1)) with hI
  have hη0 : (0 : ℝ) ≤ η := η.coe_nonneg
  -- each term is four times a lower Riemann bound on the interval `I j`
  have hterm : ∀ j, ((η / 2 ^ j : ℝ≥0) : ℝ≥0∞) * youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A)
      ≤ 4 * ∫⁻ ε in I j, g ε := by
    intro j
    have hlen : volume (I j) = ((η / 2 ^ (j + 2) : ℝ≥0) : ℝ≥0∞) := by
      rw [hI, Real.volume_Ioc, ← ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast
      ring
    have hlow : ∀ ε ∈ I j, youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A) ≤ g ε := by
      intro ε hε
      have hle : ε.toNNReal ≤ η / 2 ^ (j + 1) := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((div_nonneg hη0 (by positivity)).trans
          hε.1.le)]
        push_cast
        exact hε.2
      exact youngInv_mono ψ (by exact_mod_cast packingNumber_anti hle)
    calc ((η / 2 ^ j : ℝ≥0) : ℝ≥0∞) * youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A)
        = 4 * (((η / 2 ^ (j + 2) : ℝ≥0) : ℝ≥0∞) *
            youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A)) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
          congr 1
          rw [pow_add]
          field_simp
          norm_num
      _ = 4 * ∫⁻ ε in I j, youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A) := by
          rw [setLIntegral_const, hlen, mul_comm (youngInv ψ _)]
      _ ≤ 4 * ∫⁻ ε in I j, g ε :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono hgm hlow) zero_le
  -- the intervals are disjoint subsets of `(0, η]`
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range k)) I := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ε hεi hεj
    rcases lt_or_gt_of_ne hij with h | h
    · -- `j ≥ i + 1`: the right end of `I j` is at most the left end of `I i`
      have : (η : ℝ) / 2 ^ (j + 1) ≤ (η : ℝ) / 2 ^ (i + 2) :=
        div_le_div_of_nonneg_left hη0 (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      linarith [hεi.1, hεj.2]
    · have : (η : ℝ) / 2 ^ (i + 1) ≤ (η : ℝ) / 2 ^ (j + 2) :=
        div_le_div_of_nonneg_left hη0 (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      linarith [hεj.1, hεi.2]
  have hsub : (⋃ j ∈ Finset.range k, I j) ⊆ Ioc (0 : ℝ) η := by
    intro ε hε
    simp only [mem_iUnion] at hε
    obtain ⟨j, -, hεj⟩ := hε
    refine ⟨lt_of_le_of_lt (div_nonneg hη0 (by positivity)) hεj.1, hεj.2.trans ?_⟩
    exact div_le_self hη0 (one_le_pow₀ one_le_two)
  calc ∑ j ∈ Finset.range k, ((η / 2 ^ j : ℝ≥0) : ℝ≥0∞) *
          youngInv ψ (packingNumber (η / 2 ^ (j + 1)) A)
      ≤ ∑ j ∈ Finset.range k, 4 * ∫⁻ ε in I j, g ε := Finset.sum_le_sum fun j _ => hterm j
    _ = 4 * ∫⁻ ε in ⋃ j ∈ Finset.range k, I j, g ε := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj (fun j _ => measurableSet_Ioc)]
    _ ≤ 4 * coveringIntegral ψ A η := by
        gcongr
        exact lintegral_mono_set hsub

/-! ### Auxiliary facts -/

theorem enorm_sub_le_add (a b c : ℝ) : ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
  calc ‖a - c‖ₑ = ‖(a - b) + (b - c)‖ₑ := by congr 1; ring
    _ ≤ _ := eNorm_add_le _ _

theorem enorm_sub_comm' (a b : ℝ) : ‖a - b‖ₑ = ‖b - a‖ₑ := by rw [← eNorm_neg, neg_sub]

theorem aemeasurable_finset_sup {ι : Type*} (I : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) : AEMeasurable (fun ω => I.sup fun i => f i ω) μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert a I ha ih =>
    simp only [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self _ _)).sup
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `ψ⁻¹(m)` is finite for finite `m`. -/
theorem IsYoung.youngInv_lt_top (hψ : IsYoung ψ) {m : ℝ≥0∞} (hm : m ≠ ⊤) : youngInv ψ m < ⊤ := by
  obtain ⟨x₁, hx₁⟩ := (hψ.tendsto_atTop.eventually_gt_atTop m.toReal).exists_forall_of_atTop
  set R := max x₁ 0
  refine lt_of_le_of_lt (youngInv_le_iff.2 fun x hx => ?_) (ENNReal.ofReal_lt_top (r := R))
  by_contra hlt
  push Not at hlt
  have hRx : R ≤ (x : ℝ) := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _) ENNReal.coe_ne_top).1 hlt
    simpa only [ENNReal.coe_toReal] using this.le
  have h1 : m.toReal < ψ x :=
    lt_of_lt_of_le (hx₁ R (le_max_left _ _)) (hψ.mono (le_max_right _ _) hRx)
  rw [youngExt_coe] at hx
  have := (ENNReal.ofReal_le_iff_le_toReal hm).1 hx
  linarith

/-! ### Theorem 2.2.4 for a finite index set -/

/-- **Theorem 2.2.4** (maximal inequality), for a finite index set `F`, with the explicit constant
`16 K C`, where `K` is a constant of the finite-maximum inequality (`FiniteMaxBound`,
Lemma 2.2.2) and `C` the constant of the increment bound `‖X_s − X_t‖_ψ ≤ C d(s, t)`:
`‖max_{s,t ∈ F, d(s,t) < δ} |X_s − X_t|‖_ψ ≤ 16 K C (∫₀^η ψ⁻¹(D(ε, F)) dε + δ ψ⁻¹(D²(η, F)))`.

The proof is the book's (pp. 148–149), with chains built from maximal `η 2⁻ʲ`-separated subsets of
`F` that need not be nested, and with a last link from each point of `F` to the `k`-th level whose
contribution vanishes as `k → ∞` (this replaces the book's "let `k` tend to infinity", which for a
semimetric need not exhaust `F`). -/
theorem orliczNormENN_iSup_lt_le_finset (hψ : IsYoung ψ) {K : ℝ≥0} (hK : FiniteMaxBound ψ K μ)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) {C : ℝ≥0}
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    (F : Finset T) (η : ℝ≥0) (δ : ℝ≥0∞) :
    orliczNormENN ψ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      16 * K * C * (coveringIntegral ψ (F : Set T) η +
        δ * youngInv ψ ((packingNumber η (F : Set T) : ℝ≥0∞) ^ 2)) := by
  classical
  set A : Set T := (F : Set T) with hA
  have hAfin : A.Finite := F.finite_toSet
  set ε : ℕ → ℝ≥0 := fun j => η / 2 ^ j with hε
  have hpk : ∀ j, packingNumber (ε j) A ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (Set.encard_ne_top_iff.2 hAfin) (packingNumber_le_encard_self A)
  -- maximal separated subsets of `F` at the dyadic scales
  have hSfin : ∀ j, (maximalSeparatedSet (ε j) A).Finite := fun j =>
    hAfin.subset maximalSeparatedSet_subset
  set S : ℕ → Finset T := fun j => (hSfin j).toFinset with hS
  have hSA : ∀ j, ∀ x ∈ S j, x ∈ F := fun j x hx =>
    maximalSeparatedSet_subset ((hSfin j).mem_toFinset.1 hx)
  have hScard : ∀ j, ((S j).card : ℝ≥0∞) ≤ (packingNumber (ε j) A : ℝ≥0∞) := by
    intro j
    have h1 : ((S j).card : ℕ∞) = (maximalSeparatedSet (ε j) A).encard :=
      ((hSfin j).encard_eq_coe_toFinset_card).symm
    have : ((S j).card : ℕ∞) ≤ packingNumber (ε j) A := by
      rw [h1, encard_maximalSeparatedSet (hpk j)]
    exact_mod_cast this
  have hcov : ∀ j, ∀ x ∈ F, ∃ y ∈ S j, edist x y ≤ ε j := by
    intro j x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet (hpk j) (show x ∈ A from hx)
    exact ⟨y, (hSfin j).mem_toFinset.2 hy, hxy⟩
  choose! π hπS hπd using hcov
  -- increments
  set Δ : T → T → Ω → ℝ≥0∞ := fun s t ω => ‖X s ω - X t ω‖ₑ with hΔ
  have hΔm : ∀ s t, AEMeasurable (Δ s t) μ := fun s t => ((hX s).sub (hX t)).eNorm
  have hΔn : ∀ s t, orliczNormENN ψ (Δ s t) μ ≤ C * edist s t := hinc
  have hΔsymm : ∀ s t ω, Δ s t ω = Δ t s ω := fun s t ω => enorm_sub_comm' _ _
  have hΔtri : ∀ a b c ω, Δ a c ω ≤ Δ a b ω + Δ b c ω := fun a b c ω => enorm_sub_le_add _ _ _
  set y₀ : ℝ≥0∞ := youngInv ψ ((packingNumber η A : ℝ≥0∞) ^ 2) with hy₀
  set I₀ : ℝ≥0∞ := coveringIntegral ψ A η with hI₀
  -- the bound at depth `k`
  have key : ∀ k : ℕ, orliczNormENN ψ
      (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), Δ s t ω) μ ≤
      4 * (K * youngInv ψ F.card * (C * ε k)) + (16 * K * C * I₀ + K * y₀ * (C * δ)) := by
    intro k
    set L : Ω → ℝ≥0∞ := fun ω => F.sup fun u => Δ u (π k u) ω with hL
    set M : ℕ → Ω → ℝ≥0∞ := fun i ω => (S (i + 1)).sup fun v => Δ v (π i v) ω with hM
    set Ch : Ω → ℝ≥0∞ := fun ω => L ω + ∑ i ∈ Finset.range k, M i ω with hCh
    -- every point is linked to the level `0` by a chain of controlled links
    have hchain : ∀ m ≤ k, ∀ t ∈ F, ∃ a ∈ S (k - m),
        ∀ ω, Δ t a ω ≤ L ω + ∑ i ∈ Finset.Ico (k - m) k, M i ω := by
      intro m
      induction m with
      | zero =>
        intro _ t ht
        refine ⟨π k t, by simpa using hπS k t ht, fun ω => ?_⟩
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
        exact Finset.le_sup (f := fun u => Δ u (π k u) ω) ht
      | succ m ih =>
        intro hm t ht
        obtain ⟨a', ha', hb⟩ := ih (by omega) t ht
        have hidx : k - (m + 1) + 1 = k - m := by omega
        refine ⟨π (k - (m + 1)) a', hπS _ a' (hSA _ a' ha'), fun ω => ?_⟩
        have hlink : Δ a' (π (k - (m + 1)) a') ω ≤ M (k - (m + 1)) ω := by
          have : a' ∈ S (k - (m + 1) + 1) := by rw [hidx]; exact ha'
          exact Finset.le_sup (f := fun v => Δ v (π (k - (m + 1)) v) ω) this
        have hsum : ∑ i ∈ Finset.Ico (k - (m + 1)) k, M i ω =
            M (k - (m + 1)) ω + ∑ i ∈ Finset.Ico (k - m) k, M i ω := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hidx]
        calc Δ t (π (k - (m + 1)) a') ω ≤ Δ t a' ω + Δ a' (π (k - (m + 1)) a') ω :=
              hΔtri _ _ _ ω
          _ ≤ (L ω + ∑ i ∈ Finset.Ico (k - m) k, M i ω) + M (k - (m + 1)) ω :=
              add_le_add (hb ω) hlink
          _ = L ω + ∑ i ∈ Finset.Ico (k - (m + 1)) k, M i ω := by rw [hsum]; ring
    have hend : ∀ t ∈ F, ∃ a ∈ S 0, ∀ ω, Δ t a ω ≤ Ch ω := by
      intro t ht
      obtain ⟨a, ha, hb⟩ := hchain k le_rfl t ht
      rw [Nat.sub_self] at ha hb
      refine ⟨a, ha, fun ω => ?_⟩
      have := hb ω
      rw [← Finset.range_eq_Ico] at this
      exact this
    choose! c₀ hc₀S hc₀b using hend
    -- representatives of the pairs of chain ends
    set P : Finset (T × T) := (F ×ˢ F).filter fun st => edist st.1 st.2 < δ with hP
    set e : T × T → T × T := fun st => (c₀ st.1, c₀ st.2) with he
    set Q : Finset (T × T) := P.image e with hQ
    have hrep : ∀ q ∈ Q, ∃ r ∈ P, e r = q := fun q hq => Finset.mem_image.1 hq
    choose! r hrP hre using hrep
    set R : Ω → ℝ≥0∞ := fun ω => Q.sup fun q => Δ (r q).1 (r q).2 ω with hR
    have hQcard : (Q.card : ℝ≥0∞) ≤ (packingNumber η A : ℝ≥0∞) ^ 2 := by
      have hsub : Q ⊆ S 0 ×ˢ S 0 := by
        intro q hq
        obtain ⟨st, hst, rfl⟩ := Finset.mem_image.1 hq
        have hst' := Finset.mem_product.1 (Finset.mem_filter.1 hst).1
        exact Finset.mem_product.2 ⟨hc₀S _ hst'.1, hc₀S _ hst'.2⟩
      have h0 : ((S 0).card : ℝ≥0∞) ≤ (packingNumber η A : ℝ≥0∞) := by
        simpa [hε] using hScard 0
      calc (Q.card : ℝ≥0∞) ≤ ((S 0 ×ˢ S 0).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = ((S 0).card : ℝ≥0∞) ^ 2 := by rw [Finset.card_product]; push_cast; ring
        _ ≤ _ := by gcongr
    -- the pointwise bound
    have hpt : ∀ ω, (⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), Δ s t ω) ≤ 4 * Ch ω + R ω := by
      intro ω
      refine iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst => ?_
      have hPst : (s, t) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, ht⟩, hst⟩
      have hQst : e (s, t) ∈ Q := Finset.mem_image_of_mem e hPst
      have hre' := hre _ hQst
      simp only [he, Prod.mk.injEq] at hre'
      obtain ⟨hr1, hr2⟩ := hre'
      have hrF := Finset.mem_product.1 (Finset.mem_filter.1 (hrP _ hQst)).1
      have hRle : Δ (r (e (s, t))).1 (r (e (s, t))).2 ω ≤ R ω :=
        Finset.le_sup (f := fun q => Δ (r q).1 (r q).2 ω) hQst
      have h1 : Δ s (c₀ s) ω ≤ Ch ω := hc₀b s hs ω
      have h2 : Δ (c₀ s) (r (e (s, t))).1 ω ≤ Ch ω := by
        rw [hΔsymm, ← hr1]; exact hc₀b _ hrF.1 ω
      have h4 : Δ (r (e (s, t))).2 (c₀ t) ω ≤ Ch ω := by
        rw [← hr2]; exact hc₀b _ hrF.2 ω
      have h5 : Δ (c₀ t) t ω ≤ Ch ω := by
        rw [hΔsymm]; exact hc₀b t ht ω
      calc Δ s t ω ≤ Δ s (c₀ s) ω + Δ (c₀ s) t ω := hΔtri _ _ _ ω
        _ ≤ Δ s (c₀ s) ω + (Δ (c₀ s) (r (e (s, t))).1 ω + (Δ (r (e (s, t))).1 (r (e (s, t))).2 ω +
              (Δ (r (e (s, t))).2 (c₀ t) ω + Δ (c₀ t) t ω))) := by
            gcongr
            refine (hΔtri _ (r (e (s, t))).1 _ ω).trans (add_le_add le_rfl ?_)
            refine (hΔtri _ (r (e (s, t))).2 _ ω).trans (add_le_add le_rfl ?_)
            exact hΔtri _ (c₀ t) _ ω
        _ ≤ Ch ω + (Ch ω + (R ω + (Ch ω + Ch ω))) := by gcongr
        _ = 4 * Ch ω + R ω := by ring
    -- the norms of the pieces
    have hLm : AEMeasurable L μ := aemeasurable_finset_sup F fun u _ => hΔm u (π k u)
    have hMm : ∀ i, AEMeasurable (M i) μ := fun i =>
      aemeasurable_finset_sup _ fun v _ => hΔm _ _
    have hChm : AEMeasurable Ch μ := hLm.add (Finset.aemeasurable_fun_sum _ fun i _ => hMm i)
    have hLn : orliczNormENN ψ L μ ≤ K * youngInv ψ F.card * (C * ε k) := by
      refine (hK.le_indexed F (fun u => Δ u (π k u)) fun u _ => hΔm _ _).trans ?_
      gcongr
      refine Finset.sup_le fun u hu => (hΔn u (π k u)).trans ?_
      gcongr
      exact hπd k u hu
    have hMn : ∀ i, orliczNormENN ψ (M i) μ ≤
        K * youngInv ψ (packingNumber (ε (i + 1)) A) * (C * ε i) := by
      intro i
      refine (hK.le_indexed (S (i + 1)) (fun v => Δ v (π i v)) fun v _ => hΔm _ _).trans ?_
      gcongr
      · exact youngInv_mono ψ (hScard (i + 1))
      · refine Finset.sup_le fun v hv => (hΔn v (π i v)).trans ?_
        gcongr
        exact hπd i v (hSA _ v hv)
    have hRn : orliczNormENN ψ R μ ≤ K * y₀ * (C * δ) := by
      refine (hK.le_indexed Q (fun q => Δ (r q).1 (r q).2) fun q _ => hΔm _ _).trans ?_
      gcongr
      · exact youngInv_mono ψ hQcard
      · refine Finset.sup_le fun q hq => (hΔn _ _).trans ?_
        gcongr
        exact (Finset.mem_filter.1 (hrP q hq)).2.le
    have hsumle : ∑ i ∈ Finset.range k, K * youngInv ψ (packingNumber (ε (i + 1)) A) * (C * ε i)
        ≤ K * C * (4 * I₀) := by
      calc ∑ i ∈ Finset.range k, K * youngInv ψ (packingNumber (ε (i + 1)) A) * (C * ε i)
          = K * C * ∑ i ∈ Finset.range k,
              ((ε i : ℝ≥0) : ℝ≥0∞) * youngInv ψ (packingNumber (ε (i + 1)) A) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ K * C * (4 * I₀) := by
            gcongr
            exact sum_le_four_coveringIntegral ψ A η k
    calc orliczNormENN ψ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), Δ s t ω) μ
        ≤ orliczNormENN ψ (fun ω => ((4 : ℝ≥0) : ℝ≥0∞) * Ch ω + R ω) μ :=
          hψ.orliczNormENN_mono fun ω => by simpa using hpt ω
      _ ≤ orliczNormENN ψ (fun ω => ((4 : ℝ≥0) : ℝ≥0∞) * Ch ω) μ + orliczNormENN ψ R μ :=
          hψ.orliczNormENN_add_le (hChm.const_mul _)
      _ ≤ (4 : ℝ≥0) * orliczNormENN ψ Ch μ + orliczNormENN ψ R μ := by
          gcongr
          exact hψ.orliczNormENN_const_mul_le 4
      _ ≤ (4 : ℝ≥0) * (orliczNormENN ψ L μ + ∑ i ∈ Finset.range k, orliczNormENN ψ (M i) μ) +
            orliczNormENN ψ R μ := by
          gcongr
          exact (hψ.orliczNormENN_add_le hLm).trans
            (add_le_add le_rfl (hψ.orliczNormENN_sum_le _ fun i _ => hMm i))
      _ ≤ (4 : ℝ≥0) * (K * youngInv ψ F.card * (C * ε k) + K * C * (4 * I₀)) +
            K * y₀ * (C * δ) := by
          gcongr
          exact (Finset.sum_le_sum fun i _ => hMn i).trans hsumle
      _ = 4 * (K * youngInv ψ F.card * (C * ε k)) + (16 * K * C * I₀ + K * y₀ * (C * δ)) := by
          push_cast
          ring
  -- let the depth tend to infinity
  have hεlim : Tendsto (fun k => ((ε k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => η * (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 (η * 0)) :=
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).const_mul η
    rw [mul_zero] at this
    have h2 : (fun k : ℕ => η * (1 / 2 : ℝ≥0) ^ k) = fun k => ε k := by
      ext k
      simp [hε, div_eq_mul_inv]
    rw [h2] at this
    exact ENNReal.tendsto_coe.2 this
  have hfin : (K : ℝ≥0∞) * youngInv ψ F.card * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hψ.youngInv_lt_top (ENNReal.natCast_ne_top _)).ne) ENNReal.coe_ne_top
  have hlim : Tendsto (fun k => 4 * (K * youngInv ψ F.card * (C * ε k)) +
      (16 * K * C * I₀ + K * y₀ * (C * δ))) atTop
      (𝓝 (0 + (16 * K * C * I₀ + K * y₀ * (C * δ)))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have h := ENNReal.Tendsto.const_mul hεlim (Or.inr hfin)
    have h4 := ENNReal.Tendsto.const_mul h (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
    simp only [mul_zero] at h4
    refine h4.congr fun k => ?_
    ring
  rw [zero_add] at hlim
  refine (ge_of_tendsto' hlim key).trans ?_
  calc 16 * K * C * I₀ + K * y₀ * (C * δ) ≤ 16 * K * C * I₀ + 16 * (K * C * (δ * y₀)) := by
        refine add_le_add le_rfl ?_
        calc (K : ℝ≥0∞) * y₀ * (C * δ) = 1 * (K * C * (δ * y₀)) := by ring
          _ ≤ 16 * (K * C * (δ * y₀)) := by gcongr; norm_num
    _ = 16 * K * C * (I₀ + δ * y₀) := by ring

/-! ### Countable and separable index sets -/

theorem aemeasurable_iSup_prop {P : Prop} {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) :
    AEMeasurable (fun ω => ⨆ (_ : P), g ω) μ := by
  by_cases h : P
  · simpa [h] using hg
  · simp [h]

theorem aemeasurable_biSup_countable {ι : Type*} {D : Set ι} (hD : D.Countable)
    {g : ι → Ω → ℝ≥0∞} (hg : ∀ i ∈ D, AEMeasurable (g i) μ) :
    AEMeasurable (fun ω => ⨆ i ∈ D, g i ω) μ := by
  have h : (fun ω => ⨆ i ∈ D, g i ω) = fun ω => ⨆ i : D, g i ω := by
    ext ω
    rw [iSup_subtype']
  rw [h]
  have := hD.to_subtype
  exact AEMeasurable.iSup fun i => hg i i.2

/-- **Theorem 2.2.4** for a countable index set `D`, with constant `16 K C`. -/
theorem orliczNormENN_iSup_lt_le_countable (hψ : IsYoung ψ) {K : ℝ≥0}
    (hK : FiniteMaxBound ψ K μ) (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) {C : ℝ≥0}
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    {D : Set T} (hD : D.Countable) (η : ℝ≥0) (δ : ℝ≥0∞) :
    orliczNormENN ψ (fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      16 * K * C * (coveringIntegral ψ D η +
        δ * youngInv ψ ((packingNumber η D : ℝ≥0∞) ^ 2)) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [hψ.orliczNormENN_zero]
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hne
  set F : ℕ → Finset T := fun n => (Finset.range n).image f with hF
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ s ∈ (F n : Set T), ⨆ t ∈ (F n : Set T), ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ with hG
  have hFsub : ∀ n, (F n : Set T) ⊆ range f := by
    intro n x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, rfl⟩
  have hFmono : Monotone F := fun m n h => Finset.image_subset_image (Finset.range_mono h)
  have hGmono : ∀ ω, Monotone fun n => G n ω := fun ω m n h =>
    iSup₂_mono' fun s hs => ⟨s, hFmono h hs, iSup₂_mono' fun t ht => ⟨t, hFmono h ht, le_rfl⟩⟩
  have hGm : ∀ n, AEMeasurable (G n) μ := fun n =>
    aemeasurable_biSup_countable (F n).countable_toSet fun s _ =>
      aemeasurable_biSup_countable (F n).countable_toSet fun t _ =>
        aemeasurable_iSup_prop ((hX s).sub (hX t)).eNorm
  have hle : ∀ ω, (⨆ s ∈ range f, ⨆ t ∈ range f, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ)
      ≤ ⨆ n, G n ω := by
    intro ω
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst => ?_
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨j, rfl⟩ := ht
    refine le_iSup_of_le (max i j + 1) ?_
    have hi : f i ∈ (F (max i j + 1) : Set T) :=
      Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    have hj : f j ∈ (F (max i j + 1) : Set T) :=
      Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    exact le_iSup₂_of_le (f i) hi (le_iSup₂_of_le (f j) hj (le_iSup_of_le hst le_rfl))
  calc orliczNormENN ψ
        (fun ω => ⨆ s ∈ range f, ⨆ t ∈ range f, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN ψ (fun ω => ⨆ n, G n ω) μ := hψ.orliczNormENN_mono hle
    _ ≤ ⨆ n, orliczNormENN ψ (G n) μ := hψ.orliczNormENN_iSup_le hGm hGmono
    _ ≤ _ := by
        refine iSup_le fun n => (orliczNormENN_iSup_lt_le_finset hψ hK X hX hinc (F n) η δ).trans ?_
        gcongr
        · exact coveringIntegral_mono_set (hFsub n) η
        · exact youngInv_mono ψ (by gcongr; exact_mod_cast packingNumber_mono_set (hFsub n) η)

/-- **Theorem 2.2.4** for a separable process, with constant `16 K C`. Separability is in the
sense of the footnote on p. 147: for the given `δ`, the supremum of the increments over `T` is
almost surely at most the supremum over a countable subset `D`. -/
theorem orliczNormENN_iSup_lt_le_of_separable (hψ : IsYoung ψ) {K : ℝ≥0}
    (hK : FiniteMaxBound ψ K μ) (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) {C : ℝ≥0}
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    {D : Set T} (hD : D.Countable) (δ : ℝ≥0∞)
    (hsep : (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) (η : ℝ≥0) :
    orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      16 * K * C * (coveringIntegral ψ (univ : Set T) η +
        δ * youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2)) := by
  refine (hψ.orliczNormENN_mono_ae hsep).trans
    ((orliczNormENN_iSup_lt_le_countable hψ hK X hX hinc hD η δ).trans ?_)
  gcongr
  · exact coveringIntegral_mono_set (subset_univ D) η
  · exact youngInv_mono ψ (by gcongr; exact_mod_cast packingNumber_mono_set (subset_univ D) η)

/-- **Theorem 2.2.4** (maximal inequality, p. 147). For a Young function `ψ` with the growth
condition of the theorem, there is a constant `K`, depending only on `ψ`, such that for every
probability space, every separable process `{X_t : t ∈ T}` on a semimetric space with
`‖X_s − X_t‖_ψ ≤ C d(s, t)`, and every `η`, `δ`,
`‖sup_{d(s,t) < δ} |X_s − X_t|‖_ψ ≤ K C (∫₀^η ψ⁻¹(D(ε, d)) dε + δ ψ⁻¹(D²(η, d)))`.
This is the strict form of the separability footnote; the book's display has `d(s, t) ≤ δ`, which
is `IsYoung.exists_maximalInequality_le`.
The book's constant depends on `ψ` and `C`; here `C` enters as a factor. The book's hypothesis
that `ψ` is nondecreasing is implied by `IsYoung ψ`, and `η, δ > 0` are not needed. -/
theorem IsYoung.exists_maximalInequality (hψ : IsYoung ψ) (hg : GrowthCondition ψ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable → ∀ δ : ℝ≥0∞,
      ((fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ η : ℝ≥0,
      orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * (coveringIntegral ψ (univ : Set T) η +
          δ * youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2)) := by
  obtain ⟨K₀, hK₀⟩ := hψ.exists_finiteMaxBound hg
  refine ⟨16 * K₀, fun {Ω} _ μ _ {T} _ X hX C hinc D hD δ hsep η => ?_⟩
  have := orliczNormENN_iSup_lt_le_of_separable hψ (hK₀ μ) X hX hinc hD δ hsep η
  convert this using 2
  push_cast
  ring

/-! ### Corollary 2.2.5 -/

theorem packingNumber_le_one_of_ediam_le {A : Set T} {η : ℝ≥0} (h : ediam A ≤ η) :
    packingNumber η A ≤ 1 := by
  refine iSup_le fun C => iSup_le fun hCA => iSup_le fun hsep => ?_
  refine Set.encard_le_one_iff.2 fun a b ha hb => ?_
  by_contra hab
  have h1 := hsep ha hb hab
  have h2 : edist a b ≤ η := (edist_le_ediam_of_mem (hCA ha) (hCA hb)).trans h
  exact absurd h1 (not_lt.2 h2)

theorem coveringIntegral_ge {A : Set T} (hA : A.Nonempty) (η : ℝ≥0) :
    (η : ℝ≥0∞) * youngInv ψ 1 ≤ coveringIntegral ψ A η := by
  calc (η : ℝ≥0∞) * youngInv ψ 1 = ∫⁻ ε in Ioc (0 : ℝ) η, youngInv ψ 1 := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
    _ ≤ coveringIntegral ψ A η := by
        refine lintegral_mono fun ε => youngInv_mono ψ ?_
        have : (1 : ℕ∞) ≤ packingNumber ε.toNNReal A :=
          Order.one_le_iff_pos.2 (packingNumber_pos_iff.2 hA)
        exact_mod_cast this

/-- **Corollary 2.2.5** (p. 148). There is a constant `K`, depending only on `ψ`, such that for a
separable process with `‖X_s − X_t‖_ψ ≤ C d(s, t)` and any `η` at least the diameter of `T`,
`‖sup_{s,t} |X_s − X_t|‖_ψ ≤ K C ∫₀^η ψ⁻¹(D(ε, d)) dε`. The book takes `η = diam T`; when the
diameter is infinite the book's bound is infinite and there is nothing to prove. -/
theorem IsYoung.exists_maximalInequality_diam (hψ : IsYoung ψ) (hg : GrowthCondition ψ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ η : ℝ≥0, ediam (univ : Set T) ≤ η →
      orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * coveringIntegral ψ (univ : Set T) η := by
  obtain ⟨K₁, hK₁⟩ := hψ.exists_maximalInequality hg
  refine ⟨2 * K₁, fun {Ω} _ μ _ {T} _ X hX C hinc D hD hsep η hdiam => ?_⟩
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [hψ.orliczNormENN_zero]
  set I := coveringIntegral ψ (univ : Set T) η with hI
  set y := youngInv ψ 1 with hy
  set A : ℝ≥0∞ := K₁ * C * (I + η * y) with hA
  -- every pair is within `η + r` for `r > 0`
  have hall : ∀ r : ℝ≥0, 0 < r → ∀ s t : T, edist s t < ((η + r : ℝ≥0) : ℝ≥0∞) := by
    intro r hr s t
    calc edist s t ≤ η := (edist_le_ediam_of_mem (mem_univ s) (mem_univ t)).trans hdiam
      _ < ((η + r : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast lt_add_of_pos_right _ hr
  have hbound : ∀ r : ℝ≥0, 0 < r →
      orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤ A + K₁ * C * (r * y) := by
    intro r hr
    have hres : ∀ (S : Set T) ω, (⨆ s ∈ S, ⨆ t ∈ S,
        ⨆ (_ : edist s t < ((η + r : ℝ≥0) : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ) =
        ⨆ s ∈ S, ⨆ t ∈ S, ‖X s ω - X t ω‖ₑ := by
      intro S ω
      simp only [iSup_pos (hall r hr _ _)]
    have hres' : ∀ ω, (⨆ s, ⨆ t, ⨆ (_ : edist s t < ((η + r : ℝ≥0) : ℝ≥0∞)),
        ‖X s ω - X t ω‖ₑ) = ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ := by
      intro ω
      simp only [iSup_pos (hall r hr _ _)]
    have hsep' : (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < ((η + r : ℝ≥0) : ℝ≥0∞)),
        ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ] fun ω => ⨆ s ∈ D, ⨆ t ∈ D,
          ⨆ (_ : edist s t < ((η + r : ℝ≥0) : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ := by
      filter_upwards [hsep] with ω hω
      rw [hres' ω, hres D ω]
      exact hω
    have h := hK₁ μ X hX C hinc D hD _ hsep' η
    have hfun : (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < ((η + r : ℝ≥0) : ℝ≥0∞)),
        ‖X s ω - X t ω‖ₑ) = fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ := funext hres'
    rw [hfun] at h
    refine h.trans ?_
    have hpk : youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2) ≤ y := by
      refine youngInv_mono ψ ?_
      have h1 : (packingNumber η (univ : Set T) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast packingNumber_le_one_of_ediam_le hdiam
      calc (packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := one_pow 2
    calc (K₁ : ℝ≥0∞) * C * (I + ((η + r : ℝ≥0) : ℝ≥0∞) *
          youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2))
        ≤ K₁ * C * (I + ((η + r : ℝ≥0) : ℝ≥0∞) * y) := by gcongr
      _ = A + K₁ * C * (r * y) := by rw [hA]; push_cast; ring
  -- let `r → 0`
  have hyfin : y ≠ ⊤ := (hψ.youngInv_lt_top ENNReal.one_ne_top).ne
  have hlim : Tendsto (fun n : ℕ => A + K₁ * C * (((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) * y)) atTop
      (𝓝 (A + 0)) := by
    refine Tendsto.add tendsto_const_nhds ?_
    have h0 : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero]
      refine ENNReal.tendsto_coe.2 ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr hyfin)
    have h2 := ENNReal.Tendsto.const_mul (a := (K₁ : ℝ≥0∞) * C) h1
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
    simpa using h2
  rw [add_zero] at hlim
  refine (ge_of_tendsto' hlim fun n => hbound _ (by positivity)).trans ?_
  -- absorb the second term into the integral
  have hge : (η : ℝ≥0∞) * y ≤ I := coveringIntegral_ge univ_nonempty η
  calc A = K₁ * C * (I + η * y) := rfl
    _ ≤ K₁ * C * (I + I) := by gcongr
    _ = ((2 * K₁ : ℝ≥0) : ℝ≥0∞) * C * I := by push_cast; ring

/-! ### The book's non-strict form -/

/-- **Theorem 2.2.4** in the book's form, with `d(s, t) ≤ δ` (p. 147) and `δ > 0`: for every
separable process (separability for every radius, in the sense of the footnote),
`‖sup_{d(s,t) ≤ δ} |X_s − X_t|‖_ψ ≤ K C (∫₀^η ψ⁻¹(D(ε, d)) dε + δ ψ⁻¹(D²(η, d)))`.
It follows from the strict form at radii `δ' ↓ δ`. As everywhere in this library, the Orlicz norm
is computed with lower integrals; the supremum over `d(s, t) ≤ δ` is dominated by the
almost-surely measurable suprema over `d(s, t) < δ'`. -/
theorem IsYoung.exists_maximalInequality_le (hψ : IsYoung ψ) (hg : GrowthCondition ψ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ η δ : ℝ≥0, 0 < δ →
      orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * (coveringIntegral ψ (univ : Set T) η +
          δ * youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2)) := by
  obtain ⟨K, hK⟩ := hψ.exists_maximalInequality hg
  refine ⟨K, fun {Ω} _ μ _ {T} _ X hX C hinc D hD hsep η δ hδ => ?_⟩
  set I := coveringIntegral ψ (univ : Set T) η
  set y := youngInv ψ ((packingNumber η (univ : Set T) : ℝ≥0∞) ^ 2)
  have hbound : ∀ r : ℝ≥0, 0 < r →
      orliczNormENN ψ (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * (I + ((δ + r : ℝ≥0) : ℝ≥0∞) * y) := by
    intro r hr
    refine (hψ.orliczNormENN_mono fun ω => ?_).trans
      (hK μ X hX C hinc D hD _ (hsep ((δ + r : ℝ≥0) : ℝ≥0∞)) η)
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have : edist s t < ((δ + r : ℝ≥0) : ℝ≥0∞) :=
      lt_of_le_of_lt hst (by exact_mod_cast lt_add_of_pos_right _ hr)
    exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le this le_rfl))
  by_cases hy : y = ⊤
  · -- both sides are `K C ∞` (or both are dominated by it)
    refine (hbound 1 one_pos).trans (le_of_eq ?_)
    have hδ' : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (add_pos hδ one_pos).ne'
    rw [hy, ENNReal.mul_top h1, ENNReal.mul_top hδ']
  have hlim : Tendsto (fun n : ℕ => K * C * (I + δ * y) + K * C * (((1 / (n + 1) : ℝ≥0) :
      ℝ≥0∞) * y)) atTop (𝓝 (K * C * (I + δ * y) + 0)) := by
    refine Tendsto.add tendsto_const_nhds ?_
    have h0 : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero]
      refine ENNReal.tendsto_coe.2 ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr hy)
    have h2 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞) * C) h1
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
    simpa using h2
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => (hbound (1 / (n + 1)) (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.coe_add]
  ring

end EmpiricalProcess
