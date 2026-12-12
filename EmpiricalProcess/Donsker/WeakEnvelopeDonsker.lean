/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeakEnvelopeChain
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.Equicontinuity
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Entropy.Packing

/-!
# Donsker classes with weak `L₂` brackets and an envelope with a weak second moment

van der Vaart and Wellner (2023), **Theorem 2.5.8** (p. 195): a class `𝓕` of measurable
functions with
`∫₀^∞ √(log N_[](ε, 𝓕, L_{2,∞}(P))) dε + ∫₀^∞ √(log N(ε, 𝓕, L₂(P))) dε < ∞`
whose envelope has a weak second moment, `P(F > x) = o(x⁻²)`, is `P`-Donsker. This is the
strengthening of Theorem 2.5.6 announced in the remark on p. 194: the envelope need not be
square integrable, and the brackets are measured in the weak `L₂` pseudonorm
`‖f‖_{P,2,∞} = (sup_{x > 0} x² P(|f| > x))^{1/2}`.

## Main results

* `isDonskerL2_of_weakL2Bracketing`: **Theorem 2.5.8** in the library's `L₂(P)` form
  `IsDonskerL2` (members in `L₂(P)`, total boundedness, asymptotic `L₂(P)`-equicontinuity).
* `isDonsker_of_weakL2Bracketing`: **Theorem 2.5.8**, `P`-Donsker in the book's sense
  (`IsDonsker`, weak convergence in `ℓ^∞(𝓕)` to a tight limit), for a nonempty class.
* `eventually_measure_empProc_le_of_weakL2Bracketing`: the asymptotic equicontinuity on
  `(𝒳ⁿ, Pⁿ)`.

## Hypotheses compared with the book

* Entropy integrals: `∫₀¹ √(1 + log N) dε` in place of `∫₀^∞ √(log N) dε`
  (`weakL2BracketingIntegral P 1 𝓕 ≠ ⊤`, `l2PackingIntegral P 1 𝓕 ≠ ⊤`). Finiteness of the book's
  integrals implies finiteness of these (`√(1 + a) ≤ 1 + √a`), so the hypothesis is weaker.
* The `L₂(P)` covering numbers of the book are replaced by packing numbers `D(ε, 𝓕, L₂(P))`,
  the library's convention (`EmpiricalProcess.Entropy.Packing`). Since
  `N(ε) ≤ D(ε) ≤ N(ε/2)` (p. 147), the two integrals are finite together. A form of the
  comparison (`N(2ε) ≤ D(ε)` and `D(2ε) ≤ N(ε)`) and the book's covering-number form (without
  the hypothesis `𝓕 ⊆ L₂(P)`) are in `EmpiricalProcess.Bracketing.WeakL2Covering`
  (`isDonsker_of_weakL2Bracketing_covering`). With open balls and strict separation the book's
  `N(ε) ≤ D(ε)` can fail at the boundary: for `T = {0, 1}` with `d(0, 1) = 1` and `ε = 1`,
  `D = 1` and `N = 2`.
* Weak `L₂` brackets need only measurable endpoints (the book asks for endpoints of finite norm);
  dropping a requirement only lowers bracketing numbers, so this is weaker than the book.
* The members are assumed in `L₂(P)`. In the book this is implicit: covering numbers in `L₂(P)`
  are defined for a subset of `L₂(P)` with balls centred at functions of finite norm
  (Definition 2.1.5, p. 132), so a finite covering integral forces `𝓕 ⊆ L₂(P)`. The library's
  packing numbers do not, so `L₂` membership is stated separately. It does not follow from the
  other hypotheses: a single function `f` with `P(|f| > x) = o(x⁻²)` but `P f² = ∞` has packing
  and bracketing numbers `1` and is not Donsker (`𝔾ₙ f` is not tight when `P f² = ∞`, by the
  converse of the central limit theorem, `IsDonsker.memLp_two`); a concrete instance is
  `not_isDonsker_singleton_spikeWeight` in `EmpiricalProcess.Bracketing.WeakL2Covering`.
* The envelope is a measurable function `G ≥ |f|` with `x² P(G > x) → 0`. The book's envelope
  `F = sup_f |f|` may be non-measurable and its weak second moment is then read with outer
  probability; the measurable cover `F*` has `P(F* > x) = P*(F > x)`, so a measurable envelope
  with a weak second moment exists exactly when the book's condition holds (measurable covers,
  §1.2). That equivalence is not formalized here.
* `IsDonsker` needs a nonempty class (the library's weak convergence statement); `IsDonskerL2`
  does not.

## Proof

The book's chaining argument (pp. 195–197) through `EmpiricalProcess.Donsker.WeakEnvelopeChain`,
applied not to `𝓕` but to the class `𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}` of close differences,
with nested partitions of `𝓕_δ` at levels `q ≥ q₀` obtained from the partitions of `𝓕` into
intersections of weak `L₂` brackets and `L₂(P)`-balls of radius `2^{-q}` (pairs of cells, one for
each of `f` and `g`, with brackets `[l_f − u_g, u_f − l_g]` clipped at `±2G`). The book applies
Theorem 1.5.6 to the partition of `𝓕` itself; here the chain over `𝓕_δ` gives asymptotic
`L₂(P)`-equicontinuity directly: `𝔾ₙ h = 𝔾ₙ(h − π₀ h) + 𝔾ₙ(π₀ h)`, the first term small in outer
mean by the chaining bound once `q₀` is large, and the second a maximum over the finitely many
level-`q₀` representatives, each in `𝓕_δ`, so of variance below `δ²` (Chebyshev's inequality).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Weak `L₂` bracketing numbers and `L₂` packing integrals -/

/-- Weak `L₂` brackets (p. 194): measurable endpoints. -/
def WeakL2Admissible (_P : Measure 𝒳) (l u : 𝒳 → ℝ) : Prop := Measurable l ∧ Measurable u

/-- Bracket size `‖u − l‖_{P,2,∞}`. -/
noncomputable def weakL2BracketSize (P : Measure 𝒳) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  weakL2Norm P (u - l)

/-- `N_[](ε, 𝓕, L_{2,∞}(P))` (p. 194). -/
noncomputable def weakL2BracketingNumber (P : Measure 𝒳) (ε : ℝ≥0∞) (F : Set (𝒳 → ℝ)) : ℕ∞ :=
  bracketingNumber (WeakL2Admissible P) (weakL2BracketSize P) ε F

/-- `∫₀^δ √(1 + log N_[](ε, 𝓕, L_{2,∞}(P))) dε`, in extended values. -/
noncomputable def weakL2BracketingIntegral (P : Measure 𝒳) (δ : ℝ) (F : Set (𝒳 → ℝ)) :
    ℝ≥0∞ :=
  bracketingIntegral (WeakL2Admissible P) (weakL2BracketSize P) δ F

/-- `∫₀^δ √(1 + log D(ε, 𝓕, L₂(P))) dε` with packing numbers, in extended values. -/
noncomputable def l2PackingIntegral (P : Measure 𝒳) (δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ, entropyIntegrand (lpPackingNumber 2 P (ENNReal.ofReal ε) F)

/-! ### Dyadic sums of an antitone entropy function -/

section Dyadic

variable {N : ℝ≥0∞ → ℕ∞}

/-- A finite entropy integral forces `N(ε) < ∞` for every `ε > 0`. -/
theorem ne_top_of_lintegral_entropyIntegrand_ne_top (hN : Antitone N) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∫⁻ ε in Ioc 0 δ, entropyIntegrand (N (ENNReal.ofReal ε)) ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) : N (ENNReal.ofReal ε) ≠ ⊤ := by
  intro htop
  apply hJ
  refine eq_top_iff.mpr ?_
  have hm : 0 < min ε δ := lt_min hε hδ
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioc 0 (min ε δ), (⊤ : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioc,
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    _ ≤ ∫⁻ t in Ioc 0 (min ε δ), entropyIntegrand (N (ENNReal.ofReal t)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have hle := hN (ENNReal.ofReal_le_ofReal (ht.2.trans (min_le_left ε δ)))
        rw [htop, top_le_iff] at hle
        simp [entropyIntegrand, hle]
    _ ≤ ∫⁻ t in Ioc 0 δ, entropyIntegrand (N (ENNReal.ofReal t)) :=
        lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right ε δ))

/-- `Σ_{p ≤ Q} δ 2^{-p} √L(N(δ 2^{-p})) ≤ 2 ∫₀^δ √(1 + log N)` for an antitone entropy function
(the dyadic comparison of `sum_dyadic_entropy_le`, for any antitone `N`). -/
theorem sum_dyadic_entropyLog_le (hN : Antitone N) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∫⁻ ε in Ioc 0 δ, entropyIntegrand (N (ENNReal.ofReal ε)) ≠ ⊤) (Q : ℕ) :
    ∑ p ∈ Finset.range (Q + 1), δ / 2 ^ p * √(entropyLog (N (ENNReal.ofReal (δ / 2 ^ p))).toNat)
      ≤ 2 * (∫⁻ ε in Ioc 0 δ, entropyIntegrand (N (ENNReal.ofReal ε))).toReal := by
  set J := ∫⁻ ε in Ioc 0 δ, entropyIntegrand (N (ENNReal.ofReal ε)) with hJdef
  have hanti : Antitone fun ε : ℝ ↦ entropyIntegrand (N (ENNReal.ofReal ε)) :=
    fun _ _ h ↦ entropyIntegrand_mono (hN (ENNReal.ofReal_le_ofReal h))
  have he_anti : Antitone fun p : ℕ ↦ δ / 2 ^ p := fun m n h ↦
    div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ one_le_two h)
  have hterm : ∀ p : ℕ,
      ENNReal.ofReal (δ / 2 ^ p * √(entropyLog (N (ENNReal.ofReal (δ / 2 ^ p))).toNat))
        ≤ 2 * ∫⁻ x in Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
          entropyIntegrand (N (ENNReal.ofReal x)) := by
    intro p
    have hsub : δ / 2 ^ p - δ / 2 ^ (p + 1) = δ / 2 ^ p / 2 := by
      rw [pow_succ]; field_simp; ring
    have hval : entropyIntegrand (N (ENNReal.ofReal (δ / 2 ^ p))) =
        ENNReal.ofReal √(entropyLog (N (ENNReal.ofReal (δ / 2 ^ p))).toNat) :=
      entropyIntegrand_eq_of_ne_top
        (ne_top_of_lintegral_entropyIntegrand_ne_top hN hδ hJ (by positivity))
    calc ENNReal.ofReal (δ / 2 ^ p * √(entropyLog (N (ENNReal.ofReal (δ / 2 ^ p))).toNat))
        = 2 * (ENNReal.ofReal (δ / 2 ^ p - δ / 2 ^ (p + 1))
            * entropyIntegrand (N (ENNReal.ofReal (δ / 2 ^ p)))) := by
          rw [hval, hsub, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by
          gcongr
          exact ofReal_sub_mul_le_setLIntegral_Ioc hanti _ _
  have hdisj : PairwiseDisjoint (↑(Finset.range (Q + 1)) : Set ℕ)
      fun p ↦ Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p) := by
    have h := Antitone.pairwise_disjoint_on_Ioc_succ he_anti
    simp only [Order.succ_eq_add_one] at h
    exact h.set_pairwise _
  have hunion : (⋃ p ∈ Finset.range (Q + 1), Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p)) ⊆ Ioc 0 δ := by
    refine iUnion₂_subset fun p _ ↦ Ioc_subset_Ioc (by positivity) ?_
    simpa using he_anti (Nat.zero_le p)
  have hsum : ENNReal.ofReal (∑ p ∈ Finset.range (Q + 1),
      δ / 2 ^ p * √(entropyLog (N (ENNReal.ofReal (δ / 2 ^ p))).toNat)) ≤ 2 * J := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by positivity]
    calc _ ≤ ∑ p ∈ Finset.range (Q + 1), 2 * ∫⁻ x in Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
              entropyIntegrand (N (ENNReal.ofReal x)) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = 2 * ∫⁻ x in ⋃ p ∈ Finset.range (Q + 1), Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
              entropyIntegrand (N (ENNReal.ofReal x)) := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
      _ ≤ 2 * J := by
          gcongr
          exact lintegral_mono_set hunion
  have h2J : 2 * J ≠ ⊤ := ENNReal.mul_ne_top (by simp) hJ
  have := (ENNReal.ofReal_le_iff_le_toReal h2J).mp hsum
  simpa [ENNReal.toReal_mul] using this

end Dyadic

/-! ### Nets from packing numbers -/

/-- A finite packing number `D = D(ε, 𝓕, L_r(Q))` gives a net `S ⊆ 𝓕` of at most `D` points:
every member of `𝓕` is within `ε` of `S` (a maximal `ε`-separated subset). -/
theorem exists_finset_net_card_le_lpPackingNumber {r : ℝ≥0∞} {Q : Measure 𝒳} {ε : ℝ≥0∞}
    {𝓕 : Set (𝒳 → ℝ)} (h : lpPackingNumber r Q ε 𝓕 ≠ ⊤) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      S.card ≤ (lpPackingNumber r Q ε 𝓕).toNat ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r Q ≤ ε := by
  classical
  obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber h
  have hfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ h)
  refine ⟨hfin.toFinset, by simpa using hS, ?_, fun f hf => ?_⟩
  · have := hfin.encard_eq_coe_toFinset_card
    rw [hcard] at this
    rw [this, ENat.toNat_natCast]
  by_contra hfar
  push Not at hfar
  have hfar' : ∀ g ∈ S, ε < eLpNorm (f - g) r Q := fun g hg =>
    hfar g (hfin.mem_toFinset.2 hg)
  have hfS : f ∉ S := fun hfS => by
    have := hfar' f hfS
    simp at this
  have hsep' : (insert f S).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) := by
    refine Set.pairwise_insert.2 ⟨hsep, fun g hg _ => ⟨hfar' g hg, ?_⟩⟩
    rw [eLpNorm_sub_comm]
    exact hfar' g hg
  have hle : (insert f S).encard ≤ lpPackingNumber r Q ε 𝓕 :=
    le_iSup₂_of_le (insert f S) (insert_subset hf hS) (le_iSup_of_le hsep' le_rfl)
  rw [encard_insert_of_notMem hfS, hcard] at hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hn] at hle
  have := (Nat.cast_le (α := ℕ∞)).1 (by exact_mod_cast hle : ((n + 1 : ℕ) : ℕ∞) ≤ n)
  omega

/-! ### Weak second moments under scaling -/

/-- A weak second moment is preserved by positive scaling. -/
theorem HasWeakSecondMoment.const_mul {P : Measure 𝒳} {G : 𝒳 → ℝ}
    (hw : HasWeakSecondMoment P G) {k : ℝ≥0} (hk : 0 < k) :
    HasWeakSecondMoment P fun z => k * G z := by
  have hdiv : Tendsto (fun x : ℝ≥0 => x / k) atTop atTop := tendsto_id.atTop_div_const hk
  have h := ENNReal.Tendsto.const_mul (a := (k : ℝ≥0∞) ^ 2) (hw.comp hdiv)
    (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hset : {z | ((x / k : ℝ≥0) : ℝ) < G z} = {z | (x : ℝ) < k * G z} := by
    ext z
    simp only [mem_ofPred_eq, NNReal.coe_div]
    rw [div_lt_iff₀ (by exact_mod_cast hk), mul_comm]
  rw [hset, ← mul_assoc, ← mul_pow, ENNReal.coe_div hk.ne', ENNReal.mul_div_cancel
    (by exact_mod_cast hk.ne') ENNReal.coe_ne_top]

/-! ### Level covers of `𝓕` -/

/-- Level covers of a class `𝓕` (proof of Theorem 2.5.8, p. 195): at every level `q`, a cover of
`𝓕` by `Nb q` measurable weak `L₂` brackets of size `< 2^{-q}`, a choice of bracket for each
member, and a finite `2^{-q}`-net `S q ⊆ 𝓕` in `L₂(P)` with a choice of net point for each
member. -/
structure WeakL2LevelCover (P : Measure 𝒳) (F : Set (𝒳 → ℝ)) where
  /-- Number of brackets at level `q`. -/
  Nb : ℕ → ℕ
  /-- Lower bracket endpoints. -/
  lb : (q : ℕ) → Fin (Nb q) → 𝒳 → ℝ
  /-- Upper bracket endpoints. -/
  ub : (q : ℕ) → Fin (Nb q) → 𝒳 → ℝ
  meas : ∀ q i, Measurable (lb q i) ∧ Measurable (ub q i)
  size : ∀ q i, weakL2Norm P (ub q i - lb q i) < ENNReal.ofReal (1 / 2 ^ q)
  le : ∀ q i, lb q i ≤ ub q i
  /-- The chosen bracket of a member. -/
  bcell : (q : ℕ) → F → Fin (Nb q)
  bmem : ∀ q (f : F), lb q (bcell q f) ≤ f ∧ (f : 𝒳 → ℝ) ≤ ub q (bcell q f)
  /-- The net at level `q`. -/
  S : ℕ → Finset (𝒳 → ℝ)
  S_sub : ∀ q, (S q : Set (𝒳 → ℝ)) ⊆ F
  /-- The chosen net point of a member. -/
  scell : (q : ℕ) → F → S q
  snet : ∀ q (f : F), eLpNorm ((f : 𝒳 → ℝ) - (scell q f : 𝒳 → ℝ)) 2 P ≤
    ENNReal.ofReal (1 / 2 ^ q)
  Nb_le : ∀ q, Nb q ≤ (weakL2BracketingNumber P (ENNReal.ofReal (1 / 2 ^ q)) F).toNat
  S_card_le : ∀ q, (S q).card ≤ (lpPackingNumber 2 P (ENNReal.ofReal (1 / 2 ^ q)) F).toNat

/-- Level covers exist when all weak `L₂` bracketing numbers and `L₂(P)` packing numbers at the
dyadic radii are finite. -/
theorem exists_weakL2LevelCover {P : Measure 𝒳} {F : Set (𝒳 → ℝ)}
    (hb : ∀ q : ℕ, weakL2BracketingNumber P (ENNReal.ofReal (1 / 2 ^ q)) F ≠ ⊤)
    (hs : ∀ q : ℕ, lpPackingNumber 2 P (ENNReal.ofReal (1 / 2 ^ q)) F ≠ ⊤) :
    Nonempty (WeakL2LevelCover P F) := by
  choose b hbc using fun q => exists_cover_of_bracketingNumber_ne_top (hb q)
  choose S hSsub hScard hSnet using fun q => exists_finset_net_card_le_lpPackingNumber (hs q)
  choose bc hbcm using fun q (f : F) => (hbc q).2 f f.2
  choose sc hscm hscn using fun q (f : F) => hSnet q f f.2
  exact ⟨{ Nb := fun q => (weakL2BracketingNumber P (ENNReal.ofReal (1 / 2 ^ q)) F).toNat
           lb := fun q i => (b q i).1
           ub := fun q i => (b q i).2
           meas := fun q i => ((hbc q).1 i).1
           size := fun q i => ((hbc q).1 i).2.2
           le := fun q i => ((hbc q).1 i).2.1
           bcell := bc
           bmem := hbcm
           S := S
           S_sub := hSsub
           scell := fun q f => ⟨sc q f, hscm q f⟩
           snet := hscn
           Nb_le := fun q => le_rfl
           S_card_le := hScard }⟩

namespace WeakL2LevelCover

variable {P : Measure 𝒳} {F : Set (𝒳 → ℝ)} (L : WeakL2LevelCover P F)

/-- `β_q = √L(N_[](2^{-q})) + √L(#S_q)`, the entropy at level `q`. -/
noncomputable def beta (q : ℕ) : ℝ :=
  √(entropyLog (L.Nb q)) + √(entropyLog (L.S q).card)

theorem beta_nonneg (q : ℕ) : 0 ≤ L.beta q := by unfold beta; positivity

/-- The cell index of a difference `f − g` at level `q`: brackets and net points of `f` and `g`. -/
abbrev CellIdx (q : ℕ) : Type _ := (Fin (L.Nb q) × L.S q) × (Fin (L.Nb q) × L.S q)

/-- The chosen pair `(f, g)` of close members with `h = f − g`. -/
noncomputable def diffPair {δ : ℝ} (h : closeDiffs P F δ) : (𝒳 → ℝ) × (𝒳 → ℝ) :=
  Classical.choose h.2

theorem diffPair_spec {δ : ℝ} (h : closeDiffs P F δ) :
    diffPair h ∈ closePairs P F δ ∧ (diffPair h).1 - (diffPair h).2 = h :=
  Classical.choose_spec h.2

theorem diffPair_fst_mem {δ : ℝ} (h : closeDiffs P F δ) : (diffPair h).1 ∈ F :=
  (diffPair_spec h).1.1

theorem diffPair_snd_mem {δ : ℝ} (h : closeDiffs P F δ) : (diffPair h).2 ∈ F :=
  (diffPair_spec h).1.2.1

/-- The cell code of `h = f − g` at level `q`. -/
noncomputable def code {δ : ℝ} (q : ℕ) (h : closeDiffs P F δ) : L.CellIdx q :=
  ((L.bcell q ⟨_, diffPair_fst_mem h⟩, L.scell q ⟨_, diffPair_fst_mem h⟩),
    (L.bcell q ⟨_, diffPair_snd_mem h⟩, L.scell q ⟨_, diffPair_snd_mem h⟩))

/-- **The chain over `𝓕_δ`** from level `q₀` on: level `p` of the chain is level `q₀ + p` of the
cover, cells are cell codes, and the bracket of a code `((b₁, s₁), (b₂, s₂))` is
`[max(l_{b₁} − u_{b₂}, −2G), min(u_{b₁} − l_{b₂}, 2G)]`. -/
noncomputable def diffChain {G : 𝒳 → ℝ} (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (q₀ : ℕ) (δ : ℝ) :
    CellChain (closeDiffs P F δ) where
  N p := Fintype.card (L.CellIdx (q₀ + p))
  cell p h := Fintype.equivFin _ (L.code (q₀ + p) h)
  l p i := fun x => max (L.lb (q₀ + p) ((Fintype.equivFin _).symm i).1.1 x -
    L.ub (q₀ + p) ((Fintype.equivFin _).symm i).2.1 x) (-(2 * G x))
  u p i := fun x => min (L.ub (q₀ + p) ((Fintype.equivFin _).symm i).1.1 x -
    L.lb (q₀ + p) ((Fintype.equivFin _).symm i).2.1 x) (2 * G x)
  l_cell_le p h := by
    intro x
    simp only [Equiv.symm_apply_apply, code]
    have hspec := diffPair_spec h
    have h1 := (L.bmem (q₀ + p) ⟨_, diffPair_fst_mem h⟩).1 x
    have h2 := (L.bmem (q₀ + p) ⟨_, diffPair_snd_mem h⟩).2 x
    have g1 := abs_le.1 (hG _ (diffPair_fst_mem h) x)
    have g2 := abs_le.1 (hG _ (diffPair_snd_mem h) x)
    have hx : (h : 𝒳 → ℝ) x = (diffPair h).1 x - (diffPair h).2 x := by
      rw [← hspec.2]; rfl
    rw [hx]
    refine max_le ?_ ?_
    · simp only at h1 h2; linarith
    · linarith
  le_u_cell p h := by
    intro x
    simp only [Equiv.symm_apply_apply, code]
    have hspec := diffPair_spec h
    have h1 := (L.bmem (q₀ + p) ⟨_, diffPair_fst_mem h⟩).2 x
    have h2 := (L.bmem (q₀ + p) ⟨_, diffPair_snd_mem h⟩).1 x
    have g1 := abs_le.1 (hG _ (diffPair_fst_mem h) x)
    have g2 := abs_le.1 (hG _ (diffPair_snd_mem h) x)
    have hx : (h : 𝒳 → ℝ) x = (diffPair h).1 x - (diffPair h).2 x := by
      rw [← hspec.2]; rfl
    rw [hx]
    refine le_min ?_ ?_
    · simp only at h1 h2; linarith
    · linarith

variable {G : 𝒳 → ℝ} (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (q₀ : ℕ) (δ : ℝ)

theorem diffChain_N (p : ℕ) :
    (L.diffChain hG q₀ δ).N p = (L.Nb (q₀ + p) * (L.S (q₀ + p)).card) *
      (L.Nb (q₀ + p) * (L.S (q₀ + p)).card) := by
  simp [diffChain, CellIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem diffChain_meas (hGm : Measurable G) (p : ℕ) (i : Fin ((L.diffChain hG q₀ δ).N p)) :
    Measurable ((L.diffChain hG q₀ δ).l p i) ∧ Measurable ((L.diffChain hG q₀ δ).u p i) :=
  ⟨(((L.meas _ _).1.sub (L.meas _ _).2)).max (hGm.const_mul 2).neg,
    (((L.meas _ _).2.sub (L.meas _ _).1)).min (hGm.const_mul 2)⟩

theorem diffChain_width_zero_le (i : Fin ((L.diffChain hG q₀ δ).N 0)) (x : 𝒳) :
    (L.diffChain hG q₀ δ).u 0 i x - (L.diffChain hG q₀ δ).l 0 i x ≤ 4 * G x := by
  simp only [diffChain]
  have h1 := min_le_right (L.ub (q₀ + 0) ((Fintype.equivFin _).symm i).1.1 x -
    L.lb (q₀ + 0) ((Fintype.equivFin _).symm i).2.1 x) (2 * G x)
  have h2 := le_max_right (L.lb (q₀ + 0) ((Fintype.equivFin _).symm i).1.1 x -
    L.ub (q₀ + 0) ((Fintype.equivFin _).symm i).2.1 x) (-(2 * G x))
  linarith

theorem diffChain_N_pos (hne : F.Nonempty) (p : ℕ) : 0 < (L.diffChain hG q₀ δ).N p := by
  obtain ⟨f, hf⟩ := hne
  have : Nonempty (L.CellIdx (q₀ + p)) :=
    ⟨((L.bcell _ ⟨f, hf⟩, L.scell _ ⟨f, hf⟩), (L.bcell _ ⟨f, hf⟩, L.scell _ ⟨f, hf⟩))⟩
  exact Fintype.card_pos

/-- The weak `L₂` tails of the chain's brackets: size `4 · 2^{-(q₀ + p)} = c / 2^p` with
`c = 4 / 2^{q₀}`. -/
theorem diffChain_weakTail (p : ℕ) (i : Fin ((L.diffChain hG q₀ δ).N p)) :
    WeakTailLE P ((L.diffChain hG q₀ δ).u p i - (L.diffChain hG q₀ δ).l p i)
      (4 / 2 ^ q₀ / 2 ^ p) := by
  intro s hs
  set c := (Fintype.equivFin (L.CellIdx (q₀ + p))).symm i with hc
  set w1 := L.ub (q₀ + p) c.1.1 - L.lb (q₀ + p) c.1.1 with hw1
  set w2 := L.ub (q₀ + p) c.2.1 - L.lb (q₀ + p) c.2.1 with hw2
  set ε : ℝ := 1 / 2 ^ (q₀ + p) with hε
  have hε0 : 0 < ε := by positivity
  have hle : ∀ z, ((L.diffChain hG q₀ δ).u p i - (L.diffChain hG q₀ δ).l p i) z ≤
      w1 z + w2 z := by
    intro z
    simp only [diffChain, Pi.sub_apply, hw1, hw2, ← hc]
    have := min_le_left (L.ub (q₀ + p) c.1.1 z - L.lb (q₀ + p) c.2.1 z) (2 * G z)
    have := le_max_left (L.lb (q₀ + p) c.1.1 z - L.ub (q₀ + p) c.2.1 z) (-(2 * G z))
    linarith
  set r := s / 2 with hr
  have hrt : r ≠ ⊤ := ENNReal.div_ne_top hs two_ne_zero
  have hsr : s = 2 * r := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  have ht1 := sq_mul_measure_lt_ofReal_le_of_weakL2Norm_lt (L.size (q₀ + p) c.1.1) r hrt
  have ht2 := sq_mul_measure_lt_ofReal_le_of_weakL2Norm_lt (L.size (q₀ + p) c.2.1) r hrt
  have hsub : {z | s < ENNReal.ofReal (((L.diffChain hG q₀ δ).u p i -
      (L.diffChain hG q₀ δ).l p i) z)} ⊆
      {z | r < ENNReal.ofReal (w1 z)} ∪ {z | r < ENNReal.ofReal (w2 z)} := by
    intro z hz
    simp only [mem_ofPred_eq, mem_union] at hz ⊢
    by_contra hcon
    push Not at hcon
    have : ENNReal.ofReal (((L.diffChain hG q₀ δ).u p i - (L.diffChain hG q₀ δ).l p i) z) ≤ s :=
      calc _ ≤ ENNReal.ofReal (w1 z + w2 z) := ENNReal.ofReal_le_ofReal (hle z)
        _ ≤ ENNReal.ofReal (w1 z) + ENNReal.ofReal (w2 z) := ENNReal.ofReal_add_le
        _ ≤ r + r := add_le_add hcon.1 hcon.2
        _ = s := by rw [hsr, two_mul]
    exact absurd hz (not_lt.2 this)
  have hεeq : (4 / 2 ^ q₀ / 2 ^ p : ℝ) = 4 * ε := by
    rw [hε, pow_add]; field_simp
  calc s ^ 2 * P {z | s < ENNReal.ofReal (((L.diffChain hG q₀ δ).u p i -
        (L.diffChain hG q₀ δ).l p i) z)}
      ≤ s ^ 2 * (P {z | r < ENNReal.ofReal (w1 z)} + P {z | r < ENNReal.ofReal (w2 z)}) := by
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ = 4 * (r ^ 2 * P {z | r < ENNReal.ofReal (w1 z)}) +
          4 * (r ^ 2 * P {z | r < ENNReal.ofReal (w2 z)}) := by
        rw [hsr]; ring
    _ ≤ 4 * ENNReal.ofReal ((1 / 2 ^ (q₀ + p)) ^ 2) +
          4 * ENNReal.ofReal ((1 / 2 ^ (q₀ + p)) ^ 2) := by gcongr
    _ = ENNReal.ofReal (8 * ε ^ 2) := by
        rw [← hε, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat, ←
          ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((4 / 2 ^ q₀ / 2 ^ p) ^ 2) := by
        rw [hεeq]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ε])

/-- The `L₂(P)` diameter of the chain's cells: `4 · 2^{-(q₀ + p)} = c / 2^p`. -/
theorem diffChain_diam (p : ℕ) (h h' : closeDiffs P F δ)
    (hc : (L.diffChain hG q₀ δ).cell p h = (L.diffChain hG q₀ δ).cell p h') :
    eLpNorm ((h : 𝒳 → ℝ) - (h' : 𝒳 → ℝ)) 2 P ≤ ENNReal.ofReal (4 / 2 ^ q₀ / 2 ^ p) := by
  have hcode : L.code (q₀ + p) h = L.code (q₀ + p) h' := (Fintype.equivFin _).injective hc
  simp only [code, Prod.mk.injEq] at hcode
  obtain ⟨⟨-, hs1⟩, ⟨-, hs2⟩⟩ := hcode
  set q := q₀ + p
  set f := (diffPair h).1
  set g := (diffPair h).2
  set f' := (diffPair h').1
  set g' := (diffPair h').2
  have hf := diffPair_fst_mem h
  have hg := diffPair_snd_mem h
  have hf' := diffPair_fst_mem h'
  have hg' := diffPair_snd_mem h'
  set s1 : 𝒳 → ℝ := (L.scell q ⟨f, hf⟩ : 𝒳 → ℝ)
  set s2 : 𝒳 → ℝ := (L.scell q ⟨g, hg⟩ : 𝒳 → ℝ)
  have n1 : eLpNorm (f - s1) 2 P ≤ ENNReal.ofReal (1 / 2 ^ q) := L.snet q ⟨f, hf⟩
  have n2 : eLpNorm (g - s2) 2 P ≤ ENNReal.ofReal (1 / 2 ^ q) := L.snet q ⟨g, hg⟩
  have n3 : eLpNorm (f' - s1) 2 P ≤ ENNReal.ofReal (1 / 2 ^ q) := by
    have := L.snet q ⟨f', hf'⟩; rwa [← hs1] at this
  have n4 : eLpNorm (g' - s2) 2 P ≤ ENNReal.ofReal (1 / 2 ^ q) := by
    have := L.snet q ⟨g', hg'⟩; rwa [← hs2] at this
  have heq : (h : 𝒳 → ℝ) - (h' : 𝒳 → ℝ) = ((f - s1) - (f' - s1)) - ((g - s2) - (g' - s2)) := by
    rw [← (diffPair_spec h).2, ← (diffPair_spec h').2]; abel
  rw [heq]
  calc eLpNorm (((f - s1) - (f' - s1)) - ((g - s2) - (g' - s2))) 2 P
      ≤ eLpNorm ((f - s1) - (f' - s1)) 2 P + eLpNorm ((g - s2) - (g' - s2)) 2 P :=
        eLpNorm_sub_le one_le_two
    _ ≤ (eLpNorm (f - s1) 2 P + eLpNorm (f' - s1) 2 P) +
          (eLpNorm (g - s2) 2 P + eLpNorm (g' - s2) 2 P) :=
        add_le_add (eLpNorm_sub_le one_le_two) (eLpNorm_sub_le one_le_two)
    _ ≤ (ENNReal.ofReal (1 / 2 ^ q) + ENNReal.ofReal (1 / 2 ^ q)) +
          (ENNReal.ofReal (1 / 2 ^ q) + ENNReal.ofReal (1 / 2 ^ q)) := by gcongr
    _ = ENNReal.ofReal (4 / 2 ^ q₀ / 2 ^ p) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [pow_add]; field_simp; ring

end WeakL2LevelCover

/-! ### Entropy sums -/

namespace WeakL2LevelCover

variable {P : Measure 𝒳} {F : Set (𝒳 → ℝ)} (L : WeakL2LevelCover P F)

/-- `Σ_{q ≤ Q} 2^{-q} β_q ≤ 2 J_[] + 2 J_D`: the first condition of the proof of Theorem 2.5.8
(`Σ 2^{-q} √log N_q < ∞`, p. 195). -/
theorem sum_beta_le (hJb : weakL2BracketingIntegral P 1 F ≠ ⊤)
    (hJs : l2PackingIntegral P 1 F ≠ ⊤) (Q : ℕ) :
    ∑ q ∈ Finset.range (Q + 1), 1 / 2 ^ q * L.beta q ≤
      2 * (weakL2BracketingIntegral P 1 F).toReal + 2 * (l2PackingIntegral P 1 F).toReal := by
  have h1 := sum_dyadic_entropy_le (adm := WeakL2Admissible P) (size := weakL2BracketSize P)
    one_pos hJb Q
  have h2 := sum_dyadic_entropyLog_le (N := fun ε => lpPackingNumber 2 P ε F)
    (fun _ _ h => lpPackingNumber_anti h) one_pos hJs Q
  have hle : ∀ q ∈ Finset.range (Q + 1), 1 / 2 ^ q * L.beta q ≤
      1 / 2 ^ q * √(entropyLog (dyadicCount (WeakL2Admissible P) (weakL2BracketSize P) 1 F q))
      + 1 / 2 ^ q *
        √(entropyLog (lpPackingNumber 2 P (ENNReal.ofReal (1 / 2 ^ q)) F).toNat) := by
    intro q _
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact Real.sqrt_le_sqrt (entropyLog_mono (L.Nb_le q))
    · exact Real.sqrt_le_sqrt (entropyLog_mono (L.S_card_le q))
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add h1 h2

/-- The tails `T(q₀) = Σ_{q ≥ q₀} 2^{-q} β_q` tend to `0`. -/
theorem tendsto_tail_beta (hJb : weakL2BracketingIntegral P 1 F ≠ ⊤)
    (hJs : l2PackingIntegral P 1 F ≠ ⊤) :
    Tendsto (fun q₀ => ∑' k, ENNReal.ofReal (1 / 2 ^ (k + q₀) * L.beta (k + q₀))) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_sum_nat_add (fun k => ENNReal.ofReal (1 / 2 ^ k * L.beta k))
    (ne_top_of_le_ne_top
    (b := ENNReal.ofReal (2 * (weakL2BracketingIntegral P 1 F).toReal +
      2 * (l2PackingIntegral P 1 F).toReal)) ENNReal.ofReal_ne_top ?_)
  refine ENNReal.tsum_le_of_sum_range_le fun Q => ?_
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  obtain ⟨Q, rfl⟩ : ∃ R, Q = R + 1 := ⟨Q - 1, by omega⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (by positivity) (L.beta_nonneg q)]
  exact ENNReal.ofReal_le_ofReal (L.sum_beta_le hJb hJs Q)

variable {G : 𝒳 → ℝ} (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (q₀ : ℕ) (δ : ℝ)

/-- `√L(N_p) ≤ 2 β_{q₀ + p}` for the number `N_p = (N_[] · #S)²` of cells of the chain. -/
theorem sqrt_entropyLog_diffChain_N_le (p : ℕ) :
    √(entropyLog ((L.diffChain hG q₀ δ).N p)) ≤ 2 * L.beta (q₀ + p) := by
  rw [L.diffChain_N hG q₀ δ p]
  refine (sqrt_entropyLog_mul_le _ _).trans ?_
  have := sqrt_entropyLog_mul_le (L.Nb (q₀ + p)) (L.S (q₀ + p)).card
  unfold beta
  linarith

/-- The entropy sum of the chain over `𝓕_δ` from level `q₀`:
`Σ_{1 ≤ p ≤ Q} c 2^{-p} √L(M_{p+1}) ≤ 32 Σ_{r ≤ Q + 1} 2^{-(q₀ + r)} β_{q₀ + r}`,
`c = 4 / 2^{q₀}`. -/
theorem sum_diffChain_le (Q : ℕ) :
    ∑ p ∈ Finset.Ico 1 (Q + 1), 4 / 2 ^ q₀ / 2 ^ p * (L.diffChain hG q₀ δ).sqrtLogCard (p + 1)
      ≤ 32 * ∑ r ∈ Finset.range (Q + 2), 1 / 2 ^ (q₀ + r) * L.beta (q₀ + r) := by
  set C := L.diffChain hG q₀ δ
  have hcard : ∀ p, C.sqrtLogCard (p + 1) ≤
      ∑ r ∈ Finset.range (p + 2), 2 * L.beta (q₀ + r) := by
    intro p
    unfold CellChain.sqrtLogCard
    rw [Tup.card, Fin.prod_univ_eq_prod_range (fun r => C.N r) (p + 1 + 1)]
    refine (sqrt_entropyLog_prod_le C.N (p + 1)).trans (Finset.sum_le_sum fun r _ => ?_)
    exact L.sqrt_entropyLog_diffChain_N_le hG q₀ δ r
  have hnn : ∀ p, 0 ≤ 4 / 2 ^ q₀ / 2 ^ p * C.sqrtLogCard (p + 1) := fun p => by
    have := C.one_le_sqrtLogCard (p + 1); positivity
  calc ∑ p ∈ Finset.Ico 1 (Q + 1), 4 / 2 ^ q₀ / 2 ^ p * C.sqrtLogCard (p + 1)
      ≤ ∑ p ∈ Finset.range (Q + 1), 4 / 2 ^ q₀ / 2 ^ p * C.sqrtLogCard (p + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_range.2
          (Finset.mem_Ico.1 hp).2) fun p _ _ => hnn p
    _ ≤ ∑ p ∈ Finset.range (Q + 1), 4 / 2 ^ q₀ / 2 ^ p *
          ∑ r ∈ Finset.range (p + 2), 2 * L.beta (q₀ + r) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcard p) (by positivity)
    _ ≤ 4 * ∑ r ∈ Finset.range (Q + 2), 4 / 2 ^ q₀ / 2 ^ r * (2 * L.beta (q₀ + r)) :=
        sum_dyadic_partialSum_le (by positivity) (fun r => by
          have := L.beta_nonneg (q₀ + r); positivity) Q
    _ = 32 * ∑ r ∈ Finset.range (Q + 2), 1 / 2 ^ (q₀ + r) * L.beta (q₀ + r) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; field_simp; ring

end WeakL2LevelCover

/-! ### Chebyshev's inequality for the empirical process -/

theorem measure_le_abs_empProc_le {P : Measure 𝒳} [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 P) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P) {y | ε ≤ |empProc P g y|} ≤
      ENNReal.ofReal (∫ x, g x ^ 2 ∂P) / ENNReal.ofReal (ε ^ 2) := by
  have hZ : Measurable fun y : Fin n → 𝒳 => ENNReal.ofReal (empProc P g y ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_empProc P hgm n).pow_const 2)
  calc (Measure.pi fun _ : Fin n => P) {y | ε ≤ |empProc P g y|}
      ≤ (Measure.pi fun _ : Fin n => P)
          {y | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (empProc P g y ^ 2)} := by
        refine measure_mono fun y hy => ?_
        simp only [mem_ofPred_eq] at hy ⊢
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (empProc P g y)]
        exact pow_le_pow_left₀ hε.le hy 2
    _ ≤ (∫⁻ y, ENNReal.ofReal (empProc P g y ^ 2) ∂(Measure.pi fun _ : Fin n => P)) /
          ENNReal.ofReal (ε ^ 2) :=
        meas_ge_le_lintegral_div hZ.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (∫ x, g x ^ 2 ∂P) / ENNReal.ofReal (ε ^ 2) := by
        gcongr
        exact lintegral_ofReal_empProc_sq_le hg n

/-! ### Theorem 2.5.8 -/

section Main

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {F : Set (𝒳 → ℝ)}

/-- **Theorem 2.5.8, asymptotic equicontinuity** (van der Vaart and Wellner 2023, p. 195;
asymptotic equicontinuity in the `L₂(P)` form of p. 139): if `𝓕 ⊆ L₂(P)` consists of
measurable functions with finite weak `L₂` bracketing integral and finite `L₂(P)` packing
integral, and has a measurable envelope `G` with a weak second moment, then for every `x > 0`
and `η > 0` there is `δ > 0` such that, for all large `n`,
`P*ⁿ(∃ f, g ∈ 𝓕 : ‖f − g‖_{P,2} < δ, |𝔾ₙ(f − g)| > x) ≤ η`. Non-vacuity: the spike class of
`EmpiricalProcess.Donsker.WeakEnvelopeSpike`. -/
theorem eventually_measure_empProc_le_of_weakL2Bracketing (hFm : ∀ f ∈ F, Measurable f)
    (hF2 : ∀ f ∈ F, MemLp f 2 P) (hJb : weakL2BracketingIntegral P 1 F ≠ ⊤)
    (hJs : l2PackingIntegral P 1 F ≠ ⊤) {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hGw : HasWeakSecondMoment P G) {x : ℝ} (hx : 0 < x)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ∃ f ∈ F, ∃ g ∈ F,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (f - g) y|} ≤ η := by
  rcases F.eq_empty_or_nonempty with hF0 | hne
  · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    have : {y : Fin n → 𝒳 | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal 1 ∧
        x < |empProc P (f - g) y|} = ∅ := by
      ext y; simp [hF0]
    rw [this, measure_empty]; exact zero_le
  -- the level covers
  obtain ⟨L⟩ := exists_weakL2LevelCover (P := P) (F := F)
    (fun q => bracketingNumber_ne_top_of_bracketingIntegral_ne_top one_pos hJb (by positivity))
    (fun q => ne_top_of_lintegral_entropyIntegrand_ne_top (N := fun ε => lpPackingNumber 2 P ε F)
      (fun _ _ h => lpPackingNumber_anti h) one_pos hJs (by positivity))
  -- the envelope `D = 4G`
  have hG0 : ∀ z, 0 ≤ G z := fun z => by
    obtain ⟨f, hf⟩ := hne; exact (abs_nonneg _).trans (hG f hf z)
  set D : 𝒳 → ℝ := fun z => 4 * G z with hDdef
  have hDm : Measurable D := hGm.const_mul 4
  have hDw : HasWeakSecondMoment P D := by
    have := hGw.const_mul (k := 4) (by norm_num)
    simpa using this
  have hDi : Integrable D P :=
    integrable_of_hasWeakSecondMoment hDm (fun z => by have := hG0 z; simp only [hDdef]; positivity)
      hDw
  -- constants
  set ηr : ℝ := (min η 1).toReal with hηr
  have hηr0 : 0 < ηr := ENNReal.toReal_pos (lt_min hη one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hηrη : ENNReal.ofReal ηr ≤ η := by
    rw [hηr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  set A : ℝ := x * ηr / 16 with hA
  have hA0 : 0 < A := by positivity
  -- the level `q₀`
  obtain ⟨q₀, hq₀⟩ := ((ENNReal.tendsto_nhds_zero.1 (L.tendsto_tail_beta hJb hJs))
    (ENNReal.ofReal (A / 832)) (ENNReal.ofReal_pos.2 (by positivity))).exists
  set T : ℝ := (∑' k, ENNReal.ofReal (1 / 2 ^ (k + q₀) * L.beta (k + q₀))).toReal with hT
  have hTle : 832 * T ≤ A := by
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hq₀
    rw [← hT] at this
    linarith
  have hpart : ∀ Q, ∑ r ∈ Finset.range (Q + 2), 1 / 2 ^ (q₀ + r) * L.beta (q₀ + r) ≤ T := by
    intro Q
    have hne' : ∑' k, ENNReal.ofReal (1 / 2 ^ (k + q₀) * L.beta (k + q₀)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq₀
    rw [hT, ← ENNReal.ofReal_le_iff_le_toReal hne',
      ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (by positivity) (L.beta_nonneg _)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => by rw [add_comm q₀ r]))
      (ENNReal.sum_le_tsum _)
  set c : ℝ := 4 / 2 ^ q₀ with hc
  have hc0 : 0 < c := by positivity
  -- the number of root cells, and `δ`
  set M0 : ℕ := Fintype.card (Tup (L.diffChain hG q₀ 1).N 0) with hM0
  have hM0pos : 0 < M0 := by
    have : ∀ p, 0 < (L.diffChain hG q₀ 1).N p := L.diffChain_N_pos hG q₀ 1 hne
    exact Fintype.card_pos_iff.2 ⟨fun p => ⟨0, this p⟩⟩
  set δ : ℝ := x / 2 * Real.sqrt (ηr / (2 * M0)) with hδ
  have hδ0 : 0 < δ := by
    have : 0 < Real.sqrt (ηr / (2 * M0)) := Real.sqrt_pos.2 (by positivity)
    positivity
  refine ⟨δ, hδ0, ?_⟩
  set C := L.diffChain hG q₀ δ with hCdef
  have hMC : Fintype.card (Tup C.N 0) = M0 := rfl
  set a0 : ℝ := c / 2 ^ 0 / C.sqrtLogCard (0 + 1) with ha0
  have ha00 : 0 < a0 := by have := C.one_le_sqrtLogCard (0 + 1); positivity
  have htail := tendsto_sqrt_mul_lintegral_tail_of_weak hDm hDw ha00
  have hgeo : Tendsto (fun n : ℕ => 2 * c * ((n : ℝ) ^ 1 / 2 ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).const_mul (2 * c)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal (A / 2))
    (ENNReal.ofReal_pos.2 (by positivity)), hgeo.eventually (ge_mem_nhds hA0),
    eventually_gt_atTop 0] with n hn1 hn2 hn
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  -- the chaining bound with `Q = n`
  have hFH : ∀ h ∈ closeDiffs P F δ, Measurable h ∧ MemLp h 2 P := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hFm _ hp.1).sub (hFm _ hp.2.1), (hF2 _ hp.1).sub (hF2 _ hp.2.1)⟩
  have hchain := CellChain.outerLIntegral_iSup_empProc_sub_proj_le P (C := C)
    (fun h hh => (hFH h hh).1) (fun h hh => (hFH h hh).2) (L.diffChain_meas hG q₀ δ hGm)
    hc0 (L.diffChain_weakTail hG q₀ δ) (L.diffChain_diam hG q₀ δ)
    (L.diffChain_N_pos hG q₀ δ hne) hDm hDi (L.diffChain_width_zero_le hG q₀ δ) hn n
  have hthr : C.thr c n 0 = a0 * Real.sqrt n := by
    simp only [CellChain.thr, ha0]; ring
  rw [hthr] at hchain
  set Φ : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ h : closeDiffs P F δ,
    ENNReal.ofReal |empProc P (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) y| with hΦ
  have hΦle : outerLIntegral Pn Φ ≤ ENNReal.ofReal (3 * A) := by
    refine hchain.trans ?_
    have h1 : 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | a0 * Real.sqrt n < D z}.indicator
        (fun z => ENNReal.ofReal (D z)) z ∂P) ≤ ENNReal.ofReal A := by
      calc _ ≤ 2 * ENNReal.ofReal (A / 2) := by gcongr
        _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have h2 : 26 * ∑ q ∈ Finset.Ico 1 (n + 1), c / 2 ^ q * C.sqrtLogCard (q + 1)
        + 2 * n * (c / 2 ^ n) ≤ 2 * A := by
      have hs := L.sum_diffChain_le hG q₀ δ n
      have hp := hpart n
      have hg : 2 * n * (c / 2 ^ n) ≤ A := by
        have : 2 * n * (c / 2 ^ n) = 2 * c * ((n : ℝ) ^ 1 / 2 ^ n) := by ring
        rw [this]; exact hn2
      have : 26 * ∑ q ∈ Finset.Ico 1 (n + 1), c / 2 ^ q * C.sqrtLogCard (q + 1) ≤ 832 * T := by
        calc _ ≤ 26 * (32 * ∑ r ∈ Finset.range (n + 2), 1 / 2 ^ (q₀ + r) * L.beta (q₀ + r)) :=
              mul_le_mul_of_nonneg_left hs (by norm_num)
          _ ≤ 26 * (32 * T) := by gcongr
          _ = 832 * T := by ring
      linarith
    calc _ ≤ ENNReal.ofReal A + ENNReal.ofReal (2 * A) :=
          add_le_add h1 (ENNReal.ofReal_le_ofReal h2)
      _ = ENNReal.ofReal (3 * A) := by
          rw [← ENNReal.ofReal_add hA0.le (by positivity)]; ring_nf
  -- the event
  have hsub : {y | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) y|} ⊆ {y | ENNReal.ofReal (x / 2) < Φ y} ∪
      ⋃ k : Tup C.N 0, {y | x / 2 ≤ |empProc P (C.rep 0 k) y|} := by
    rintro y ⟨f, hf, g, hg, hfg, hxy⟩
    have hmem : f - g ∈ closeDiffs P F δ :=
      Set.mem_image_of_mem (fun p => p.1 - p.2)
        (show (f, g) ∈ closePairs P F δ from ⟨hf, hg, hfg⟩)
    set h : closeDiffs P F δ := ⟨f - g, hmem⟩
    have hhi : Integrable (h : 𝒳 → ℝ) P := (hFH _ hmem).2.integrable one_le_two
    have hpi : Integrable (C.proj 0 h) P :=
      (hFH _ (C.proj_mem 0 h)).2.integrable one_le_two
    have hsplit : empProc P (f - g) y =
        empProc P (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) y + empProc P (C.proj 0 h) y := by
      have : f - g = (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) + C.proj 0 h := by
        funext z; simp [h]
      rw [empProc_congr P this y]
      exact empProc_add P (show Integrable (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) P from
        hhi.sub hpi) hpi y
    by_cases h1 : x / 2 < |empProc P (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) y|
    · left
      show ENNReal.ofReal (x / 2) < Φ y
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1)
        (le_iSup (fun h : closeDiffs P F δ =>
          ENNReal.ofReal |empProc P (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) y|) h)
    · right
      refine mem_iUnion.2 ⟨C.idx 0 h, ?_⟩
      show x / 2 ≤ |empProc P (C.rep 0 (C.idx 0 h)) y|
      have := abs_add_le (empProc P (fun z => (h : 𝒳 → ℝ) z - C.proj 0 h z) y)
        (empProc P (C.proj 0 h) y)
      rw [← hsplit] at this
      have : |empProc P (C.proj 0 h) y| = |empProc P (C.rep 0 (C.idx 0 h)) y| := rfl
      linarith
  -- the root cells
  have hroot : ∀ k : Tup C.N 0, Pn {y | x / 2 ≤ |empProc P (C.rep 0 k) y|} ≤
      ENNReal.ofReal (δ ^ 2 / (x / 2) ^ 2) := by
    intro k
    by_cases hk : C.Realized 0 k
    · have hmem := C.rep_mem hk
      obtain ⟨hrm, hr2⟩ := hFH _ hmem
      have hnorm : eLpNorm (C.rep 0 k) 2 P ≤ ENNReal.ofReal δ := by
        obtain ⟨p, hp, hpe⟩ := hmem
        rw [← hpe]; exact hp.2.2.le
      refine (measure_le_abs_empProc_le hrm hr2 (by positivity) n).trans ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_sq_le_sq_of_eLpNorm_le P hr2 hδ0.le hnorm) (by positivity))
    · rw [C.rep_of_not_realized hk]
      have : {y : Fin n → 𝒳 | x / 2 ≤ |empProc P (0 : 𝒳 → ℝ) y|} = ∅ := by
        ext y; simp only [empProc_zero, abs_zero, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_le]; linarith
      rw [this, measure_empty]; exact zero_le
  calc Pn {y | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) y|}
      ≤ Pn {y | ENNReal.ofReal (x / 2) < Φ y} +
          Pn (⋃ k : Tup C.N 0, {y | x / 2 ≤ |empProc P (C.rep 0 k) y|}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (3 * A) / ENNReal.ofReal (x / 2) +
          ∑ k : Tup C.N 0, ENNReal.ofReal (δ ^ 2 / (x / 2) ^ 2) := by
        gcongr
        · exact (measure_lt_le_outerLIntegral_div Pn Φ
            (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans
            (by gcongr)
        · exact (measure_iUnion_fintype_le Pn _).trans (Finset.sum_le_sum fun k _ => hroot k)
    _ = ENNReal.ofReal (3 * A / (x / 2)) + ENNReal.ofReal (M0 * (δ ^ 2 / (x / 2) ^ 2)) := by
        rw [← ENNReal.ofReal_div_of_pos (y := x / 2) (by positivity), Finset.sum_const,
          Finset.card_univ, hMC,
          nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ηr := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 3 * A / (x / 2) = 3 * ηr / 8 := by rw [hA]; field_simp; ring
        have hM : (0 : ℝ) < M0 := by exact_mod_cast hM0pos
        have e2 : (M0 : ℝ) * (δ ^ 2 / (x / 2) ^ 2) = ηr / 2 := by
          rw [hδ, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
        rw [e1, e2]; linarith
    _ ≤ η := hηrη

/-- **Theorem 2.5.8** (van der Vaart and Wellner 2023, p. 195), in the library's `L₂(P)` form
`IsDonskerL2` (members in `L₂(P)`, total boundedness and asymptotic `L₂(P)`-equicontinuity,
the criterion of p. 139): a class of measurable functions in `L₂(P)` with finite weak `L₂`
bracketing integral, finite `L₂(P)` packing integral and a measurable envelope with a weak
second moment. See the module docstring for the comparison of the hypotheses with the book's.
Non-vacuity: `isDonskerL2_spikeClass_of_weakL2Bracketing` (a class with no square-integrable
envelope, `EmpiricalProcess.Donsker.WeakEnvelopeSpike`). -/
theorem isDonskerL2_of_weakL2Bracketing (hFm : ∀ f ∈ F, Measurable f)
    (hF2 : ∀ f ∈ F, MemLp f 2 P) (hJb : weakL2BracketingIntegral P 1 F ≠ ⊤)
    (hJs : l2PackingIntegral P 1 F ≠ ⊤) {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hGw : HasWeakSecondMoment P G) : IsDonskerL2 P F := by
  refine ⟨hF2, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨S, hS, -, hnet⟩ := exists_finset_net_card_le_lpPackingNumber
      (ne_top_of_lintegral_entropyIntegrand_ne_top (N := fun ε => lpPackingNumber 2 P ε F)
        (fun _ _ h => lpPackingNumber_anti h) one_pos hJs (half_pos hε))
    refine ⟨S, hS, fun f hf => ?_⟩
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    exact ⟨g, hg, hfg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))⟩
  · have hmap := map_canonSample P 0
    obtain ⟨δ, hδ, hev⟩ := eventually_measure_empProc_le_of_weakL2Bracketing hFm hF2 hJb hJs
      hGm hG hGw hx hη
    refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
    have := (measure_sample_preimage_le (canonLaw P) canonSample measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) n {y | ∃ f ∈ F, ∃ g ∈ F,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (f - g) y|})
    rw [hmap] at this
    exact this.trans hn

/-- **Theorem 2.5.8** (van der Vaart and Wellner 2023, p. 195): a nonempty class of measurable
functions in `L₂(P)` with finite weak `L₂` bracketing integral, finite `L₂(P)` packing integral
and a measurable envelope with a weak second moment is `P`-Donsker. See the module docstring for
the comparison of the hypotheses with the book's. Non-vacuity:
`isDonsker_spikeClass_of_weakL2Bracketing` (a class with no square-integrable envelope). -/
theorem isDonsker_of_weakL2Bracketing [Nonempty F] (hFm : ∀ f ∈ F, Measurable f)
    (hF2 : ∀ f ∈ F, MemLp f 2 P) (hJb : weakL2BracketingIntegral P 1 F ≠ ⊤)
    (hJs : l2PackingIntegral P 1 F ≠ ⊤) {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hGw : HasWeakSecondMoment P G) : IsDonsker P F := by
  have hG0 : ∀ z, 0 ≤ G z := fun z => by
    obtain ⟨⟨f, hf⟩⟩ := ‹Nonempty F›; exact (abs_nonneg _).trans (hG f hf z)
  exact (isDonskerL2_of_weakL2Bracketing hFm hF2 hJb hJs hGm hG hGw).isDonsker hFm
    (integrable_of_hasWeakSecondMoment hGm hG0 hGw) hG

end Main

end EmpiricalProcess
