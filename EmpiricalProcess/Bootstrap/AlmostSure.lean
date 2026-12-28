/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.RademacherLimsup
import EmpiricalProcess.Bootstrap.VC
import EmpiricalProcess.Probability.HewittSavage
import Mathlib.Probability.StrongLaw

/-!
# The empirical bootstrap almost surely

van der Vaart and Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause only, and in
a weaker form: almost surely `sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0`, meaning the set of sample
sequences on which convergence fails is `μ`-null. The book's outer almost sure convergence
(→as*) and the second clause of (iii), `E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0` a.s., are proved in
`Bootstrap/AlmostSureOuter.lean` (`tendstoOuterAS_dBL_bootLawLInf`,
`prodCondWeakConvOuterAS_bootProcLInf`); this file models only the conditional law of `Ĝₙ`.
The proof follows the route of the proof of Theorem 3.7.3 (pp. 497–498,
display (3.7.5)). For i.i.d. `X₀, X₁, …` with law `P`, the main theorem
`ae_tendsto_dBL_bootLawLInf` states that almost surely
`d_BL(bootLawLInf hG (X₀, …, X_{n−1}), ν) → 0`, where `bootLawLInf hG x` is the conditional law
of the Efron bootstrap process `Ĝₙ` in `ℓ^∞(𝓕)` given the data `x` (§3.7.1, pp. 492–493),
`d_BL` is the bounded Lipschitz distance (§1.12, p. 72; §1.13, p. 76) and `ν` is the Donsker
limit. The hypotheses are those of the bootstrap in probability `tendsto_measure_dBL_bootLawLInf`:
pointwise measurability of `𝓕` (Example 2.3.4, p. 174), an envelope `G ∈ L₂(P)`, finite
`L₂(P)`-nets at every radius, Gaussian marginals and uniformly continuous paths of `ν` (these
conditions determine `ν` uniquely as the law of the tight `P`-Brownian bridge; continuity is for
the uncentred `L₂(P)` distance, equivalent to `ρ_P` under the envelope), and the Rademacher
asymptotic equicontinuity in mean `hrad`.

Relative to the book's (i) (Donsker property, finite envelope, `P*‖f − Pf‖²_𝓕 < ∞`): the
envelope condition `G ∈ L₂(P)` is equivalent to the book's `P*‖f − Pf‖²_𝓕 < ∞` for a class with
finite envelope. Pointwise measurability (Example 2.3.4, p. 174) is an extra hypothesis (the book
uses outer expectations). The Donsker property is replaced by `hnet`, the limit `ν` (`hνm`,
`hνc`) and `hrad`; `hrad` is a consequence of (i) in the book (Lemmas 2.3.6 and 2.3.11) but is
assumed here; it is discharged for VC-subgraph classes in
`exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_vc`.

## Proof

The deterministic assembly `tendsto_dBL_of_marginals_of_osc` is applied for every `ω` outside a
null set, with the countable union `D` of finite nets of radii `1 / (N + 1)`.

1. *Marginals.* For each of the countably many tuples of points of `D`, the marginal bootstrap
   laws are bootstrap laws of means of i.i.d. vectors and converge almost surely by
   `ae_tendsto_bootMeanLaw` (`ae_tendsto_dBL_map_coordVec`).
2. *Oscillation* (`exists_ae_limsup_bootSupMean_le`). Let `𝓗` be the pair differences at
   `L₂(P)`-distance below `δ` of the countable subclass of `𝓕`, and
   `U_K = E_e sup_{h ∈ 𝓗} |K^{-1/2} ∑_{i<K} eᵢ h(Xᵢ)|`. The finite-sample inequality
   `bootSupMean_le` bounds `E_M ‖Ĝₙ‖_{𝓕_δ}` by `4 (n₀ − 1) n^{-1/4} ℙₙ‖δ_x‖_𝓗` (which tends to
   zero almost surely by the strong law of large numbers) plus `8 max_{n₀ ≤ K ≤ n}` of the
   subsample Rademacher averages. Given the symmetric σ-field `S_n`, the subsample average of
   size `K ≤ n` is `E[U_K | S_n]` (`condExp_symmSigma_ae_eq_average`), which is at most
   `E[sup_{K ≥ n₀} U_K | S_n]`; the latter converges almost surely to `E sup_{K ≥ n₀} U_K` by the
   Hewitt–Savage zero-one law (`tendsto_ae_condExp_symmSigma`). This is the reverse martingale
   argument of display (3.7.5). Finally, `E sup_{K ≥ n₀} U_K ↓ E limsup_K U_K ≤ 3 limsup_K E U_K`
   (`lintegral_iSup_radSup_le`, `ae_limsup_radSup_le`, Corollary 2.9.9, p. 274), which is small
   by `hrad`.
3. *Limit.* The paths of `ν` are uniformly continuous.

## Main declarations

* `exists_ae_limsup_bootSupMean_le`: `limsup_n E_M ‖Ĝₙ‖_{𝓕_δ} ≤ 32 ε` almost surely.
* `ae_tendsto_dBL_bootLawLInf`: the bootstrap almost surely.
* `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf`: combined with the Donsker theorem.
* `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_vc`: for pointwise measurable VC-subgraph
  classes with a square-integrable envelope.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 : Type*}

/-! ### Rademacher averages of subsamples -/

section Averages

variable (𝓗 : Set (𝒳 → ℝ))

/-- `radSup` and `radSupMean` are the same Rademacher average. -/
theorem radSup_eq_radSupMean {k : ℕ} (y : Fin k → 𝒳) : radSup 𝓗 y = radSupMean 𝓗 y := by
  simp only [radSup, radSupMean, unifAvg, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Averaging over `2ⁿ` sign vectors the Rademacher sum over the first `K ≤ n` positions is the
Rademacher average of the first `K` points. -/
theorem unifAvg_supAbs_filter_eq {n K : ℕ} (hK : K ≤ n) (x : Fin n → 𝒳) :
    (unifAvg fun e : Fin n → Bool => supAbs 𝓗 fun h =>
      (√(K : ℝ))⁻¹ * ∑ i : Fin n with i.val < K, boolSign (e i) * h (x i)) =
      radSupMean 𝓗 fun i : Fin K => x (Fin.castLE hK i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [radSupMean_eq, ← unifAvg_comp_castAdd K m]
  congr 1
  funext e
  simp only [sum_filter_lt_eq_sum_castAdd K m]
  rfl

/-- The subsample Rademacher average `permRadAvg` is the average over the permutations `σ` of the
Rademacher averages of `(x_{σ 0}, …, x_{σ (K − 1)})`. -/
theorem permRadAvg_eq_unifAvg {n K : ℕ} (hK : K ≤ n) (x : Fin n → 𝒳) :
    permRadAvg 𝓗 x K = unifAvg fun σ : Equiv.Perm (Fin n) =>
      radSup 𝓗 fun i : Fin K => x (σ (Fin.castLE hK i)) := by
  rw [permRadAvg_eq]
  congr 1
  funext σ
  rw [radSup_eq_radSupMean]
  exact unifAvg_supAbs_filter_eq 𝓗 hK fun i => x (σ i)

/-- The permutation average of finite Rademacher averages, as a real number. -/
theorem permRadAvg_eq_ofReal {n K : ℕ} (hK : K ≤ n) (x : Fin n → 𝒳)
    (hfin : ∀ σ : Equiv.Perm (Fin n), radSup 𝓗 (fun i : Fin K => x (σ (Fin.castLE hK i))) ≠ ⊤) :
    permRadAvg 𝓗 x K = ENNReal.ofReal ((n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), (radSup 𝓗 fun i : Fin K => x (σ (Fin.castLE hK i))).toReal) := by
  rw [permRadAvg_eq_unifAvg 𝓗 hK, unifAvg, Fintype.card_perm, Fintype.card_fin,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 n.factorial_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun σ _ => ENNReal.toReal_nonneg]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => (ENNReal.ofReal_toReal (hfin σ)).symm

/-- The Rademacher average is at most the sum of an envelope over the points. -/
theorem radSupMean_le_sum {Fe : 𝒳 → ℝ≥0∞} (hFe : ∀ h ∈ 𝓗, ∀ y, ENNReal.ofReal |h y| ≤ Fe y)
    {k : ℕ} (y : Fin k → 𝒳) : radSupMean 𝓗 y ≤ ∑ i, Fe (y i) := by
  have : Nonempty (Fin k → Bool) := ⟨fun _ => true⟩
  rw [radSupMean, ← unifAvg_const (W := Fin k → Bool) (∑ i, Fe (y i))]
  refine unifAvg_mono fun e => iSup₂_le fun h hh => ?_
  have hc : |(√(k : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hk))
  calc ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i)|
      ≤ ENNReal.ofReal (∑ i, |h (y i)|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul, abs_boolSign]
    _ = ∑ i, ENNReal.ofReal |h (y i)| := ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _
    _ ≤ ∑ i, Fe (y i) := Finset.sum_le_sum fun i _ => hFe h hh _

/-- An average of finite terms, as a real number. -/
theorem inv_mul_sum_eq_ofReal (a : ℕ → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤) (n : ℕ) :
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, a i =
      ENNReal.ofReal ((∑ i ∈ Finset.range n, (a i).toReal) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Fin.sum_univ_eq_sum_range a n, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (ha i)).symm

variable [MeasurableSpace 𝒳] {𝓗}

theorem measurable_radSupMean (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (k : ℕ) :
    Measurable fun y : Fin k → 𝒳 => radSupMean 𝓗 y := by
  simp only [radSupMean_eq]
  exact measurable_unifAvg fun e => measurable_supAbs_of_countable hc hm
    (fun i => (√(k : ℝ))⁻¹ * boolSign (e i)) id fun x h => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [id]; ring

end Averages

/-! ### The oscillation term almost surely -/

section Oscillation

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Asymptotic equicontinuity of the bootstrap almost surely** (the oscillation step of the
proof of Theorem 3.7.3, pp. 497–498, display (3.7.5)): under the Rademacher equicontinuity
hypothesis `hrad`, for every `ε > 0` there is `δ > 0` such that almost surely
`limsup_n E_M ‖Ĝₙ‖_{𝓕_δ} ≤ 32 ε`, where `𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}`. -/
theorem exists_ae_limsup_bootSupMean_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ ω ∂μ, limsup (fun n => bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ)
      (fun i : Fin n => X i ω)) atTop ≤ ENNReal.ofReal (32 * ε) := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨P, hP⟩ : ∃ P, P = μ.map (X 0) := ⟨_, rfl⟩
  have hG1 : Integrable G (μ.map (X 0)) := hG2.integrable one_le_two
  rw [← hP] at hG2 hrad ⊢
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε hε
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- a measurable envelope of `𝓗`
  set Fe : 𝒳 → ℝ≥0∞ := fun y => supAbs 𝓗 fun h => h y with hFe
  have hFem : Measurable Fe := by
    show Measurable fun y => ⨆ h ∈ 𝓗, ENNReal.ofReal |h y|
    exact Measurable.biSup _ hc fun h hh =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm h hh))
  have hFe_env : ∀ h ∈ 𝓗, ∀ y, ENNReal.ofReal |h y| ≤ Fe y := fun h hh y =>
    le_iSup₂ (f := fun h (_ : h ∈ 𝓗) => ENNReal.ofReal |h y|) h hh
  have hFe_le : ∀ y, Fe y ≤ ENNReal.ofReal |2 * G y| := fun y => iSup₂_le fun h hh => by
    obtain ⟨f, hf, g, hg, _, rfl⟩ := hh
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f (h𝓖F hf) y
    have h2 := hG g (h𝓖F hg) y
    calc |(f - g) y| ≤ |f y| + |g y| := abs_sub _ _
      _ ≤ 2 * G y := by linarith
      _ ≤ |2 * G y| := le_abs_self _
  have hFe_ne : ∀ y, Fe y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFe_le y)
  set F : 𝒳 → ℝ := fun y => (Fe y).toReal with hFdef
  have hFm' : Measurable F := hFem.ennreal_toReal
  have hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y := fun h hh y =>
    (ENNReal.ofReal_le_iff_le_toReal (hFe_ne y)).1 (hFe_env h hh y)
  have hofF : ∀ y, ENNReal.ofReal (F y) = Fe y := fun y => ENNReal.ofReal_toReal (hFe_ne y)
  have hFle : ∀ y, F y ≤ |2 * G y| := fun y =>
    ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (hFe_le y)
  have hZint : Integrable (fun ω => F (X 0 ω)) μ :=
    ((hG1.comp_measurable (hX 0)).const_mul 2).abs.mono' (hFm'.comp (hX 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hFle (X 0 ω))
  have hF2 : ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ < ⊤ := by
    have hsq := (hG2.const_mul 2).integrable_sq
    have h1 : ∫⁻ z, ENNReal.ofReal (F z) ^ 2 ∂P < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hsq.lintegral_lt_top
      rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc F z ^ 2 ≤ |2 * G z| ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hFle z) 2
        _ = (2 * G z) ^ 2 := sq_abs _
    rw [hP, lintegral_map (f := fun z => ENNReal.ofReal (F z) ^ 2)
      ((ENNReal.measurable_ofReal.comp hFm').pow_const 2) (hX 0)] at h1
    exact h1
  have hEFe : ∀ i, ∫⁻ ω, Fe (X i ω) ∂μ < ⊤ := fun i => by
    have h0 : ∫⁻ ω, Fe (X 0 ω) ∂μ < ⊤ := by
      simpa only [hofF] using hZint.lintegral_lt_top
    exact (((hid i).comp hFem).lintegral_eq).trans_lt h0
  -- the Rademacher averages `U_K` of the first `K` observations
  have hfinU : ∀ (k : ℕ) (y : Fin k → 𝒳), radSup 𝓗 y ≠ ⊤ := fun k y =>
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hFe_ne _)
      ((radSup_eq_radSupMean 𝓗 y).trans_le (radSupMean_le_sum 𝓗 hFe_env y))
  set U : ℕ → Ω → ℝ≥0∞ := fun K ω => radSup 𝓗 (fun i : Fin K => X i ω) with hU
  have hUm : ∀ K, Measurable (U K) := fun K => measurable_radSup hc hm hX K
  have hEU_ne : ∀ K, ∫⁻ ω, U K ω ∂μ ≠ ⊤ := fun K => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω =>
      (radSup_eq_radSupMean 𝓗 _).trans_le (radSupMean_le_sum 𝓗 hFe_env _))
    rw [lintegral_finsetSum (f := fun (i : Fin K) ω => Fe (X i ω)) _
      fun i _ => hFem.comp (hX i)]
    exact ENNReal.sum_ne_top.2 fun i _ => (hEFe i).ne
  have hEU_K₀ : ∀ K ≥ K₀, ∫⁻ ω, U K ω ∂μ ≤ ENNReal.ofReal ε := fun K hK => by
    calc ∫⁻ ω, U K ω ∂μ
        = ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin K => X i ω) ∂μ :=
          lintegral_congr fun ω => by
            rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
            exact radSup_eq_radSupMean _ _
      _ ≤ _ := hK₀ K hK
  have hM : (⨆ K, ∫⁻ ω, U K ω ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ε + ∑ K ∈ Finset.range K₀, ∫⁻ ω, U K ω ∂μ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun K _ => hEU_ne K⟩)
      (iSup_le fun K => ?_)
    by_cases hK : K₀ ≤ K
    · exact (hEU_K₀ K hK).trans le_self_add
    · exact (Finset.single_le_sum (f := fun K => ∫⁻ ω, U K ω ∂μ) (fun _ _ => bot_le)
        (Finset.mem_range.2 (not_le.1 hK))).trans le_add_self
  have hsup : ∫⁻ ω, ⨆ K, U K ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_iSup_radSup_le hX hind hid hc hm hFm' hFenv)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hM,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF2.ne)⟩
  -- the tail suprema `V n₀ = sup_{K ≥ n₀} U_K`
  set V : ℕ → Ω → ℝ≥0∞ := fun n₀ ω => ⨆ K ≥ n₀, U K ω with hV
  have hVm : ∀ n₀, Measurable (V n₀) := fun n₀ =>
    Measurable.iSup fun K => Measurable.iSup fun _ => hUm K
  have hVanti : Antitone V := fun a b hab ω =>
    iSup₂_mono' fun K hK => ⟨K, hab.trans hK, le_rfl⟩
  have hV0 : ∫⁻ ω, V 0 ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top hsup
    (lintegral_mono fun ω => iSup₂_le fun K _ => le_iSup (fun K => U K ω) K)
  have hlimsupU : ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ ≤ 3 * ENNReal.ofReal ε := by
    have hae := ae_limsup_radSup_le hX hind hid hc hm hFm' hFenv hF2
    have hL : limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ≤ ENNReal.ofReal ε :=
      limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K₀, hEU_K₀⟩)
    calc ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ = ∫⁻ ω, limsup (fun K => U K ω) atTop ∂μ :=
          lintegral_congr fun ω => by rw [limsup_eq_iInf_iSup_of_nat]
      _ ≤ ∫⁻ ω, 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ∂μ := lintegral_mono_ae hae
      _ = 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ 3 * ENNReal.ofReal ε := by gcongr
  have hinf : ⨅ n₀, ∫⁻ ω, V n₀ ω ∂μ < ENNReal.ofReal (4 * ε) := by
    rw [← lintegral_iInf hVm hVanti hV0]
    refine hlimsupU.trans_lt ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨n₀, hn₀⟩ := iInf_lt_iff.1 hinf
  have hVn₁ : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≤ ENNReal.ofReal (4 * ε) :=
    (lintegral_mono (hVanti (Nat.le_succ n₀))).trans hn₀.le
  have hVn₁ne : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVn₁
  -- the real-valued versions for conditional expectations
  set W : Ω → ℝ := fun ω => (V (n₀ + 1) ω).toReal with hW
  have hWint : Integrable W μ :=
    integrable_toReal_of_lintegral_ne_top (hVm (n₀ + 1)).aemeasurable hVn₁ne
  have hVfin : ∀ᵐ ω ∂μ, V (n₀ + 1) ω < ⊤ := ae_lt_top (hVm (n₀ + 1)) hVn₁ne
  have hWmean : ENNReal.ofReal (∫ ω, W ω ∂μ) = ∫⁻ ω, V (n₀ + 1) ω ∂μ := by
    show ENNReal.ofReal (∫ ω, (V (n₀ + 1) ω).toReal ∂μ) = _
    rw [integral_toReal (hVm (n₀ + 1)).aemeasurable hVfin, ENNReal.ofReal_toReal hVn₁ne]
  have huint : ∀ K, Integrable (fun ω => (U K ω).toReal) μ := fun K =>
    integrable_toReal_of_lintegral_ne_top (hUm K).aemeasurable (hEU_ne K)
  have hule : ∀ K, n₀ + 1 ≤ K → (fun ω => (U K ω).toReal) ≤ᵐ[μ] W := fun K hK => by
    filter_upwards [hVfin] with ω hω
    exact ENNReal.toReal_mono hω.ne (le_iSup₂ (f := fun K (_ : K ≥ n₀ + 1) => U K ω) K hK)
  have hφm : ∀ K, Measurable fun y : Fin K → 𝒳 => (radSup 𝓗 y).toReal := fun K => by
    simp only [radSup_eq_radSupMean]
    exact (measurable_radSupMean hc hm K).ennreal_toReal
  -- subsample averages are conditional expectations given the symmetric σ-field
  have hA : ∀ᵐ ω ∂μ, ∀ n K, n₀ + 1 ≤ K → K ≤ n →
      permRadAvg 𝓗 (fun i : Fin n => X i ω) K ≤ ENNReal.ofReal (μ[W | symmSigma X n] ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun K => ?_
    by_cases hK : n₀ + 1 ≤ K ∧ K ≤ n
    · have h12 := (condExp_symmSigma_ae_eq_average hX hind hid hK.2 (hφm K)
        (huint K)).symm.trans_le (condExp_mono (m := symmSigma X n) (huint K) hWint
          (hule K hK.1))
      filter_upwards [h12] with ω h _ _
      rw [permRadAvg_eq_ofReal 𝓗 hK.2 _ fun σ => hfinU _ _]
      exact ENNReal.ofReal_le_ofReal h
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hK
  have hB := tendsto_ae_condExp_symmSigma hX hind hid hWint
  -- the strong law for the envelope
  have hC := strong_law_ae_real (fun i ω => F (X i ω)) hZint
    (fun i j hij => (hind.comp (fun _ => F) (fun _ => hFm')).indepFun hij)
    (fun i => (hid i).comp hFm')
  filter_upwards [hA, hB, hC] with ω hAω hBω hCω
  have henv : ∀ n, envAvg (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) =
      ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n) := fun n => by
    refine Eq.trans ?_ (inv_mul_sum_eq_ofReal (fun i => Fe (X i ω)) (fun i => hFe_ne _) n)
    rw [envAvg_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact supAbs_pairDiff_eq hG2 hFm hG h𝓖F happrox δ (fun _ : Fin 1 => (1 : ℝ))
      (fun _ => X i ω) fun h => by simp
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ≥0∞,
      c = fun n : ℕ => 4 * (((n₀ + 1 : ℕ) : ℝ≥0∞) - 1) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ≥0∞, R = fun n : ℕ =>
      c n * ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n) +
        8 * ENNReal.ofReal (μ[W | symmSigma X n] ω) := ⟨_, rfl⟩
  have hbound : ∀ n ≥ n₀ + 1,
      bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) ≤ R n := by
    intro n hn
    rw [hR]
    refine (bootSupMean_le _ _ (n₀ := n₀ + 1) (by omega) hn).trans
      (add_le_add (le_of_eq (by rw [henv, hcdef])) ?_)
    gcongr
    refine iSup₂_le fun K hK => ?_
    have hK' := Finset.mem_Icc.1 hK
    rw [permRadAvg_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
    exact hAω n K hK'.1 hK'.2
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul tendsto_natCast_rpow_neg_quarter
      (Or.inr (by finiteness : 4 * (((n₀ + 1 : ℕ) : ℝ≥0∞) - 1) ≠ ⊤))
    rw [hcdef]
    simpa using h1
  have hlim : Tendsto R atTop (𝓝 (8 * ENNReal.ofReal (∫ ω, W ω ∂μ))) := by
    have h := (ENNReal.Tendsto.mul hc0 (Or.inr ENNReal.ofReal_ne_top)
      (ENNReal.tendsto_ofReal hCω) (Or.inr ENNReal.zero_ne_top)).add
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hBω)
        (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤)))
    rw [hR]
    simpa using h
  calc limsup (fun n => bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω)) atTop
      ≤ limsup R atTop := limsup_le_limsup (eventually_atTop.2 ⟨n₀ + 1, hbound⟩)
    _ = 8 * ENNReal.ofReal (∫ ω, W ω ∂μ) := hlim.limsup_eq
    _ ≤ 8 * ENNReal.ofReal (4 * ε) := by rw [hWmean]; gcongr
    _ = ENNReal.ofReal (32 * ε) := by
        rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end Oscillation

/-! ### The finite-dimensional marginals almost surely -/

section Marginal

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Marginal convergence of the bootstrap almost surely**: for finitely many members
`φ₁, …, φₘ` of `𝓕`, almost surely the bounded Lipschitz distance between the conditional law of
`(Ĝₙ φⱼ)ⱼ` and the limit marginal tends to zero, by the finite-dimensional bootstrap central
limit theorem `ae_tendsto_bootMeanLaw`. -/
theorem ae_tendsto_dBL_map_coordVec (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ}
    (φ : Fin m → 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒳 → EuclideanSpace ℝ (Fin m),
      ψ = fun z => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) z := ⟨_, rfl⟩
  have hψm : Measurable ψ := by
    rw [hψ]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hFm _ (φ j).2)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → EuclideanSpace ℝ (Fin m), Y = fun i ω => ψ (X i ω) :=
    ⟨_, rfl⟩
  have hYind : iIndepFun Y μ := hY ▸ hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => hY ▸ (hid i).comp hψm
  have hY2 : MemLp (Y 0) 2 μ := by
    refine MemLp.of_eval_piLp fun j => ?_
    have := (memLp_comp_of_envelope (hX 0) hG2 (hFm _ (φ j).2) (hG _ (φ j).2)).2
    simpa [hY, hψ, Function.comp_def] using this
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    simp [covMatrix, empiricalCovMatrix, hY, hψ, Function.comp_def]
  filter_upwards [ae_tendsto_bootMeanLaw Y hYind hYid hY2] with ω hω
  have heq : ∀ n, dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec φ))
      (ν.map (coordVec φ)) =
      dBL (bootMeanLaw (fun i => Y i ω) n) (multivariateGaussian 0 (covMatrix μ (Y 0))) := by
    intro n
    rw [hνm, ← hcov, map_coordVec_bootLawLInf hG φ (fun i => X i ω) n, hY, hψ]
  have h := tendsto_dBL_of_tendsto hω
  refine h.congr fun n => ?_
  rw [heq n]
  rfl

end Marginal

/-! ### The bootstrap almost surely -/

section Main

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The bootstrap of the empirical process almost surely** (van der Vaart and Wellner (2023),
Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause, almost surely with a `μ`-null exceptional
set: the set of sample sequences on which `sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` fails is
`μ`-null; the book's →as* form, obtained through a measurable majorant, is
`tendstoOuterAS_dBL_bootLawLInf`, and both clauses of (iii) are
`prodCondWeakConvOuterAS_bootProcLInf` (`Bootstrap/AlmostSureOuter.lean`); by the route of
the proof of Theorem 3.7.3, pp. 497–498; §3.7.1, pp. 492–493). Let
`X₀, X₁, …` be i.i.d. with law `P`, let `𝓕` be pointwise measurable (Example 2.3.4, p. 174)
with envelope `G ∈ L₂(P)` and finite `L₂(P)`-nets at every radius, and let `ν` be a Borel
probability measure on `ℓ^∞(𝓕)` with the centered Gaussian marginals of covariance
`cov(f(X₀), g(X₀))` (`hνm`) and almost all paths uniformly `L₂(P)`-continuous (`hνc`) (these
conditions determine `ν` uniquely as the law of the tight `P`-Brownian bridge; continuity is for
the uncentred `L₂(P)` distance, equivalent to `ρ_P` under the envelope). Assume the Rademacher
asymptotic equicontinuity in mean `hrad`. The envelope condition `G ∈ L₂(P)` is equivalent to
the book's `P*‖f − Pf‖²_𝓕 < ∞` for a class with finite envelope; pointwise measurability is an
extra hypothesis (the book uses outer expectations); the Donsker property is replaced by
`hnet`, `ν` and `hrad`, and `hrad`, a consequence of (i) in the book (Lemmas 2.3.6 and 2.3.11),
is assumed here (it is discharged for VC-subgraph classes in
`exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_vc`). Then almost surely the conditional
law of the Efron bootstrap process `Ĝₙ` given the data converges to `ν` in the bounded
Lipschitz distance (§1.12, p. 72; §1.13, p. 76):
`d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) → 0`.

For almost every sample path the assembly `tendsto_dBL_of_marginals_of_osc` applies, with the
countable union of finite nets of radii `1 / (N + 1)`: the marginals converge by
`ae_tendsto_dBL_map_coordVec` (countably many tuples), and the oscillation is controlled by
`exists_ae_limsup_bootSupMean_le` (countably many radii) together with
`lintegral_osc_bootLawLInf_le`. -/
theorem ae_tendsto_dBL_bootLawLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
      (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  -- the countable union of finite nets
  choose k φ jf hjf using fun N : ℕ =>
    exists_fin_net hnet (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)
  have hD : ∀ δ > 0, ∃ m, ∃ ψ : Fin m → 𝓕, (∀ j, ψ j ∈ ⋃ N, range (φ N)) ∧
      ∀ t, ∃ j, l2Dist (μ.map (X 0)) 𝓕 t (ψ j) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨k N, φ N, fun j => mem_iUnion.2 ⟨N, j, rfl⟩, fun t => ⟨jf N t, (hjf N t).trans hN⟩⟩
  -- the marginals at the countably many tuples of net points
  have hmarg : ∀ᵐ ω ∂μ, ∀ q : Σ m : ℕ, Fin m → Σ N : ℕ, Fin (k N),
      Tendsto (fun n => dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
        (coordVec fun l => φ (q.2 l).1 (q.2 l).2))
        (ν.map (coordVec fun l => φ (q.2 l).1 (q.2 l).2))) atTop (𝓝 0) :=
    ae_all_iff.2 fun q => ae_tendsto_dBL_map_coordVec hX hind hid hpm.1 hG2 hG _ (hνm _ _)
  -- the oscillation at the countably many radii
  choose δ hδ hδae using fun j : ℕ => exists_ae_limsup_bootSupMean_le hX hind hid hpm hG2 hG
    hrad (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [hmarg, ae_all_iff.2 hδae] with ω hmω hoω
  refine tendsto_dBL_of_marginals_of_osc (L := fun n => bootLawLInf hG (fun i : Fin n => X i ω))
    (ρ := l2Dist (μ.map (X 0)) 𝓕) hD hνc' (fun m ψ hψ => ?_) (fun ε hε => ?_)
  · have hp : ∀ l, ∃ p : Σ N : ℕ, Fin (k N), φ p.1 p.2 = ψ l := fun l => by
      obtain ⟨N, j, hj⟩ := mem_iUnion.1 (hψ l)
      exact ⟨⟨N, j⟩, hj⟩
    choose p hp using hp
    obtain rfl : ψ = fun l => φ (p l).1 (p l).2 := funext fun l => (hp l).symm
    exact hmω ⟨m, p⟩
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 32 by positivity)
    refine ⟨δ j, hδ j, ?_⟩
    calc limsup (fun n => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist (μ.map (X 0)) 𝓕) (δ j) z))
          ∂(bootLawLInf hG (fun i : Fin n => X i ω))) atTop
        ≤ limsup (fun n => bootSupMean (pairDiff 𝓕 (μ.map (X 0)) (δ j))
          (fun i : Fin n => X i ω)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n =>
            lintegral_osc_bootLawLInf_le hG hf2 (δ j) _)
      _ ≤ ENNReal.ofReal (32 * (1 / ((j : ℝ) + 1))) := hoω j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end Main

/-! ### Combination with the Donsker theorem -/

section Donsker

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Donsker theorem and bootstrap almost surely**: under the hypotheses of
`exists_weakConv_empProcLInf` (finite `L₂(P)`-nets and asymptotic `L₂(P)`-equicontinuity of
`𝔾ₙ`), pointwise measurability (Example 2.3.4, p. 174; an extra hypothesis, the book uses outer
expectations), a square-integrable envelope (equivalent to the book's `P*‖f − Pf‖²_𝓕 < ∞` for a
class with finite envelope) and the Rademacher equicontinuity hypothesis `hrad` (a consequence
of the Donsker property in the book, Lemmas 2.3.6 and 2.3.11, but assumed here; it is
discharged for VC-subgraph classes in `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_vc`),
the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel probability measure `ν`, and
almost surely the conditional law of the bootstrap process converges to the same `ν` in the
bounded Lipschitz distance (van der Vaart and Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii),
p. 494, first clause, almost surely with a `μ`-null exceptional set; the book's →as* form,
obtained through a measurable majorant, is
`exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf` in `Bootstrap/AlmostSureOuter.lean`,
together with the second clause of (iii)). -/
theorem exists_weakConv_and_ae_tendsto_dBL_bootLawLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
        (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, -, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  refine ⟨ν, hνp, hw, ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet hrad
    (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw)⟩

/-- **Donsker theorem and bootstrap almost surely for VC-subgraph classes** (van der Vaart and
Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause, almost surely with a
`μ`-null exceptional set; the book's →as* form, obtained through a measurable majorant, is
`tendstoOuterAS_dBL_bootLawLInf` (with `prodCondWeakConvOuterAS_bootProcLInf` for both clauses)
in `Bootstrap/AlmostSureOuter.lean`; for classes that are Donsker by Theorems 2.6.7 (p. 206)
and 2.5.2 (p. 192), the square-integrable-envelope case noted in the proof of Theorem 2.6.8
(p. 207)): let `X₀, X₁, …` be i.i.d. with law `P`, let `𝓕` be a nonempty pointwise measurable class
(Example 2.3.4, p. 174) whose subgraphs form a VC class, with a measurable envelope `F`,
`P F² < ∞`. Then the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel probability
measure `ν`, and almost surely the conditional law of the Efron bootstrap process given the data
converges to the same `ν` in the bounded Lipschitz distance (§1.12,
p. 72). -/
theorem exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_vc (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hVC : IsVCClass (subgraph '' 𝓕))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 (μ.map (X 0))) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hF2.integrable one_le_two) hF (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hF (fun i : Fin n => X i ω)) ν) atTop
        (𝓝 0) := by
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  -- pointwise approximation implies approximation in `L₂(P)` by dominated convergence
  have happrox' : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)) := by
    intro f hf
    obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
    refine ⟨g, hg𝓖, ?_, hgf⟩
    refine tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
      (fun m => h𝓕m _ (h𝓖𝓕 (hg𝓖 m))) (h𝓕m f hf) (fun m z => ?_) hgf
    have h1 := hF _ (h𝓖𝓕 (hg𝓖 m)) z
    have h2 := hF f hf z
    calc |g m z - f z| ≤ |g m z| + |f z| := abs_sub _ _
      _ ≤ 2 * F z := by linarith
  have hpm' : IsPointwiseMeasurable 𝓕 := ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩
  exact exists_weakConv_and_ae_tendsto_dBL_bootLawLInf hX hind hid hpm' hF2 hF
    (fun _ hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc_of_forall μ X hX hind hid hVC h𝓕m
      hFm hF hF2 h𝓖𝓕 h𝓖c happrox' hx hη)
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hX hind hid hpm' hVC hFm hF hF2)

end Donsker

end EmpiricalProcess
