/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Symmetrization.MomentConvergence
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# The Kac central limit theorem: Kac ⇒ Donsker

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.2,
pp. 489–491 (Lemma 3.6.5 and Theorem 3.6.6), with Lemma 2.3.11 (p. 178) for i.i.d. Poisson
processes.

Let `X₁, X₂, …` be i.i.d. with law `P` and let `Nₙ ~ Po(n)` be independent of them, realized on
`(𝒳^∞, P^∞) × (ℕ, Po(n))`. For `Z : 𝒳 → E` with values in an additive group, the Kac sum is
`kacSum Z (x, k) = ∑_{i < k} Z(xᵢ)`, and its law at rate `r` is `kacSumLaw P Z r` (a compound
Poisson law). The Kac process of a class `𝓕` is `𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` (`kacProcLInf`), and
`𝓕` is `P`-Kac (`IsKac`, p. 490) if `𝐙ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law.

## Main results

* `kacSumLaw_conv`: the compound Poisson laws form a convolution semigroup,
  `kacSumLaw r ∗ kacSumLaw s = kacSumLaw (r + s)`. Consequently
  (`map_partialSum_poissonProc`) the Kac sum `∑_{i < Nₙ} Z(Xᵢ)` has the law of `Π₁ + ⋯ + Πₙ`
  for the i.i.d. Poisson processes `Πᵢ = ∑_{j < Yᵢ} Z(X_{i,j})`, `Yᵢ ~ Po(1)` (`poissonProc`
  on `poissonProcLaw P`): the identity in law of p. 490.
* `exists_lintegral_kacSum_le_of_stochBounded`: **Lemma 2.3.11 for i.i.d. Poisson processes**
  in the form the proof of Theorem 3.6.6 uses (the uniform mean bound, `r = 1`): for a
  sup-norm-like `N` (`IsSupNormLike`), if `N(∑_{i<Nₙ} Z(Xᵢ))/√n` is stochastically bounded then
  `E N(∑_{i<Nₙ} Z(Xᵢ)) ≤ C √n` for all `n`.
* `exists_piSumOuterMean_le_of_kacSum_stochBounded`: with Le Cam's lemma 3.6.5, the bound
  `E‖∑_{i<m} Zᵢ‖_T ≤ C √m` for zero-mean processes over a countable index set.
  `exists_piSumOuterMean_centered_le_of_kac`: the mean bound
  `E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for a pointwise measurable class with an integrable
  envelope whose Kac process converges weakly.
* `IsKac.isDonsker`: **Theorem 3.6.6, "Kac ⇒ Donsker"**. `IsDonsker.isKac` repackages the
  existing direction "Donsker ⇒ Kac", and `isKac_iff_isDonsker` is the equivalence of
  Theorem 3.6.6 for pointwise measurable classes in `L₂(P)` with an integrable envelope.
* `isKac_realHalfLineClass`: the half-line indicators form a Kac class under every law on `ℝ`;
  `example`s apply `IsKac.isDonsker` and `exists_lintegral_kacSum_le_of_stochBounded` to them.
* Supporting: `WeakConv.exists_eventually_measure_lt_enorm_le_of_net` (weak convergence gives
  stochastically bounded norms, for a net of probability spaces), `AsymptoticallyTight.sub`,
  `AsymptoticallyTight.of_distTendstoOuterProb` (asymptotic tightness survives perturbations
  that vanish in outer probability), `AsymptoticallyTight.of_comp_fst_prod`,
  `exists_eventually_measure_lt_supNorm_kacSum_le` (the Kac sums are `O_P(√n)` for a Kac class).

## Deviations from the book

* Lemma 2.3.11 is used only through its uniform mean bound, and under stochastic boundedness of
  the normalized sums instead of their weak convergence to a tight Gaussian limit (as in
  `exists_lintegral_maxSum_le_of_stochBounded`). The other assertions of Lemma 2.3.11
  ((i) ⇔ (ii) ⇔ (iii) and the moment convergence) are not formalized for Poisson processes; the
  proof of Theorem 3.6.6 does not need them.
* The book's identity in law between `∑_{i ≤ n} ∑_{j ≤ Yᵢ} (δ_{X_{i,j}} − P)` and
  `∑_{i ≤ Nₙ} (δ_{Xᵢ} − P)` is proved for measurable `Z` as an equality of laws
  (`map_partialSum_poissonProc`), so the i.i.d. Poisson processes live on their own product
  space `poissonProcLaw P` rather than on a common probability space with the data.
* In "Kac ⇒ Donsker", the book assumes a finite envelope and `‖P‖_𝓕 < ∞` and works with outer
  expectations throughout. Here the class is pointwise measurable (Example 2.3.4, p. 174) with an
  integrable envelope, which makes the suprema in Lemma 2.3.11 measurable (they equal suprema over a
  countable subclass). `𝓕 ⊆ L₂(P)` is implied by either side (converse of the central limit theorem,
  as in the proof of Lemma 2.3.9, p. 177); it is assumed here, and the versions without it are
  `IsKac.isDonsker'`, `IsDonsker.isKac'` and `isKac_iff_isDonsker'` in
  `EmpiricalProcess.Probability.ConverseCLT` (through `IsKac.memLp_two`, `IsDonsker.memLp_two`).
  The integrable envelope costs no generality for pointwise measurable classes: a Donsker class has
  one (Corollary 2.3.13, p. 179), and Kac implies Donsker. Tightness of the Kac limit is used only
  for the asymptotic tightness of `𝐙ₙ`; the mean bound needs only its weak convergence.
* The book "finishes as before": with the mean bound, `𝔾ₙ` and `𝐙ₙ − n^{−1/2}(Nₙ − n)P` are
  asymptotically equivalent. Here `𝔾ₙ` is shown asymptotically tight from this equivalence and
  its marginals converge by the multivariate central limit theorem (Theorem 1.5.4), which
  avoids identifying the limit of the difference.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Finset Topology
open scoped ENNReal NNReal

/-! ### The law of a Poisson number of i.i.d. summands -/

section KacSumLaw

variable {𝒳 E : Type*} [MeasurableSpace 𝒳] [AddCommGroup E] [MeasurableSpace E]

/-- The Poisson sum `∑_{i < k} Z(ωᵢ)` at the sample `ω` and the sample size `k` (in §3.6.2,
p. 490, `k = Nₙ ~ Po(n)` and `Z(x) = δₓ − P`, so that this is `𝐍ₙ − Nₙ P`). -/
def kacSum (Z : 𝒳 → E) (p : (ℕ → 𝒳) × ℕ) : E := ∑ i ∈ range p.2, Z (p.1 i)

/-- The law of the Poisson sum `kacSum Z` on `(𝒳^∞, P^∞) × (ℕ, Po(r))` (a compound Poisson
law). -/
noncomputable def kacSumLaw (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → E) (r : ℝ≥0) :
    Measure E :=
  ((canonLaw P).prod (poissonMeasure r)).map (kacSum Z)

theorem isProbabilityMeasure_kacSumLaw (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → E)
    (r : ℝ≥0) : IsProbabilityMeasure (kacSumLaw P Z r) := by
  unfold kacSumLaw; infer_instance

variable [MeasurableAdd₂ E]

theorem measurable_sum_range_comp {Z : 𝒳 → E} (hZ : Measurable Z) (k : ℕ) :
    Measurable fun x : ℕ → 𝒳 => ∑ i ∈ range k, Z (x i) :=
  Finset.measurable_sum _ fun i _ => hZ.comp (measurable_pi_apply i)

theorem measurable_kacSum {Z : 𝒳 → E} (hZ : Measurable Z) : Measurable (kacSum Z) :=
  measurable_from_prod_countable_left fun k => measurable_sum_range_comp hZ k

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {Z : 𝒳 → E}

/-- Conditioning on the Poisson coordinate:
`∫ F d(kacSumLaw r) = ∫ ∫ F(∑_{i<k} Z(xᵢ)) dP^∞(x) dPo(r)(k)`. -/
theorem lintegral_kacSumLaw (hZ : Measurable Z) (r : ℝ≥0) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂kacSumLaw P Z r =
      ∫⁻ k, ∫⁻ x, F (∑ i ∈ range k, Z (x i)) ∂canonLaw P ∂poissonMeasure r := by
  rw [kacSumLaw, lintegral_map hF (measurable_kacSum hZ),
    lintegral_prod_symm (fun z => F (kacSum Z z)) (hF.comp (measurable_kacSum hZ)).aemeasurable]
  rfl

/-- **Concatenation**: for independent samples `x, x' ~ P^∞`,
`∑_{i<k} Z(xᵢ) + ∑_{i<l} Z(x'ᵢ)` has the law of `∑_{i<k+l} Z(xᵢ)`. -/
theorem lintegral_lintegral_sum_range_add (hZ : Measurable Z) (k l : ℕ) {F : E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, ∫⁻ x', F (∑ i ∈ range k, Z (x i) + ∑ i ∈ range l, Z (x' i)) ∂canonLaw P
        ∂canonLaw P =
      ∫⁻ x, F (∑ i ∈ range (k + l), Z (x i)) ∂canonLaw P := by
  set H : (Fin k → 𝒳) → ℝ≥0∞ := fun u =>
    ∫⁻ x', F (∑ j, Z (u j) + ∑ i ∈ range l, Z (x' i)) ∂canonLaw P
  have hsum : Measurable fun u : Fin k → 𝒳 => ∑ j, Z (u j) :=
    Finset.measurable_sum _ fun j _ => hZ.comp (measurable_pi_apply j)
  have hG : Measurable fun q : (Fin k → 𝒳) × (ℕ → 𝒳) =>
      F (∑ j, Z (q.1 j) + ∑ i ∈ range l, Z (q.2 i)) :=
    hF.comp ((hsum.comp measurable_fst).add ((measurable_sum_range_comp hZ l).comp measurable_snd))
  have hH : Measurable H := hG.lintegral_prod_right'
  have hA : Measurable fun x : ℕ → 𝒳 => fun j : Fin k => x j :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hmA : (canonLaw P).map (fun x : ℕ → 𝒳 => fun j : Fin k => x j) =
      Measure.pi fun _ : Fin k => P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) Fin.val_injective
  have hL : (fun x : ℕ → 𝒳 => ∫⁻ x', F (∑ i ∈ range k, Z (x i) +
      ∑ i ∈ range l, Z (x' i)) ∂canonLaw P) = fun x => H (fun j => x j) := by
    funext x
    simp only [H, Finset.sum_range (fun i => Z (x i))]
  rw [hL, ← lintegral_map hH hA, hmA]
  have hR : (fun x : ℕ → 𝒳 => F (∑ i ∈ range (k + l), Z (x i))) =
      fun x => (fun q : (Fin k → 𝒳) × (ℕ → 𝒳) =>
        F (∑ j, Z (q.1 j) + ∑ i ∈ range l, Z (q.2 i))) (seqSplitAt k x) := by
    funext x
    show F _ = F _
    rw [Finset.sum_range_add, Finset.sum_range (fun i => Z (x i))]
    rfl
  rw [hR, (measurePreserving_seqSplitAt P k).lintegral_comp hG,
    lintegral_prod _ hG.aemeasurable]

/-- `∫ F d(kacSumLaw r ∗ kacSumLaw s) = ∫ F d(kacSumLaw (r + s))` for measurable `F ≥ 0`. -/
theorem lintegral_kacSumLaw_conv (hZ : Measurable Z) (r s : ℝ≥0) {F : E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂(kacSumLaw P Z r ∗ kacSumLaw P Z s) = ∫⁻ z, F z ∂kacSumLaw P Z (r + s) := by
  have := isProbabilityMeasure_kacSumLaw P Z s
  set g : ℕ → ℝ≥0∞ := fun m => ∫⁻ x, F (∑ i ∈ range m, Z (x i)) ∂canonLaw P
  set ψ : E × ℕ → ℝ≥0∞ := fun q =>
    ∫⁻ x', F (q.1 + ∑ i ∈ range q.2, Z (x' i)) ∂canonLaw P
  have hψ : Measurable ψ := by
    have : Measurable fun q : (E × ℕ) × (ℕ → 𝒳) => F (q.1.1 + kacSum Z (q.2, q.1.2)) :=
      hF.comp ((measurable_fst.comp measurable_fst).add
        ((measurable_kacSum hZ).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact this.lintegral_prod_right'
  set Φ : E → ℝ≥0∞ := fun a => ∫⁻ l, ψ (a, l) ∂poissonMeasure s
  have hΦ : Measurable Φ := hψ.lintegral_prod_right'
  calc ∫⁻ z, F z ∂(kacSumLaw P Z r ∗ kacSumLaw P Z s)
      = ∫⁻ a, ∫⁻ b, F (a + b) ∂kacSumLaw P Z s ∂kacSumLaw P Z r := Measure.lintegral_conv hF
    _ = ∫⁻ a, Φ a ∂kacSumLaw P Z r :=
        lintegral_congr fun a => lintegral_kacSumLaw hZ s (hF.comp (measurable_const_add a))
    _ = ∫⁻ k, ∫⁻ x, Φ (∑ i ∈ range k, Z (x i)) ∂canonLaw P ∂poissonMeasure r :=
        lintegral_kacSumLaw hZ r hΦ
    _ = ∫⁻ k, ∫⁻ l, g (k + l) ∂poissonMeasure s ∂poissonMeasure r := by
        refine lintegral_congr fun k => ?_
        have hm : Measurable fun q : (ℕ → 𝒳) × ℕ => ψ (∑ i ∈ range k, Z (q.1 i), q.2) :=
          hψ.comp (((measurable_sum_range_comp hZ k).comp measurable_fst).prodMk measurable_snd)
        show ∫⁻ x, ∫⁻ l, ψ (∑ i ∈ range k, Z (x i), l) ∂poissonMeasure s ∂canonLaw P = _
        refine (lintegral_lintegral_swap (μ := canonLaw P) (ν := poissonMeasure s)
          (f := fun x l => ψ (∑ i ∈ range k, Z (x i), l)) hm.aemeasurable).trans ?_
        refine lintegral_congr fun l => ?_
        exact lintegral_lintegral_sum_range_add hZ k l hF
    _ = ∫⁻ m, g m ∂(poissonMeasure r ∗ poissonMeasure s) :=
        (Measure.lintegral_conv (measurable_of_countable g)).symm
    _ = ∫⁻ z, F z ∂kacSumLaw P Z (r + s) := by
        rw [poissonMeasure_conv_poissonMeasure, lintegral_kacSumLaw hZ (r + s) hF]

/-- **The compound Poisson laws form a convolution semigroup**:
`kacSumLaw r ∗ kacSumLaw s = kacSumLaw (r + s)`. This is the identity in law behind the
representation of the Kac process as a sum of i.i.d. Poisson processes (§3.6.2, p. 490). -/
theorem kacSumLaw_conv (hZ : Measurable Z) (r s : ℝ≥0) :
    kacSumLaw P Z r ∗ kacSumLaw P Z s = kacSumLaw P Z (r + s) := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  exact lintegral_kacSumLaw_conv hZ r s (measurable_one.indicator hA)

/-- `kacSumLaw 0` is the point mass at `0`. -/
theorem kacSumLaw_zero (hZ : Measurable Z) : kacSumLaw P Z 0 = Measure.dirac 0 := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_kacSumLaw hZ 0 (measurable_one.indicator hA), poissonMeasure_zero_eq_dirac,
    lintegral_dirac, lintegral_dirac' _ (measurable_one.indicator hA)]
  simp

end KacSumLaw

/-! ### The Kac sum as a sum of i.i.d. Poisson processes -/

section PoissonProcesses

variable {𝒳 E : Type*} [MeasurableSpace 𝒳] [AddCommGroup E] [MeasurableSpace E]
  [MeasurableAdd₂ E] {P : Measure 𝒳} [IsProbabilityMeasure P] {Z : 𝒳 → E}

/-- The law of an i.i.d. sequence of Poisson processes (p. 490): the `i`-th coordinate is the
pair `(X_{i,·}, Yᵢ)` of an i.i.d. sample `X_{i,·} ~ P^∞` and an independent `Yᵢ ~ Po(1)`. -/
noncomputable abbrev poissonProcLaw (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Measure (ℕ → (ℕ → 𝒳) × ℕ) :=
  Measure.infinitePi fun _ : ℕ => (canonLaw P).prod (poissonMeasure 1)

/-- The i.i.d. Poisson processes `Πᵢ = ∑_{j < Yᵢ} Z(X_{i,j})` of p. 490. -/
def poissonProc (Z : 𝒳 → E) (i : ℕ) (ω : ℕ → (ℕ → 𝒳) × ℕ) : E := kacSum Z (ω i)

theorem measurable_poissonProc (hZ : Measurable Z) (i : ℕ) :
    Measurable (poissonProc (𝒳 := 𝒳) Z i) :=
  (measurable_kacSum hZ).comp (measurable_pi_apply i)

theorem iIndepFun_poissonProc (hZ : Measurable Z) :
    iIndepFun (poissonProc Z) (poissonProcLaw P) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (canonLaw P).prod (poissonMeasure 1))
    (X := fun _ => kacSum Z) fun _ => measurable_kacSum hZ

theorem map_poissonProc (hZ : Measurable Z) (i : ℕ) :
    (poissonProcLaw P).map (poissonProc Z i) = kacSumLaw P Z 1 := by
  rw [show poissonProc (𝒳 := 𝒳) Z i = kacSum Z ∘ fun ω => ω i from rfl,
    ← Measure.map_map (measurable_kacSum hZ) (measurable_pi_apply i),
    Measure.infinitePi_map_eval]
  rfl

theorem identDistrib_poissonProc (hZ : Measurable Z) (i : ℕ) :
    IdentDistrib (poissonProc Z i) (poissonProc Z 0) (poissonProcLaw P) (poissonProcLaw P) where
  aemeasurable_fst := (measurable_poissonProc hZ i).aemeasurable
  aemeasurable_snd := (measurable_poissonProc hZ 0).aemeasurable
  map_eq := by rw [map_poissonProc hZ, map_poissonProc hZ]

/-- **Identity in law of the Kac sum with a sum of i.i.d. Poisson processes** (§3.6.2, p. 490):
`Π₁ + ⋯ + Πₙ` has the law of `∑_{i < Nₙ} Z(Xᵢ)`, `Nₙ ~ Po(n)` independent of `X ~ P^∞`. -/
theorem map_partialSum_poissonProc (hZ : Measurable Z) (n : ℕ) :
    (poissonProcLaw P).map (partialSum (poissonProc Z) n) = kacSumLaw P Z n := by
  induction n with
  | zero =>
    have h0 : partialSum (poissonProc Z) 0 = fun _ => (0 : E) :=
      funext fun ω => partialSum_zero _ ω
    rw [h0, Measure.map_const, measure_univ, one_smul, Nat.cast_zero, kacSumLaw_zero hZ]
  | succ n ih =>
    have hsplit : partialSum (poissonProc Z) (n + 1) =
        (∑ j ∈ Ioc 0 n, poissonProc Z j) + poissonProc Z (n + 1) := by
      funext ω
      rw [Pi.add_apply, Finset.sum_apply, partialSum, seqSum,
        Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    have hps : partialSum (poissonProc Z) n = ∑ j ∈ Ioc 0 n, poissonProc Z j := by
      funext ω
      rw [Finset.sum_apply]
      rfl
    have hind := (iIndepFun_poissonProc (P := P) hZ).indepFun_finsetSum_of_notMem
      (measurable_poissonProc hZ) (s := Ioc 0 n) (i := n + 1) (by simp)
    have hmeas : Measurable (∑ j ∈ Ioc 0 n, poissonProc (𝒳 := 𝒳) Z j) := by
      rw [← hps]; exact measurable_partialSum (measurable_poissonProc hZ) n
    rw [hsplit, hind.map_add_eq_map_conv_map hmeas (measurable_poissonProc hZ _), ← hps, ih,
      map_poissonProc hZ, kacSumLaw_conv hZ]
    push_cast
    rfl

/-- `μ(N(Π₁ + ⋯ + Πₙ) ∈ B) = Po(n) ⊗ P^∞ (N(∑_{i<Nₙ} Z(Xᵢ)) ∈ B)` for the i.i.d. Poisson
processes, for any measurable `N`. -/
theorem measure_partialSum_poissonProc_eq (hZ : Measurable Z) {N : E → ℝ≥0∞}
    (hN : Measurable N) (n : ℕ) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    poissonProcLaw P {ω | N (partialSum (poissonProc Z) n ω) ∈ B} =
      ((canonLaw P).prod (poissonMeasure n)) {p | N (kacSum Z p) ∈ B} := by
  have h1 := Measure.map_apply (μ := poissonProcLaw P)
    (measurable_partialSum (measurable_poissonProc hZ) n) (hN hB)
  rw [map_partialSum_poissonProc hZ, kacSumLaw,
    Measure.map_apply (measurable_kacSum hZ) (hN hB)] at h1
  exact h1.symm

/-- `E N(Π₁ + ⋯ + Πₙ) = E N(∑_{i<Nₙ} Z(Xᵢ))`. -/
theorem lintegral_partialSum_poissonProc_eq (hZ : Measurable Z) {N : E → ℝ≥0∞}
    (hN : Measurable N) (n : ℕ) :
    ∫⁻ ω, N (partialSum (poissonProc Z) n ω) ∂poissonProcLaw P =
      ∫⁻ p, N (kacSum Z p) ∂((canonLaw P).prod (poissonMeasure n)) := by
  rw [← lintegral_map hN (measurable_partialSum (measurable_poissonProc hZ) n),
    map_partialSum_poissonProc hZ, kacSumLaw, lintegral_map hN (measurable_kacSum hZ)]

/-- **Uniform first moments of the Poissonized sums from stochastic boundedness** (van der
Vaart and Wellner (2023), Lemma 2.3.11, p. 178, the uniform mean bound of the remark after
Lemma 2.3.9, `r = 1`, for the i.i.d. Poisson processes `Πᵢ = ∑_{j < Yᵢ} Z(X_{i,j})` of
§3.6.2, p. 490). Let `Z : 𝒳 → E` be measurable with values in an additive group with a
sup-norm-like `N` (`supNorm` over a countable index set, or the norm of a separable Banach
space), and `N(Z(x)) < ∞` for every `x`. On `(𝒳^∞, P^∞) × (ℕ, Po(n))` let
`S = ∑_{i < Nₙ} Z(Xᵢ)`. If `N(S)/√n` is stochastically bounded, then `E N(S) ≤ C √n` for every
`n`, with `C < ∞`.

The proof represents `S` in law as `Π₁ + ⋯ + Πₙ` (`map_partialSum_poissonProc`, from the
convolution identity `kacSumLaw_conv`) and applies `exists_lintegral_maxSum_le_of_stochBounded`
to the i.i.d. sequence `Πᵢ` (through Hoffmann-Jørgensen's inequality, Proposition A.1.5).

Deviations: the book's Lemma 2.3.11 assumes weak convergence of `n^{−1/2} ∑ Πᵢ` to a tight
Gaussian limit and treats outer expectations; here stochastic boundedness suffices, no moment
or mean-zero condition is imposed, and measurability of `N ∘ Z` replaces outer expectations.
The finiteness `N(Z(x)) < ∞` is assumed at every `x` (almost every `x` would do). -/
theorem exists_lintegral_kacSum_le_of_stochBounded {N : E → ℝ≥0∞} (hN : IsSupNormLike N)
    (hZ : Measurable Z) (hfin : ∀ x, N (Z x) ≠ ⊤)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      ((canonLaw P).prod (poissonMeasure n))
        {p | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (kacSum Z p)} ≤ ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
      ∫⁻ p, N (kacSum Z p) ∂((canonLaw P).prod (poissonMeasure n)) ≤
        C * ENNReal.ofReal √(n : ℝ) := by
  have hfin' : ∀ᵐ ω ∂poissonProcLaw P, N (poissonProc Z 0 ω) ≠ ⊤ := by
    refine ae_of_all _ fun ω => ne_top_of_le_ne_top ?_
      (hN.sum_le (range (ω 0).2) fun i => Z ((ω 0).1 i))
    exact ENNReal.sum_ne_top.2 fun i _ => hfin _
  have hsb' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      poissonProcLaw P {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        N (partialSum (poissonProc Z) n ω)} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hsb ε hε
    refine ⟨M, hM.mono fun n hn => ?_⟩
    have := measure_partialSum_poissonProc_eq (P := P) hZ hN.measurable n
      (B := Set.Ioi ((M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ))) measurableSet_Ioi
    simp only [Set.mem_Ioi] at this
    rw [this]
    exact hn
  obtain ⟨C, hC, hCn⟩ := exists_lintegral_maxSum_le_of_stochBounded hN
    (measurable_poissonProc hZ) (iIndepFun_poissonProc hZ) (identDistrib_poissonProc hZ)
    hfin' hsb'
  refine ⟨C, hC, fun n => ?_⟩
  rw [← lintegral_partialSum_poissonProc_eq hZ hN.measurable n]
  exact (lintegral_mono fun ω => norm_partialSum_le_maxSum hN n ω).trans (hCn n)

end PoissonProcesses

/-! ### Back to the empirical process: Le Cam's lemma -/

section LeCamMean

variable {𝒳 T : Type*} [MeasurableSpace 𝒳] [Countable T] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Z : 𝒳 → T → ℝ}

/-- **The mean bound for the empirical sums from the Kac sums** (Lemma 2.3.11, p. 178, for the
Poisson processes of p. 490, combined with Le Cam's Poissonization lemma 3.6.5, p. 490, as in
the proof of Theorem 3.6.6, p. 491, "Kac ⇒ Donsker"). Let `Zᵢ = Z(Xᵢ)` be i.i.d. zero-mean
processes indexed by a countable set `T`, with measurable, integrable coordinates and
`sup_t |Z(x)(t)| < ∞` for every `x`. If the Kac sums `∑_{i < Nₙ} Zᵢ`, `Nₙ ~ Po(n)` independent of
the data, are `O_P(√n)` in `sup_t |·|`, then `E‖∑_{i < m} Zᵢ‖_T ≤ C √m` for every `m`.

Deviation: the book assumes the Kac process converges weakly to a tight limit; here only the
stochastic boundedness of the Kac sums is used. The index set is countable, so that the
suprema are measurable; for pointwise measurable classes see
`exists_piSumOuterMean_centered_le_of_kac`. -/
theorem exists_piSumOuterMean_le_of_kacSum_stochBounded
    (hZm : ∀ t, Measurable fun x => Z x t) (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) (hfin : ∀ x, supNorm (Z x) ≠ ⊤)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      ((canonLaw P).prod (poissonMeasure n))
        {p | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (kacSum Z p)} ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P Z (Fin m) ≤ ENNReal.ofReal (C * Real.sqrt m) := by
  have hZ : Measurable Z := measurable_pi_iff.2 hZm
  obtain ⟨C, hC, hCn⟩ := exists_lintegral_kacSum_le_of_stochBounded (P := P)
    isSupNormLike_supNorm hZ hfin hsb
  set a : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-1))
  have ha0 : a ≠ 0 := by
    simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨(a⁻¹ * C).toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
  have hLC := leCam_poissonization_canonLaw P Z hZi hZ0 m
  rw [outerLIntegral_seqPartialSumSup] at hLC
  have hmeas : Measurable fun p : (ℕ → 𝒳) × ℕ => seqPartialSumSup Z p.2 p.1 := by
    have : (fun p : (ℕ → 𝒳) × ℕ => seqPartialSumSup Z p.2 p.1) =
        fun p => supNorm (kacSum Z p) := by
      funext p
      simp only [seqPartialSumSup, supNorm, kacSum, Finset.sum_apply]
    rw [this]
    exact isSupNormLike_supNorm.measurable.comp (measurable_kacSum hZ)
  rw [outerLIntegral_of_measurable hmeas] at hLC
  have heq : ∫⁻ p, seqPartialSumSup Z p.2 p.1 ∂((canonLaw P).prod (poissonMeasure m)) =
      ∫⁻ p, supNorm (kacSum Z p) ∂((canonLaw P).prod (poissonMeasure m)) := by
    congr 1
    funext p
    simp only [seqPartialSumSup, supNorm, kacSum, Finset.sum_apply]
  rw [heq] at hLC
  have h1 : a * piSumOuterMean P Z (Fin m) ≤ C * ENNReal.ofReal (Real.sqrt m) :=
    hLC.trans (hCn m)
  calc piSumOuterMean P Z (Fin m) = a⁻¹ * (a * piSumOuterMean P Z (Fin m)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (C * ENNReal.ofReal (Real.sqrt m)) := by gcongr
    _ = ENNReal.ofReal ((a⁻¹ * C).toReal * Real.sqrt m) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
          (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0) hC), mul_assoc]

end LeCamMean

/-! ### Asymptotic tightness under perturbation -/

section Tightness

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- **Weak convergence gives stochastically bounded norms**, for a net of probability spaces
(the portmanteau theorem, Theorem 1.3.4, p. 17, (i) ⇒ (iii), on the closed sets `{‖z‖ ≥ k}`):
if `Yα ⇝ ν` with `ν` a Borel probability measure, then for every `ε > 0` there is `M` with
`P*(‖Yα‖ > M) ≤ ε` eventually. -/
theorem WeakConv.exists_eventually_measure_lt_enorm_le_of_net [∀ i, IsProbabilityMeasure (μ i)]
    {D : Type*} [SeminormedAddCommGroup D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {Y : ∀ i, Ω i → D} {ν : Measure D} [IsProbabilityMeasure ν] (hw : WeakConv μ Y l ν)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ M : ℝ≥0, ∀ᶠ i in l, μ i {ω | (M : ℝ≥0∞) < ‖Y i ω‖ₑ} ≤ ε := by
  set F : ℕ → Set D := fun k => {z | (k : ℝ) ≤ ‖z‖}
  have hFc : ∀ k, IsClosed (F k) := fun k => isClosed_le continuous_const continuous_norm
  have hanti : Antitone F := fun k l hkl z (hz : (l : ℝ) ≤ ‖z‖) =>
    (show (k : ℝ) ≤ ‖z‖ from le_trans (Nat.cast_le.2 hkl) hz)
  have hlim := tendsto_measure_iInter_atTop (μ := ν)
    (fun k => (hFc k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ k, F k = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    exact absurd (Set.mem_iInter.1 hz k) (not_le.2 hk)
  rw [h0, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  have hls := hw.limsup_measure_le_of_isClosed (hFc k)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hls hk)] with i hi
  refine (measure_mono fun ω hω => ?_).trans hi.le
  have hω' : ((k : ℝ≥0) : ℝ≥0∞) < ‖Y i ω‖ₑ := hω
  rw [← ofReal_norm, show ((k : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal k by simp,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg k)] at hω'
  exact hω'.le

/-- The difference of two asymptotically tight nets in a normed group is asymptotically tight
(Lemma 1.4.3, p. 30, with the continuous map `(x, y) ↦ x − y`). -/
theorem AsymptoticallyTight.sub {E : Type*} [SeminormedAddCommGroup E] {X Y : ∀ i, Ω i → E}
    (hX : AsymptoticallyTight μ X l) (hY : AsymptoticallyTight μ Y l) :
    AsymptoticallyTight μ (fun i ω => X i ω - Y i ω) l := by
  intro ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, h₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨(fun q : E × E => q.1 - q.2) '' (K₁ ×ˢ K₂),
    (hK₁.prod hK₂).image (continuous_fst.sub continuous_snd), fun δ hδ => ?_⟩
  have hsub : ∀ i, μ i {ω | X i ω - Y i ω ∉
      Metric.thickening δ ((fun q : E × E => q.1 - q.2) '' (K₁ ×ˢ K₂))} ≤
      μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K₁} +
        μ i {ω | Y i ω ∉ Metric.thickening (δ / 2) K₂} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨a, ha, hda⟩ := Metric.mem_thickening_iff.1 hc.1
    obtain ⟨b, hb, hdb⟩ := Metric.mem_thickening_iff.1 hc.2
    refine hω (Metric.mem_thickening_iff.2 ⟨a - b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, ?_⟩)
    calc dist (X i ω - Y i ω) (a - b) ≤ dist (X i ω) a + dist (Y i ω) b :=
          dist_sub_sub_le _ _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hda hdb
      _ = δ := add_halves δ
  calc limsup (fun i => μ i {ω | X i ω - Y i ω ∉
        Metric.thickening δ ((fun q : E × E => q.1 - q.2) '' (K₁ ×ˢ K₂))}) l
      ≤ limsup (fun i => μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K₁} +
          μ i {ω | Y i ω ∉ Metric.thickening (δ / 2) K₂}) l := limsup_mono_ennreal hsub
    _ ≤ limsup (fun i => μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K₁}) l +
          limsup (fun i => μ i {ω | Y i ω ∉ Metric.thickening (δ / 2) K₂}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (h₁ _ (half_pos hδ)) (h₂ _ (half_pos hδ))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Asymptotic tightness is preserved by asymptotically negligible perturbations**: if `Xα` is
asymptotically tight and `d(Xα, Yα) →P* 0`, then `Yα` is asymptotically tight (compare
Lemma 1.10.2 (i), p. 57). -/
theorem AsymptoticallyTight.of_distTendstoOuterProb {D : Type*} [PseudoMetricSpace D]
    {X Y : ∀ i, Ω i → D} (hX : AsymptoticallyTight μ X l) (hXY : DistTendstoOuterProb μ X Y l) :
    AsymptoticallyTight μ Y l := by
  intro ε hε
  obtain ⟨K, hK, hKX⟩ := hX ε hε
  refine ⟨K, hK, fun δ hδ => ?_⟩
  have hsub : ∀ i, μ i {ω | Y i ω ∉ Metric.thickening δ K} ≤
      μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K} +
        μ i {ω | δ / 2 < dist (X i ω) (Y i ω)} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hc
    obtain ⟨a, ha, hda⟩ := Metric.mem_thickening_iff.1 hc.1
    refine hω (Metric.mem_thickening_iff.2 ⟨a, ha, ?_⟩)
    calc dist (Y i ω) a ≤ dist (Y i ω) (X i ω) + dist (X i ω) a := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by rw [dist_comm]; exact add_lt_add_of_le_of_lt hc.2 hda
      _ = δ := add_halves δ
  calc limsup (fun i => μ i {ω | Y i ω ∉ Metric.thickening δ K}) l
      ≤ limsup (fun i => μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K} +
          μ i {ω | δ / 2 < dist (X i ω) (Y i ω)}) l := limsup_mono_ennreal hsub
    _ ≤ limsup (fun i => μ i {ω | X i ω ∉ Metric.thickening (δ / 2) K}) l +
          limsup (fun i => μ i {ω | δ / 2 < dist (X i ω) (Y i ω)}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal ε + 0 := by
        refine add_le_add (hKX _ (half_pos hδ)) ?_
        rcases l.eq_or_neBot with rfl | hne
        · simp
        · rw [(hXY _ (half_pos hδ)).limsup_eq]
    _ = ENNReal.ofReal ε := add_zero _

/-- A net on a product space that depends on the first coordinate only: asymptotic tightness
under the product measures gives asymptotic tightness of the first factor, when the second
factors are probability measures. -/
theorem AsymptoticallyTight.of_comp_fst_prod {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] {μ₁ : ∀ i, Measure (α i)} {μ₂ : ∀ i, Measure (β i)}
    [∀ i, IsProbabilityMeasure (μ₂ i)] [∀ i, SFinite (μ₁ i)] {D : Type*} [PseudoMetricSpace D]
    {X : ∀ i, α i → D}
    (h : AsymptoticallyTight (fun i => (μ₁ i).prod (μ₂ i)) (fun i p => X i p.1) l) :
    AsymptoticallyTight μ₁ X l := by
  intro ε hε
  obtain ⟨K, hK, hKX⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => (le_of_eq ?_).trans (hKX δ hδ)⟩
  congr 1
  funext i
  have : {p : α i × β i | X i p.1 ∉ Metric.thickening δ K} =
      {ω | X i ω ∉ Metric.thickening δ K} ×ˢ univ := by
    ext p; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]

end Tightness

/-! ### Kac classes -/

section KacClass

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Kac class** (§3.6.2, p. 490): `sup_f |f(x) − Pf| < ∞` for every `x`, `‖P‖_𝓕 < ∞`, and
the Kac process `𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` on `(𝒳^∞, P^∞) × (ℕ, Po(n))` converges weakly in
`ℓ^∞(𝓕)` (Definition 1.3.3, outer expectations) to a tight Borel probability measure. The two
finiteness conditions make the sample paths bounded (the book requires a finite envelope and
`‖P‖_𝓕 < ∞`). -/
def IsKac (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∃ (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) (ν : Measure (LInf 𝓕)),
    IsProbabilityMeasure ν ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
    WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
      (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The Kac sum of the centered evaluations over a subclass `𝓖 ⊆ 𝓕`, in terms of the Kac
process: `∑_{i<k} (g(ωᵢ) − Pg) = √n 𝐙ₙ(g) − (k − n) Pg` for `n ≥ 1`. -/
theorem kacSum_centered_eq (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖 : 𝓖 ⊆ 𝓕) {n : ℕ} (hn : 0 < n) (p : (ℕ → 𝒳) × ℕ) (g : 𝓖) :
    kacSum (fun x (g : 𝓖) => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) p g =
      Real.sqrt n * kacProcLInf P hB hP n p.2 p.1 ⟨g, h𝓖 g.2⟩ -
        ((p.2 : ℝ) - n) * ∫ z, (g : 𝒳 → ℝ) z ∂P := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  rw [kacProcLInf_apply, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, kacSum, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
  ring

/-- **Kac convergence makes the Kac sums `O_P(√n)`**: if the Kac process of `𝓕` converges weakly
to a Borel probability measure, then for every subclass `𝓖 ⊆ 𝓕` and `ε > 0` there is `M` with
`P(sup_{g ∈ 𝓖} |∑_{i < Nₙ} (g(Xᵢ) − Pg)| > M √n) ≤ ε` eventually. The proof bounds the Kac sum by
`√n ‖𝐙ₙ‖_𝓕 + |Nₙ − n| ‖P‖_𝓕` and uses Chebyshev's inequality for `Nₙ ~ Po(n)`. -/
theorem exists_eventually_measure_lt_supNorm_kacSum_le (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
      (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop, ((canonLaw P).prod (poissonMeasure n))
      {p | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        supNorm (kacSum (fun x (g : 𝓖) => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) p)} ≤ ε := by
  obtain ⟨M₁, hM₁⟩ := hw.exists_eventually_measure_lt_enorm_le_of_net (ENNReal.half_pos hε.ne')
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  set c : ℝ := Real.sqrt (δ : ℝ)⁻¹ with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (inv_pos.2 hδ0')
  have hc2 : c ^ 2 = (δ : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hδ0'.le)
  obtain ⟨B, hBd⟩ := id hP
  set B' : ℝ := max B 0
  have hB' : ∀ f : 𝓕, |∫ z, (f : 𝒳 → ℝ) z ∂P| ≤ B' := fun f =>
    (hBd (mem_range_self f)).trans (le_max_left _ _)
  refine ⟨M₁ + (c * B').toNNReal, ?_⟩
  filter_upwards [hM₁, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set Q := (canonLaw P).prod (poissonMeasure (n : ℝ≥0))
  have hsub : {p : (ℕ → 𝒳) × ℕ | ((M₁ + (c * B').toNNReal : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal √(n : ℝ) <
        supNorm (kacSum (fun x (g : 𝓖) => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) p)} ⊆
      {p | (M₁ : ℝ≥0∞) < ‖kacProcLInf P hB hP n p.2 p.1‖ₑ} ∪
        Set.univ ×ˢ {k : ℕ | c * Real.sqrt n < |(k : ℝ) - ((n : ℝ≥0) : ℝ)|} := by
    intro p hp
    by_contra hcon
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, not_or,
      not_lt, NNReal.coe_natCast] at hcon
    refine (not_lt.2 ?_) hp
    have hZ : ‖kacProcLInf P hB hP n p.2 p.1‖ ≤ M₁ := by
      have := hcon.1
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff M₁.coe_nonneg] at this
      exact this
    have hcast : ((M₁ + (c * B').toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) =
        ENNReal.ofReal (Real.sqrt n * M₁ + |(p.2 : ℝ) - n| * B' +
          (c * Real.sqrt n - |(p.2 : ℝ) - n|) * B') := by
      have hB0 : 0 ≤ B' := le_max_right _ _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hc0.le hB0)]
      ring
    rw [hcast]
    refine iSup_le fun g => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hB0 : 0 ≤ B' := le_max_right _ _
    have hcoord : |kacProcLInf P hB hP n p.2 p.1 ⟨g, h𝓖 g.2⟩| ≤ M₁ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans hZ
    have hPg := hB' ⟨g, h𝓖 g.2⟩
    rw [kacSum_centered_eq hB hP h𝓖 hn0]
    calc |Real.sqrt n * kacProcLInf P hB hP n p.2 p.1 ⟨g, h𝓖 g.2⟩ -
          ((p.2 : ℝ) - n) * ∫ z, (g : 𝒳 → ℝ) z ∂P|
        ≤ Real.sqrt n * M₁ + |(p.2 : ℝ) - n| * B' := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hs]
            exact mul_le_mul_of_nonneg_left hcoord hs.le
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hPg (abs_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by linarith [hcon.2]) hB0)
  have hpois : Q (Set.univ ×ˢ {k : ℕ | c * Real.sqrt n < |(k : ℝ) - ((n : ℝ≥0) : ℝ)|}) ≤ δ := by
    rw [Measure.prod_prod, measure_univ, one_mul]
    refine (poissonMeasure_lt_abs_sub_le (n : ℝ≥0) (mul_pos hc0 hs)).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hn'.le, hc2, NNReal.coe_natCast]
    rw [show (n : ℝ) / ((δ : ℝ)⁻¹ * n) = δ by field_simp]
    exact ENNReal.ofReal_coe_nnreal
  calc Q _ ≤ Q ({p | (M₁ : ℝ≥0∞) < ‖kacProcLInf P hB hP n p.2 p.1‖ₑ} ∪
        Set.univ ×ˢ {k : ℕ | c * Real.sqrt n < |(k : ℝ) - ((n : ℝ≥0) : ℝ)|}) := measure_mono hsub
    _ ≤ ε / 2 + δ := (measure_union_le _ _).trans (add_le_add hn hpois)
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl hδ.le
    _ = ε := ENNReal.add_halves ε

end KacClass

/-! ### Theorem 3.6.6: Kac ⇒ Donsker -/

section KacConverse

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **The mean bound `E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for Kac classes** (proof of
Theorem 3.6.6, p. 491, "Kac ⇒ Donsker": Lemma 2.3.11 for the i.i.d. Poisson processes of p. 490,
then Le Cam's lemma 3.6.5). For a pointwise measurable class (Example 2.3.4, p. 174) with an
integrable envelope whose Kac process converges weakly to a Borel probability measure. Tightness
of the limit is not used. -/
theorem exists_piSumOuterMean_centered_le_of_kac (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|)) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
      (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hi : ∀ f ∈ 𝓖, Integrable f P := fun f hf =>
    hGi.mono' (h𝓕m f (h𝓖𝓕 hf)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f (h𝓖𝓕 hf) z)
  have hfin : ∀ x, supNorm (fun g : 𝓖 => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) ≠ ⊤ := by
    intro x
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (hB x).choose)) (iSup_le fun g => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hB x).choose_spec (mem_range_self (⟨g, h𝓖𝓕 g.2⟩ : 𝓕)))
  obtain ⟨C, hC0, hC⟩ := exists_piSumOuterMean_le_of_kacSum_stochBounded (P := P)
    (Z := fun x (g : 𝓖) => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P)
    (fun g => (h𝓕m g (h𝓖𝓕 g.2)).sub_const _) (integrable_centered_of_mem P hi)
    (integral_centered_of_mem P hi) hfin
    (fun ε hε => exists_eventually_measure_lt_supNorm_kacSum_le hB hP hw h𝓖𝓕 hε)
  refine ⟨C, hC0, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [piSumOuterMean_centered_fin_zero]; exact zero_le
  refine le_trans (le_of_eq ?_) (hC m)
  unfold piSumOuterMean
  congr 1
  funext x
  rw [iSup_enorm_sum_centered_eq_empProcSup P hm x, iSup_enorm_sum_centered_eq_empProcSup P hm x,
    empProcSup_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox hGi hG x]

/-- **Theorem 3.6.6, "Kac ⇒ Donsker"** (van der Vaart and Wellner (2023), p. 491): a `P`-Kac
class is `P`-Donsker. Here the class is pointwise measurable (Example 2.3.4, p. 174), has an
integrable envelope `G`, and consists of functions in `L₂(P)`.

The proof is the book's. The Kac sums are `O_P(√n)`
(`exists_eventually_measure_lt_supNorm_kacSum_le`); as sums of `n` i.i.d. Poisson processes in
law they have `E‖·‖ ≤ C √n` (Lemma 2.3.11, `exists_lintegral_kacSum_le_of_stochBounded`);
Le Cam's lemma 3.6.5 transfers the bound to the empirical sums
(`exists_piSumOuterMean_centered_le_of_kac`). Then `‖𝔾ₙ + n^{−1/2}(Nₙ − n) P − 𝐙ₙ‖_𝓕 → 0` in
outer probability (`measure_lt_kacEmpirical_sub_le`, the first half of the proof), so `𝔾ₙ` is
asymptotically tight as the difference of the asymptotically tight `𝐙ₙ` and
`n^{−1/2}(Nₙ − n) P` up to a negligible term. Its marginals converge by the multivariate central
limit theorem, and Theorem 1.5.4 gives weak convergence to a tight limit.

Deviations: the book assumes only `‖P‖_𝓕 < ∞` and a finite envelope, with outer expectations
throughout. Here pointwise measurability and an integrable envelope make the suprema in Lemma 2.3.11
measurable. `𝓕 ⊆ L₂(P)` is implied by either side (converse of the central limit theorem, as in the
proof of Lemma 2.3.9, p. 177); it is assumed here, and `IsKac.isDonsker'` (in
`EmpiricalProcess.Probability.ConverseCLT`) drops it, through `IsKac.memLp_two`. The integrable
envelope costs no generality for pointwise measurable classes: a Donsker class has one (Corollary
2.3.13, p. 179), and Kac implies Donsker. -/
theorem IsKac.isDonsker (hK : IsKac P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsDonsker P 𝓕 := by
  rcases isEmpty_or_nonempty 𝓕 with h | h
  · exact isDonsker_of_isEmpty
  obtain ⟨hB, hP, ν', hν', htν', hw⟩ := hK
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hpm.1 f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  obtain ⟨C, hC0, hC⟩ := exists_piSumOuterMean_centered_le_of_kac hpm hGi hG hB hP hw
  set m := meanLInfOf P hP
  set Q : ℕ → Measure ((ℕ → 𝒳) × ℕ) := fun n => (canonLaw P).prod (poissonMeasure (n : ℝ≥0))
  -- `𝔾ₙ + n^{−1/2}(Nₙ − n) P − 𝐙ₙ → 0` in outer probability
  have hrate : DistTendstoOuterProb Q
      (fun n p => empProcLInfOf P hB (fun i : Fin n => canonSample i p.1) +
        ((Real.sqrt n)⁻¹ * ((p.2 : ℝ) - n)) • m)
      (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop := by
    intro ε hε
    have hrate := tendsto_measure_lt_sqrt_of_rate (μ := Q)
      (X := fun n p => ⨆ f : 𝓕, ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) -
        ∫ z, (f : 𝒳 → ℝ) z ∂P) - ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) -
          ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) hC0
      (fun n hn M K hM hK => measure_lt_kacEmpirical_sub_le P hi hC0 hC hn hM hK) hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    refine measure_mono fun p hp => ?_
    simp only [mem_ofPred_eq] at hp ⊢
    by_contra hcon
    rw [not_lt] at hcon
    refine (not_lt.2 ?_) hp
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le hε.le fun f => ?_
    rw [empProcLInfOf_add_sub_kacProcLInf_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.2 hs), abs_sub_comm]
    have h1 := (le_iSup (fun f : 𝓕 => ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) -
        ∫ z, (f : 𝒳 → ℝ) z ∂P) - ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) -
          ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) f).trans hcon
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    calc (Real.sqrt n)⁻¹ * |∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
          ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)|
        ≤ (Real.sqrt n)⁻¹ * (ε * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)
      _ = ε := by field_simp
  -- asymptotic tightness of `𝐙ₙ` and of `n^{−1/2}(Nₙ − n) P`
  have hAZ := hw.asymptoticallyTight_of_isTight htν'
  have hsm : Continuous fun r : ℝ => r • m := continuous_id.smul continuous_const
  have hV : WeakConv (fun n : ℕ => poissonMeasure (n : ℝ≥0))
      (fun n (k : ℕ) => ((Real.sqrt n)⁻¹ * ((k : ℝ) - n)) • m) atTop
      ((gaussianReal 0 1).map fun r : ℝ => r • m) :=
    WeakConv.map (X := fun (n : ℕ) (k : ℕ) => (Real.sqrt (n : ℝ))⁻¹ * ((k : ℝ) - (n : ℝ)))
      (g := fun r : ℝ => r • m) weakConv_poisson_standardized hsm
  have htV := isTight_map_of_continuous (isTight_of_polishSpace (gaussianReal 0 1)) hsm
  have hAV : AsymptoticallyTight Q
      (fun n p => ((Real.sqrt n)⁻¹ * ((p.2 : ℝ) - n)) • m) atTop :=
    AsymptoticallyTight.comp_snd_prod (μ₁ := fun _ : ℕ => canonLaw P)
      (μ₂ := fun n : ℕ => poissonMeasure (n : ℝ≥0))
      (Y := fun n (k : ℕ) => ((Real.sqrt n)⁻¹ * ((k : ℝ) - n)) • m)
      (hV.asymptoticallyTight_of_isTight htV)
  -- hence `𝔾ₙ` is asymptotically tight
  have hAG : AsymptoticallyTight Q
      (fun n p => empProcLInfOf P hB (fun i : Fin n => canonSample i p.1)) atTop := by
    refine (hAZ.sub hAV).of_distTendstoOuterProb fun ε hε => ?_
    refine (hrate ε hε).congr fun n => ?_
    congr 1
    ext p
    simp only [mem_ofPred_eq, dist_eq_norm]
    rw [← norm_neg]
    congr! 2
    abel
  have hAG' := AsymptoticallyTight.of_comp_fst_prod (μ₁ := fun _ : ℕ => canonLaw P)
    (μ₂ := fun n : ℕ => poissonMeasure (n : ℝ≥0))
    (X := fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) hAG
  obtain ⟨ν, hν, htν, hwν⟩ := (weakConv_tight_iff (μ := fun _ : ℕ => canonLaw P)
    (X := fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω))
    (l := atTop)).2 ⟨hAG', fun k c => ⟨_, weakConv_coordVec_empProcLInfOf hB hpm.1 hf2 c⟩⟩
  exact ⟨hB, ν, hν, htν, hwν⟩

/-- **Theorem 3.6.6, "Donsker ⇒ Kac"** (p. 491) in terms of `IsKac`: a pointwise measurable
`P`-Donsker class of functions in `L₂(P)` with an integrable envelope is `P`-Kac.
This repackages `IsDonsker.isDonskerL2` and `IsDonskerL2.kac_weakConv_of_integrable`. -/
theorem IsDonsker.isKac (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) : IsKac P 𝓕 := by
  rcases isEmpty_or_nonempty 𝓕 with h | h
  · have hB : IsPointwiseCenteredBounded P 𝓕 := fun x => by
      rw [range_eq_empty]
      exact bddAbove_empty
    have hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|) := by
      rw [range_eq_empty]
      exact bddAbove_empty
    refine ⟨hB, hP, Measure.dirac 0, inferInstance, fun ε _ => ⟨{0}, isCompact_singleton, ?_⟩,
      fun f => ?_⟩
    · rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    · have hf : ∀ z : LInf 𝓕, f z = f 0 := fun z => congrArg f (Subsingleton.elim z 0)
      have hint : ∫ z, f z ∂(Measure.dirac (0 : LInf 𝓕)) = f 0 := by
        rw [integral_congr_ae (g := fun _ => f 0) (Eventually.of_forall hf)]
        simp
      rw [hint]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [show (fun p : (ℕ → 𝒳) × ℕ => f (kacProcLInf P hB hP n p.2 p.1)) =
        fun _ => f 0 from funext fun p => hf _, outerExp_const]
  have hL2 := hD.isDonskerL2 hpm.1 hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf
  obtain ⟨hB, hP, -, ν', -, -, -, hν', htν', hw', -⟩ :=
    hL2.kac_weakConv_of_integrable hpm hGi hG
  exact ⟨hB, hP, ν', hν', htν', hw'⟩

/-- **Theorem 3.6.6 (Kac central limit theorem)** (van der Vaart and Wellner (2023), p. 491): a
pointwise measurable class of functions in `L₂(P)` with an integrable envelope is `P`-Kac if and
only if it is `P`-Donsker. Deviations from the book: pointwise measurability, an integrable envelope
(the book: a finite envelope with `‖P‖_𝓕 < ∞`) and `𝓕 ⊆ L₂(P)` are assumed. `𝓕 ⊆ L₂(P)` is implied
by either side (converse of the central limit theorem, as in the proof of Lemma 2.3.9, p. 177); it
is assumed here, and `isKac_iff_isDonsker'` (in `EmpiricalProcess.Probability.ConverseCLT`) drops
it. The integrable envelope costs no generality for
pointwise measurable classes: a Donsker class has one (Corollary 2.3.13, p. 179), and Kac implies
Donsker. See `IsKac.isDonsker`. The rate `‖𝔾_{Nₙ} − 𝔾ₙ‖*_𝓕 = O_P(n^{−1/4})` of the theorem is
`IsDonskerL2.exists_measure_lt_randomEmpProc_sub_le_of_integrable`. -/
theorem isKac_iff_isDonsker (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsKac P 𝓕 ↔ IsDonsker P 𝓕 :=
  ⟨fun hK => hK.isDonsker hpm hGi hG hf2, fun hD => hD.isKac hpm hGi hG hf2⟩

end KacConverse

/-! ### Non-vacuity: half-line indicators -/

section Examples

/-- The upper half-line indicators `{1_{[t, ∞)} : t ∈ ℝ}` form a `P`-Kac class under every law
`P` on `ℝ` (Theorem 3.6.6, "Donsker ⇒ Kac", p. 491, through `IsDonsker.isKac`). -/
theorem isKac_realHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsKac P realHalfLineClass := by
  have : Nonempty realHalfLineClass := ⟨⟨_, 0, rfl⟩⟩
  have hG : ∀ f ∈ realHalfLineClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z := by
    rintro _ ⟨t, rfl⟩ z
    by_cases h : z ∈ Set.Ici t <;> simp [Set.indicator, h]
  have hf2 : ∀ f ∈ realHalfLineClass, MemLp f 2 P := by
    rintro _ ⟨t, rfl⟩
    exact memLp_indicator_const 2
      (measurableSet_Ici : MeasurableSet (Set.Ici t)).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top _ _))
  have hD : IsDonsker P realHalfLineClass :=
    (isDonskerL2_realHalfLineClass P).isDonsker isPointwiseMeasurable_realHalfLineClass.1
      (integrable_const 1) hG
  exact hD.isKac isPointwiseMeasurable_realHalfLineClass (integrable_const 1) hG hf2

/-- `IsKac.isDonsker` applies to the upper half-line indicators: its hypotheses hold and its
conclusion is the classical Donsker theorem for the empirical distribution function. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] : IsDonsker P realHalfLineClass := by
  refine (isKac_realHalfLineClass P).isDonsker isPointwiseMeasurable_realHalfLineClass
    (G := fun _ => 1) (integrable_const 1) ?_ ?_
  · rintro _ ⟨t, rfl⟩ z
    by_cases h : z ∈ Set.Ici t <;> simp [Set.indicator, h]
  · rintro _ ⟨t, rfl⟩
    exact memLp_indicator_const 2
      (measurableSet_Ici : MeasurableSet (Set.Ici t)).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top _ _))

/-- `exists_lintegral_kacSum_le_of_stochBounded` (Lemma 2.3.11 for i.i.d. Poisson processes)
applies to the processes `Z(x) = (1{x ≥ q} − P[q, ∞))_{q ∈ ℚ}` with the sup-norm over `ℚ`: the
Kac sums satisfy `E sup_q |∑_{i < Nₙ} (1{Xᵢ ≥ q} − P[q, ∞))| ≤ C √n` for all `n`. The stochastic
boundedness hypothesis comes from the Kac property of the half-lines. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
      ∫⁻ p, supNorm (kacSum (fun x (g : ratHalfLineClass) =>
          (g : ℝ → ℝ) x - ∫ z, (g : ℝ → ℝ) z ∂P) p)
        ∂((canonLaw P).prod (poissonMeasure n)) ≤ C * ENNReal.ofReal √(n : ℝ) := by
  have : Countable ratHalfLineClass := (countable_range _).to_subtype
  obtain ⟨hB, hP, ν, hν, -, hw⟩ := isKac_realHalfLineClass P
  have hsub : ratHalfLineClass ⊆ realHalfLineClass := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  refine exists_lintegral_kacSum_le_of_stochBounded isSupNormLike_supNorm
    (measurable_pi_iff.2 fun g => ?_) (fun x => ?_)
    fun ε hε => exists_eventually_measure_lt_supNorm_kacSum_le hB hP hw hsub hε
  · obtain ⟨_, ⟨q, rfl⟩⟩ := g
    exact (measurable_const.indicator measurableSet_Ici).sub_const _
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2)) (iSup_le fun g => ?_)
    obtain ⟨_, ⟨q, rfl⟩⟩ := g
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    have h1 : |(Set.Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ Set.Ici (q : ℝ) <;> simp [Set.indicator, h]
    have h2 : |∫ z, (Set.Ici (q : ℝ)).indicator (fun _ => (1 : ℝ)) z ∂P| ≤ 1 := by
      rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
        abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    linarith

end Examples

end EmpiricalProcess
