/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasureLower
import EmpiricalProcess.Probability.BorellTIS

/-!
# The majorizing measure lower bound for general Gaussian processes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
**Proposition 2.2.18** (p. 161), lower inequality: `c γ₂(T, ρ_X) ≤ E sup_{s,t} |X_s − X_t|` for a
Gaussian process with its standard-deviation semimetric `ρ_X(s, t) = sd(X_s − X_t)`. The book
cites M. Talagrand (2014), *Upper and Lower Bounds for Stochastic Processes*, Chapter 2.
`EmpiricalProcess.Maximal.MajorizingMeasureLower` proves it, with `1/c = 21000`, for a finite
index set and a process given in the canonical form `X_t = ⟨a_t, g⟩`. This file removes both
restrictions.

## Main results

* `gammaFunctional_le_iSup_finset`, `gammaFunctional_eq_iSup_finset`: **`γ_p` is determined by
  finite subsets**, `γ_p(T, d) = sup_{F ⊆ T finite} γ_p(F, d)`, for every pseudo-emetric space
  and every `p`. The proof takes near-optimal partitions of the finite subsets and passes to
  their limit along an ultrafilter on the finite subsets: two points lie in the same limit set
  at level `j` if they lie in the same set for ultrafilter-almost every `F`. The limit
  partitions are nested, have at most `e^{2ʲ} − 1` sets, and their chaining sums are bounded
  by the limit of the finite ones (a finite sum of diameters is a supremum over finitely many
  pairs, `sum_range_iSup_add_le`).
* `exists_map_eq_map_gaussPi`: **canonical representation**: a Gaussian process
  (`IsGaussianProcess`) on a finite index set `ι` has the law of `(E Xᵢ + ⟨aᵢ, g⟩)ᵢ`, `g`
  standard Gaussian on `ℝ^ι`, with `Var(Xₛ − Xₜ) = ‖aₛ − aₜ‖²` (the `aᵢ` are the rows of the
  square root of the covariance matrix).
* `gammaFunctional_le_lintegral_iSup_enorm_sub`: **Proposition 2.2.18, lower inequality, for
  an arbitrary Gaussian process on an arbitrary index set**,
  `γ₂(T, ρ_X) ≤ 21000 ∫ sup_{s,t ∈ T} |X_s − X_t| dP` (lower Lebesgue integral of the
  `[0, ∞]`-valued supremum).
* `gammaFunctional_le_integral_iSup_abs_sub_of_isGaussianProcess`: the same for a finite index
  set with the Bochner integral, as in the book.
* `isGaussianProcess_mul_id`, `sqrt_variance_mul_id_sub`: the process `X_t = t g` for the
  non-vacuity examples, among them an infinite index set `[0, 1]`.

## Deviations from the book

* The book assumes a zero-mean separable process. Neither is needed: the means are removed by
  the symmetry of the standard Gaussian law (`E sup |c + Z| ≥ E sup |Z|` for `Z` symmetric and
  `c_{st} = E X_s − E X_t`), and the reduction to finite subsets uses no separability. For a
  separable process the supremum is a.s. a countable supremum, hence measurable, and the lower
  integral is the book's expectation; in general it is at most the outer expectation.
* The constant is explicit, `1/c = 21000`. The upper inequality of Proposition 2.2.18 is the
  generic chaining bound (`genericChaining_psiExp_gammaFunctional`).
-/

namespace EmpiricalProcess
namespace MajorizingMeasureGeneral

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

/-- Exchange of a finite sum and suprema in `ℝ≥0∞`: if every choice `g` of indices satisfies
`∑_{j < n} f j (g j) + a ≤ B`, then `∑_{j < n} sup_q f j q + a ≤ B`. -/
theorem sum_range_iSup_add_le {κ : Type*} [Nonempty κ] (f : ℕ → κ → ℝ≥0∞) {B : ℝ≥0∞} :
    ∀ (n : ℕ) (a : ℝ≥0∞), (∀ g : ℕ → κ, ∑ j ∈ Finset.range n, f j (g j) + a ≤ B) →
      ∑ j ∈ Finset.range n, (⨆ q, f j q) + a ≤ B
  | 0, a, h => by simpa using h (fun _ => Classical.arbitrary κ)
  | n + 1, a, h => by
    classical
    rw [Finset.sum_range_succ, add_assoc, ENNReal.iSup_add, ENNReal.add_iSup]
    refine iSup_le fun q => sum_range_iSup_add_le f n _ fun g => ?_
    have := h (Function.update g n q)
    rw [Finset.sum_range_succ, Function.update_self] at this
    have e : ∑ j ∈ Finset.range n, f j (Function.update g n q j) =
        ∑ j ∈ Finset.range n, f j (g j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
    rw [e, add_assoc] at this
    exact this

section Finite

variable {T : Type*} [PseudoEMetricSpace T]

/-- **`γ_p` is determined by finite subsets**: `γ_p(T, d) ≤ sup_F γ_p(F, d)` over finite
`F ⊆ T`, for every pseudo-emetric space `T` and every `p` (no separability). -/
theorem gammaFunctional_le_iSup_finset (p : ℝ) :
    gammaFunctional T p ≤ ⨆ F : Finset T, gammaFunctional F p := by
  classical
  refine le_of_forall_gt_imp_ge_of_dense fun M' hM' => ?_
  -- near-optimal labelings of every finite subset
  have hF : ∀ F : Finset T, ∃ c : ℕ → F → ℕ,
      (∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t) ∧
      (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) ∧
      ⨆ t, ∑' j : ℕ, ediam {s | c j s = c j t} * ENNReal.ofReal (2 ^ ((j : ℝ) / p)) < M' := by
    intro F
    have h := (le_iSup (fun F : Finset T => gammaFunctional F p) F).trans_lt hM'
    unfold gammaFunctional at h
    simp only [iInf_lt_iff] at h
    obtain ⟨c, hn, hc, h⟩ := h
    exact ⟨c, hn, hc, h⟩
  choose c hnest hcount hsum using hF
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (2 ^ ((j : ℝ) / p)) with hw
  have hw0 : ∀ j, w j ≠ 0 := fun j => (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hwt : ∀ j, w j ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  -- an ultrafilter on finite subsets, finer than `atTop`
  let U : Ultrafilter (Finset T) := Ultrafilter.of atTop
  have hU : ∀ s : T, ∀ᶠ F in (U : Filter (Finset T)), s ∈ F := fun s =>
    Eventually.filter_mono (Ultrafilter.of_le atTop)
      ((eventually_ge_atTop {s}).mono fun F hF => hF (Finset.mem_singleton_self s))
  -- the limit relations
  let R : ℕ → T → T → Prop := fun j s t =>
    ∀ᶠ F in (U : Filter (Finset T)), ∃ (hs : s ∈ F) (ht : t ∈ F), c F j ⟨s, hs⟩ = c F j ⟨t, ht⟩
  have Rrefl : ∀ j s, R j s s := fun j s => (hU s).mono fun F hs => ⟨hs, hs, rfl⟩
  have Rsymm : ∀ j s t, R j s t → R j t s := fun j s t h =>
    h.mono fun F ⟨hs, ht, e⟩ => ⟨ht, hs, e.symm⟩
  have Rtrans : ∀ j s t u, R j s t → R j t u → R j s u := fun j s t u h1 h2 =>
    (h1.and h2).mono fun F ⟨⟨hs, _, e1⟩, ⟨_, hu, e2⟩⟩ => ⟨hs, hu, e1.trans e2⟩
  have Rnest : ∀ j s t, R (j + 1) s t → R j s t := fun j s t h =>
    h.mono fun F ⟨hs, ht, e⟩ => ⟨hs, ht, hnest F j _ _ e⟩
  -- pairwise inequivalent points are few
  have hfew : ∀ j (A : Finset T), (∀ s ∈ A, ∀ t ∈ A, s ≠ t → ¬ R j s t) →
      ((A.card : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
    intro j A hA
    have hev : ∀ᶠ F in (U : Filter (Finset T)), (∀ s ∈ A, s ∈ F) ∧
        ∀ s ∈ A, ∀ t ∈ A, s ≠ t →
          ¬ ∃ (hs : s ∈ F) (ht : t ∈ F), c F j ⟨s, hs⟩ = c F j ⟨t, ht⟩ := by
      refine (eventually_all_finset A).2 (fun s _ => hU s) |>.and ?_
      refine (eventually_all_finset A).2 fun s hs => (eventually_all_finset A).2 fun t ht => ?_
      by_cases hst : s = t
      · exact Eventually.of_forall fun _ h => absurd hst h
      · exact (Ultrafilter.eventually_not.2 (hA s hs t ht hst)).mono fun _ h _ => h
    obtain ⟨F, hAF, hdist⟩ := hev.exists
    let g : T → ℕ := fun s => if h : s ∈ F then c F j ⟨s, h⟩ else 0
    have hinj : Set.InjOn g A := by
      intro s hs t ht hst
      by_contra hne
      refine hdist s hs t ht hne ⟨hAF s hs, hAF t ht, ?_⟩
      simpa [g, hAF s hs, hAF t ht] using hst
    have hsub : ((A.image g : Finset ℕ) : Set ℕ) ⊆ range (c F j) := by
      intro n hn
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hn
      exact ⟨⟨s, hAF s hs⟩, by simp [g, hAF s hs]⟩
    have h1 : (A.card : ℕ∞) ≤ (range (c F j)).encard := by
      rw [← Finset.card_image_of_injOn hinj, ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    exact (ENat.toENNReal_le.2 h1).trans (hcount F j)
  -- the quotients are finite
  let S : ℕ → Setoid T := fun j => ⟨R j, ⟨Rrefl j, Rsymm j _ _, Rtrans j _ _ _⟩⟩
  have hreps : ∀ j (B : Finset (Quotient (S j))),
      ((B.card : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
    intro j B
    have hA := hfew j (B.image Quotient.out) (by
      intro s hs t ht hst hR
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 ht
      refine hst (congrArg Quotient.out ?_)
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound hR)
    rwa [Finset.card_image_of_injective _ Quotient.out_injective] at hA
  have hfin : ∀ j, Finite (Quotient (S j)) := by
    intro j
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq (Quotient (S j))
      (⌈Real.exp (2 ^ j)⌉₊)
    have hA := hreps j B
    rw [hB] at hA
    have : ENNReal.ofReal (Real.exp (2 ^ j) - 1) < ((⌈Real.exp (2 ^ j)⌉₊ : ℕ∞) : ℝ≥0∞) := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        ((sub_lt_self _ one_pos).trans_le (Nat.le_ceil _))
    exact absurd hA (not_le.2 this)
  -- the limit labelings
  let c' : ℕ → T → ℕ := fun j t =>
    haveI := hfin j
    (Finite.equivFin (Quotient (S j)) (Quotient.mk (S j) t) : ℕ)
  have hc'iff : ∀ j s t, c' j s = c' j t ↔ R j s t := by
    intro j s t
    have := hfin j
    constructor
    · intro h
      exact Quotient.exact ((Finite.equivFin _).injective (Fin.ext h))
    · intro h
      show ((Finite.equivFin _ (Quotient.mk (S j) s) : ℕ)) =
        ((Finite.equivFin _ (Quotient.mk (S j) t) : ℕ))
      rw [Quotient.sound (s := S j) h]
  unfold gammaFunctional
  refine iInf_le_of_le c' (iInf_le_of_le (fun j s t h => (hc'iff j s t).2
    (Rnest j s t ((hc'iff (j + 1) s t).1 h))) (iInf_le_of_le (fun j => ?_) ?_))
  · -- the number of labels
    have := hfin j
    let _ := Fintype.ofFinite (Quotient (S j))
    have hsub : range (c' j) ⊆ range fun q : Quotient (S j) =>
        ((Finite.equivFin (Quotient (S j)) q : ℕ)) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    have hinj : Function.Injective fun q : Quotient (S j) =>
        ((Finite.equivFin (Quotient (S j)) q : ℕ)) :=
      fun q q' h => (Finite.equivFin _).injective (Fin.ext h)
    refine le_trans (ENat.toENNReal_le.2 ((Set.encard_le_encard hsub).trans
      (le_of_eq hinj.encard_range))) ?_
    have hA := hreps j Finset.univ
    rw [Finset.card_univ] at hA
    rwa [ENat.card_eq_coe_fintype_card]
  · -- the chaining sums
    refine iSup_le fun t => ?_
    have hcell : ∀ j, {s | c' j s = c' j t} = {s | R j s t} := fun j =>
      Set.ext fun s => hc'iff j s t
    let f : ℕ → T × T → ℝ≥0∞ := fun j q =>
      if R j q.1 t ∧ R j q.2 t then edist q.1 q.2 * w j else 0
    have hdiam : ∀ j, ediam {s | c' j s = c' j t} * w j ≤ ⨆ q, f j q := by
      intro j
      rw [hcell, ← ENNReal.le_div_iff_mul_le (Or.inl (hw0 j)) (Or.inl (hwt j))]
      refine ediam_le fun x hx y hy => ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl (hw0 j)) (Or.inl (hwt j))]
      refine le_trans (le_of_eq ?_) (le_iSup (f j) (x, y))
      exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨hx, hy⟩)).symm
    have : Nonempty (T × T) := ⟨(t, t)⟩
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    refine (Finset.sum_le_sum fun j _ => hdiam j).trans ?_
    have := sum_range_iSup_add_le f (B := M') n 0 fun g => ?_
    · simpa using this
    rw [add_zero]
    have hev : ∀ᶠ F in (U : Filter (Finset T)), t ∈ F ∧ ∀ j ∈ Finset.range n,
        (R j (g j).1 t ∧ R j (g j).2 t) →
          ∃ (h1 : (g j).1 ∈ F) (h2 : (g j).2 ∈ F) (ht : t ∈ F),
            c F j ⟨_, h1⟩ = c F j ⟨t, ht⟩ ∧ c F j ⟨_, h2⟩ = c F j ⟨t, ht⟩ := by
      refine (hU t).and ((eventually_all_finset _).2 fun j _ => ?_)
      by_cases hj : R j (g j).1 t ∧ R j (g j).2 t
      · exact (hj.1.and hj.2).mono fun F ⟨⟨h1, ht, e1⟩, ⟨h2, _, e2⟩⟩ _ => ⟨h1, h2, ht, e1, e2⟩
      · exact Eventually.of_forall fun _ h => absurd h hj
    obtain ⟨F, htF, hF⟩ := hev.exists
    calc ∑ j ∈ Finset.range n, f j (g j)
        ≤ ∑ j ∈ Finset.range n, ediam {s | c F j s = c F j ⟨t, htF⟩} * w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [f]
          split_ifs with hR
          · obtain ⟨h1, h2, ht, e1, e2⟩ := hF j hj hR
            gcongr
            have := edist_le_ediam_of_mem (s := {s | c F j s = c F j ⟨t, htF⟩})
              (x := ⟨_, h1⟩) (y := ⟨_, h2⟩) e1 e2
            simpa [Subtype.edist_eq] using this
          · exact zero_le
      _ ≤ ∑' j, ediam {s | c F j s = c F j ⟨t, htF⟩} * w j := ENNReal.sum_le_tsum _
      _ ≤ ⨆ t', ∑' j, ediam {s | c F j s = c F j t'} * w j :=
          le_iSup (fun t' => ∑' j, ediam {s | c F j s = c F j t'} * w j) ⟨t, htF⟩
      _ ≤ M' := (hsum F).le

/-- **`γ_p` is determined by finite subsets**: `γ_p(T, d) = sup_F γ_p(F, d)` over finite
`F ⊆ T` with the induced distance. -/
theorem gammaFunctional_eq_iSup_finset (p : ℝ) :
    gammaFunctional T p = ⨆ F : Finset T, gammaFunctional F p :=
  le_antisymm (gammaFunctional_le_iSup_finset p) (iSup_le fun _ =>
    MajorizingMeasureLower.gammaFunctional_le_of_isometry isometry_subtypeVal p)

end Finite

/-- `γ_p` of an empty space is `0`. -/
theorem gammaFunctional_of_isEmpty {T : Type*} [PseudoEMetricSpace T] [IsEmpty T] (p : ℝ) :
    gammaFunctional T p = 0 := by
  refine le_antisymm ?_ zero_le
  unfold gammaFunctional
  refine iInf_le_of_le (fun _ _ => 0) (iInf_le_of_le (fun _ _ _ _ => rfl)
    (iInf_le_of_le (fun j => ?_) ?_))
  · rw [Set.range_eq_empty, Set.encard_empty]
    simp
  · exact (iSup_of_empty _).le

/-! ### Reduction of a finite Gaussian process to the canonical form -/

section Reduction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

open WithLp GaussianComparison in
/-- The standard Gaussian law on `ℝ^κ` is symmetric. -/
theorem gaussPi_map_neg (κ : Type*) [Fintype κ] :
    (gaussPi κ).map (fun x => -x) = gaussPi κ := by
  have h : (fun x : κ → ℝ => -x) = fun x i => (fun r : ℝ => -r) (x i) := rfl
  rw [h, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  simp [gaussianReal_map_neg]

open WithLp GaussianComparison in
/-- **Canonical representation of a finite Gaussian process.** If `(Xᵢ)_{i ∈ ι}` is a Gaussian
process on a finite index set, there are vectors `aᵢ ∈ ℝ^ι` such that `(Xᵢ)ᵢ` has the law of
`(E Xᵢ + ⟨aᵢ, g⟩)ᵢ` with `g` standard Gaussian on `ℝ^ι`; in particular
`Var(Xₛ − Xₜ) = ‖aₛ − aₜ‖²`, so the standard-deviation semimetric of `X` is the Euclidean
distance of the representing vectors (the rows of a square root of the covariance matrix). -/
theorem exists_map_eq_map_gaussPi {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) :
    ∃ a : ι → ι → ℝ, (∀ s t, Var[X s - X t; P] = ∑ k, (a s k - a t k) ^ 2) ∧
      P.map (fun ω i => X i ω) =
        (gaussPi ι).map (fun x i => (∫ ω, X i ω ∂P) + ∑ k, a i k * x k) := by
  classical
  have := hX.isProbabilityMeasure
  obtain ⟨hC, hlaw⟩ := BorellTIS.map_toLp_eq_multivariateGaussian hX
  set C : Matrix ι ι ℝ := Matrix.of fun i j => cov[X i, X j; P] with hCdef
  set m := (P.map (fun ω => toLp 2 (fun i => X i ω)))[id] with hm
  set A := CFC.sqrt C with hAdef
  have hAA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hAs : ∀ i k, A k i = A i k := by
    have h1 : star A = A := (CFC.sqrt_nonneg C).isSelfAdjoint
    intro i k
    have := congrFun (congrFun h1 i) k
    simpa [Matrix.star_apply] using this
  have hcov : ∀ i j, cov[X i, X j; P] = ∑ k, A i k * A j k := by
    intro i j
    have h := congrFun (congrFun hAA i) j
    rw [Matrix.mul_apply] at h
    rw [show cov[X i, X j; P] = C i j from rfl, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [hAs j k]
  have hmem : ∀ i, MemLp (X i) 2 P := fun i => (hX.hasGaussianLaw_eval i).memLp_two
  have hY : AEMeasurable (fun ω => toLp 2 (fun i => X i ω)) P :=
    (BorellTIS.hasGaussianLaw_toLp hX).aemeasurable
  have hXv : AEMeasurable (fun ω i => X i ω) P := AEMeasurable.of_eval hX.aemeasurable
  set ψ : (ι → ℝ) → (ι → ℝ) := fun x i => m i + ∑ k, A i k * x k with hψ
  have hψc : Continuous ψ := continuous_pi fun i => continuous_const.add
    (continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))
  have hlaw' : P.map (fun ω i => X i ω) = (gaussPi ι).map ψ := by
    have h1 : (fun ω i => X i ω) = ofLp ∘ (fun ω => toLp 2 (fun i => X i ω)) := rfl
    have h2 : ψ = ofLp ∘ (fun x => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ∘ toLp 2 := by
      funext x i
      simp [ψ, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct]
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_ofLp 2 _).aemeasurable hY,
      hlaw, multivariateGaussian, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (by fun_prop), h2]
  have hmean : ∀ i, m i = ∫ ω, X i ω ∂P := by
    intro i
    have e1 : ∫ ω, X i ω ∂P = ∫ y, y i ∂(P.map fun ω i => X i ω) :=
      (integral_map hXv (continuous_apply i).aestronglyMeasurable).symm
    rw [e1, hlaw', integral_map hψc.measurable.aemeasurable
      (continuous_apply i).aestronglyMeasurable]
    simp only [ψ]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ =>
      (integrable_coord k).const_mul (A i k)), integral_finsetSum _ fun k _ =>
      (integrable_coord k).const_mul (A i k)]
    have h0 : ∀ k, ∫ x, A i k * x k ∂gaussPi ι = 0 := fun k => by
      rw [integral_const_mul]
      have := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := k)
        (f := fun a : ℝ => a) aestronglyMeasurable_id
      rw [this, integral_id_gaussianReal, mul_zero]
    simp [h0]
  refine ⟨A, fun s t => ?_, ?_⟩
  · rw [variance_sub (hmem s) (hmem t), ← covariance_self (hX.aemeasurable s),
      ← covariance_self (hX.aemeasurable t), hcov, hcov, hcov]
    have : ∀ k, (A s k - A t k) ^ 2 = A s k * A s k - 2 * (A s k * A t k) + A t k * A t k :=
      fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · rw [hlaw']
    congr 1
    funext x i
    simp only [ψ, hmean]

end Reduction

/-! ### Proposition 2.2.18, lower inequality, for Gaussian processes -/

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For a finite nonempty index set, `ofReal (max_{s,t} f s t) ≤ B` if every
`ofReal (f s t) ≤ B`. -/
theorem ofReal_iSup_iSup_le {T : Type*} [Finite T] [Nonempty T] {f : T → T → ℝ}
    {B : ℝ≥0∞} (h : ∀ s t, ENNReal.ofReal (f s t) ≤ B) :
    ENNReal.ofReal (⨆ s, ⨆ t, f s t) ≤ B := by
  obtain ⟨s, hs⟩ := exists_eq_ciSup_of_finite (f := fun s => ⨆ t, f s t)
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := f s)
  rw [← hs, ← ht]
  exact h s t

open GaussianComparison in
/-- The core of `gammaFunctional_le_lintegral_iSup_enorm_sub`: a finite nonempty index set. -/
theorem gammaFunctional_le_lintegral_iSup_enorm_sub_of_finite {T : Type*} [PseudoMetricSpace T]
    [Finite T] [Nonempty T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hd : ∀ s t, dist s t = √(Var[X s - X t; P])) :
    gammaFunctional T 2 ≤ 21000 * ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂P := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  set d := Fintype.card T
  set e : T ≃ Fin d := Fintype.equivFin T
  set Y : Fin d → Ω → ℝ := fun l => X (e.symm l) with hYdef
  have hYg : IsGaussianProcess Y P := hX.comp_right e.symm
  obtain ⟨a, hvar, hlaw⟩ := exists_map_eq_map_gaussPi hYg
  set μY : Fin d → ℝ := fun l => ∫ ω, Y l ω ∂P with hμY
  set a' : T → Fin d → ℝ := fun t => a (e t) with ha'def
  have ha' : ∀ s t, dist s t = √(∑ l, (a' s l - a' t l) ^ 2) := by
    intro s t
    rw [hd, ← hvar]
    simp [Y]
  refine (MajorizingMeasureLower.gammaFunctional_le_integral_iSup_abs_sub a' ha').trans ?_
  set L : T → (Fin d → ℝ) → ℝ := fun s x => ∑ l, a' s l * x l with hL
  have hLc : ∀ s, Continuous (L s) := fun s =>
    continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  have hLi : ∀ s, Integrable (L s) (gaussPi (Fin d)) := fun s =>
    integrable_finsetSum _ fun l _ => (integrable_coord l).const_mul (a' s l)
  have hLneg : ∀ s x, L s (-x) = -L s x := fun s x => by
    simp [L, Finset.sum_neg_distrib]
  set G : (Fin d → ℝ) → ℝ := fun x => ⨆ s, ⨆ t, |L s x - L t x| with hG
  have hbdd : ∀ (f : T → T → ℝ) (s : T), BddAbove (Set.range (f s)) :=
    fun f s => (Set.finite_range _).bddAbove
  have hbdd' : ∀ (f : T → T → ℝ), BddAbove (Set.range fun s => ⨆ t, f s t) :=
    fun f => (Set.finite_range _).bddAbove
  have le_sup : ∀ (f : T → T → ℝ) s t, f s t ≤ ⨆ s, ⨆ t, f s t := fun f s t =>
    (le_ciSup (hbdd f s) t).trans (le_ciSup (hbdd' f) s)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    (abs_nonneg _).trans (le_sup (fun s t => |L s x - L t x|) t₀ t₀)
  have hGm : Measurable G := Measurable.iSup fun s => Measurable.iSup fun t =>
    ((hLc s).sub (hLc t)).abs.measurable
  have hGi : Integrable G (gaussPi (Fin d)) := by
    refine Integrable.mono' (g := fun x => ∑ s, ∑ t, |L s x - L t x|)
      (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
        ((hLi s).sub (hLi t)).abs) hGm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
    refine ciSup_le fun s => ciSup_le fun t => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ t, |L s x - L t x|)
      (fun s _ => Finset.sum_nonneg fun t _ => abs_nonneg _) (Finset.mem_univ s))
    exact Finset.single_le_sum (f := fun t => |L s x - L t x|) (fun t _ => abs_nonneg _)
      (Finset.mem_univ t)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)]
  gcongr
  -- the law of `Y` and the symmetrization removing the means
  set ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => μY i + ∑ k, a i k * x k with hψ
  have hψc : Continuous ψ := continuous_pi fun i => continuous_const.add
    (continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))
  set H : (Fin d → ℝ) → ℝ := fun y => ⨆ s, ⨆ t, |y (e s) - y (e t)| with hH
  have hHm : Measurable H := Measurable.iSup fun s => Measurable.iSup fun t =>
    ((continuous_apply (e s)).sub (continuous_apply (e t))).abs.measurable
  have hHψ : ∀ x, H (ψ x) = ⨆ s, ⨆ t, |(μY (e s) + L s x) - (μY (e t) + L t x)| :=
    fun x => rfl
  have hpt : ∀ x, 2 * ENNReal.ofReal (G x) ≤
      ENNReal.ofReal (H (ψ x)) + ENNReal.ofReal (H (ψ (-x))) := by
    intro x
    have hr : 2 * G x ≤ H (ψ x) + H (ψ (-x)) := by
      have : G x ≤ (H (ψ x) + H (ψ (-x))) / 2 := by
        refine ciSup_le fun s => ciSup_le fun t => ?_
        have h1 := le_sup (fun s t => |(μY (e s) + L s x) - (μY (e t) + L t x)|) s t
        have h2 := le_sup (fun s t => |(μY (e s) + L s (-x)) - (μY (e t) + L t (-x))|) s t
        rw [← hHψ] at h1
        rw [← hHψ (-x)] at h2
        simp only [hLneg] at h2
        have h3 := abs_sub ((μY (e s) + L s x) - (μY (e t) + L t x))
          ((μY (e s) + -L s x) - (μY (e t) + -L t x))
        have h4 : (μY (e s) + L s x - (μY (e t) + L t x)) -
            (μY (e s) + -L s x - (μY (e t) + -L t x)) = 2 * (L s x - L t x) := by ring
        rw [h4, abs_mul, abs_two] at h3
        linarith
      linarith
    calc 2 * ENNReal.ofReal (G x) = ENNReal.ofReal (2 * G x) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (H (ψ x) + H (ψ (-x))) := ENNReal.ofReal_le_ofReal hr
      _ ≤ _ := ENNReal.ofReal_add_le
  have hm : Measurable fun x => ENNReal.ofReal (H (ψ x)) :=
    ENNReal.measurable_ofReal.comp (hHm.comp hψc.measurable)
  have hneg : ∫⁻ x, ENNReal.ofReal (H (ψ (-x))) ∂gaussPi (Fin d) =
      ∫⁻ x, ENNReal.ofReal (H (ψ x)) ∂gaussPi (Fin d) := by
    conv_rhs => rw [← gaussPi_map_neg (Fin d)]
    rw [lintegral_map hm measurable_neg]
  have hsym : ∫⁻ x, ENNReal.ofReal (G x) ∂gaussPi (Fin d) ≤
      ∫⁻ x, ENNReal.ofReal (H (ψ x)) ∂gaussPi (Fin d) := by
    have h2 : 2 * ∫⁻ x, ENNReal.ofReal (G x) ∂gaussPi (Fin d) ≤
        2 * ∫⁻ x, ENNReal.ofReal (H (ψ x)) ∂gaussPi (Fin d) := by
      rw [← lintegral_const_mul' _ _ (by norm_num)]
      calc ∫⁻ x, 2 * ENNReal.ofReal (G x) ∂gaussPi (Fin d)
          ≤ ∫⁻ x, (ENNReal.ofReal (H (ψ x)) + ENNReal.ofReal (H (ψ (-x)))) ∂gaussPi (Fin d) :=
            lintegral_mono hpt
        _ = 2 * ∫⁻ x, ENNReal.ofReal (H (ψ x)) ∂gaussPi (Fin d) := by
            rw [lintegral_add_left hm, hneg, two_mul]
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2
  refine hsym.trans ?_
  -- transfer to `P`
  have hYv : AEMeasurable (fun ω i => Y i ω) P := AEMeasurable.of_eval hYg.aemeasurable
  have hHm' : Measurable fun y => ENNReal.ofReal (H y) := ENNReal.measurable_ofReal.comp hHm
  have hψeq : (fun x i => (∫ ω, Y i ω ∂P) + ∑ k, a i k * x k) = ψ := rfl
  rw [← lintegral_map hHm' hψc.measurable, ← hψeq, ← hlaw, lintegral_map' hHm'.aemeasurable hYv]
  refine lintegral_mono fun ω => ofReal_iSup_iSup_le fun s t => ?_
  simp only [Y, Equiv.symm_apply_apply, ← Real.eNorm_eq_ofReal_abs]
  exact le_iSup₂ (f := fun s t => ‖X s ω - X t ω‖ₑ) s t

/-- **Proposition 2.2.18, lower inequality, for general Gaussian processes** (van der Vaart and
Wellner (2023), p. 161; the book cites Talagrand (2014), Chapter 2). Let `(X_t)_{t ∈ T}` be a
Gaussian process (Mathlib's `IsGaussianProcess`) on an arbitrary index set `T`, whose
pseudo-metric is the standard-deviation semimetric `ρ_X(s, t) = sd(X_s − X_t)`. Then
`γ₂(T, ρ_X) ≤ 21000 E sup_{s,t ∈ T} |X_s − X_t|`, the expectation being the lower Lebesgue
integral of the `[0, ∞]`-valued supremum.

Deviations from the book: no separability, no centring and no countability of `T` are
assumed; the constant `1/c = 21000` is explicit. For a non-measurable supremum the lower
integral is at most the outer expectation, so the bound is then stronger than one with `E*`;
for a separable process the supremum is a.s. a countable supremum and the integral is the
book's `E`. The proof reduces to finite subsets: `γ₂(T) = sup_F γ₂(F)`
(`gammaFunctional_le_iSup_finset`), and on a finite set the process has the law of
`E X_t + ⟨a_t, g⟩` (`exists_map_eq_map_gaussPi`); the means are removed by the symmetry of `g`. -/
theorem gammaFunctional_le_lintegral_iSup_enorm_sub {T : Type*} [PseudoMetricSpace T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hd : ∀ s t, dist s t = √(Var[X s - X t; P])) :
    gammaFunctional T 2 ≤ 21000 * ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂P := by
  refine (gammaFunctional_le_iSup_finset 2).trans (iSup_le fun F => ?_)
  rcases isEmpty_or_nonempty F with hF | hF
  · rw [gammaFunctional_of_isEmpty]
    exact zero_le
  · refine (gammaFunctional_le_lintegral_iSup_enorm_sub_of_finite (X := fun t : F => X t)
      (hX.comp_right Subtype.val) fun s t => by rw [Subtype.dist_eq]; exact hd s t).trans ?_
    gcongr with ω
    exact iSup_le fun s => iSup_le fun t =>
      le_iSup₂ (f := fun s t : T => ‖X s ω - X t ω‖ₑ) s.1 t.1

/-- **Proposition 2.2.18, lower inequality, finite index set, Bochner form** (van der Vaart and
Wellner (2023), p. 161): for a Gaussian process `(X_t)_{t ∈ T}` on a finite index set whose
pseudo-metric is the standard-deviation semimetric,
`γ₂(T, ρ_X) ≤ 21000 E max_{s,t ∈ T} |X_s − X_t|`. No centring is assumed. -/
theorem gammaFunctional_le_integral_iSup_abs_sub_of_isGaussianProcess {T : Type*}
    [PseudoMetricSpace T] [Finite T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hd : ∀ s t, dist s t = √(Var[X s - X t; P])) :
    gammaFunctional T 2 ≤ ENNReal.ofReal (21000 * ∫ ω, ⨆ s, ⨆ t, |X s ω - X t ω| ∂P) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [gammaFunctional_of_isEmpty]
    exact zero_le
  have := hX.isProbabilityMeasure
  let _ : Fintype T := Fintype.ofFinite T
  set D : Ω → ℝ := fun ω => ⨆ s, ⨆ t, |X s ω - X t ω| with hD
  have le_sup : ∀ ω s t, |X s ω - X t ω| ≤ D ω := fun ω s t =>
    (le_ciSup (Set.finite_range _).bddAbove t).trans
      (le_ciSup (f := fun s => ⨆ t, |X s ω - X t ω|) (Set.finite_range _).bddAbove s)
  let t₀ : T := hT.some
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => (abs_nonneg _).trans (le_sup ω t₀ t₀)
  have hint : ∀ t, Integrable (X t) P := fun t =>
    ((hX.hasGaussianLaw_eval t).memLp_two).integrable one_le_two
  have hDi : Integrable D P := by
    refine Integrable.mono' (g := fun ω => ∑ s, ∑ t, |X s ω - X t ω|)
      (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
        ((hint s).sub (hint t)).abs)
      (AEMeasurable.iSup fun s => AEMeasurable.iSup fun t =>
        continuous_abs.measurable.comp_aemeasurable
          ((hX.aemeasurable s).sub (hX.aemeasurable t))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 ω)]
    refine ciSup_le fun s => ciSup_le fun t => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ t, |X s ω - X t ω|)
      (fun s _ => Finset.sum_nonneg fun t _ => abs_nonneg _) (Finset.mem_univ s))
    exact Finset.single_le_sum (f := fun t => |X s ω - X t ω|) (fun t _ => abs_nonneg _)
      (Finset.mem_univ t)
  have heq : ∀ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ = ENNReal.ofReal (D ω) := by
    intro ω
    refine le_antisymm (iSup_le fun s => iSup_le fun t => ?_)
      (ofReal_iSup_iSup_le fun s t => ?_)
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_sup ω s t)
    · rw [← Real.eNorm_eq_ofReal_abs]
      exact le_iSup₂ (f := fun s t => ‖X s ω - X t ω‖ₑ) s t
  refine (gammaFunctional_le_lintegral_iSup_enorm_sub hX hd).trans (le_of_eq ?_)
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ hD0),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ### Non-vacuity -/

/-- The process `X_t(ω) = t ω`, `t ∈ ℝ`, on `(ℝ, N(0, 1))` is Gaussian. -/
theorem isGaussianProcess_mul_id :
    IsGaussianProcess (fun (t : ℝ) (ω : ℝ) => t * ω) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun (i : I) => (i : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      using 1
    ext ω i
    simp

/-- The standard-deviation semimetric of `X_t(ω) = t ω` under `N(0, 1)` is `|s − t|`. -/
theorem sqrt_variance_mul_id_sub (s t : ℝ) :
    √(Var[(fun ω : ℝ => s * ω) - (fun ω : ℝ => t * ω); gaussianReal 0 1]) = dist s t := by
  have h : (fun ω : ℝ => s * ω) - (fun ω : ℝ => t * ω) = fun ω => (s - t) * ω := by
    funext ω
    simp only [Pi.sub_apply]
    ring
  rw [h, variance_const_mul, variance_fun_id_gaussianReal, NNReal.coe_one, mul_one,
    Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- Non-vacuity of `gammaFunctional_le_lintegral_iSup_enorm_sub` on an infinite index set:
`T = [0, 1]` with `X_t = t g`, `g ~ N(0, 1)`, whose standard-deviation metric is the usual one;
the right side is `21000 E|g| < ∞`. -/
example : gammaFunctional (↥(Set.Icc (0 : ℝ) 1)) 2 ≤ 21000 * ∫⁻ ω,
    ⨆ s : ↥(Set.Icc (0 : ℝ) 1), ⨆ t : ↥(Set.Icc (0 : ℝ) 1),
      ‖(s : ℝ) * ω - (t : ℝ) * ω‖ₑ ∂gaussianReal 0 1 :=
  gammaFunctional_le_lintegral_iSup_enorm_sub
    (isGaussianProcess_mul_id.comp_right Subtype.val) fun s t => by
      rw [Subtype.dist_eq]
      exact (sqrt_variance_mul_id_sub s t).symm

/-- Non-vacuity of `gammaFunctional_le_integral_iSup_abs_sub_of_isGaussianProcess`: the
two-point set `{0, 1}` with `X_t = t g`. -/
example : gammaFunctional (↥({0, 1} : Set ℝ)) 2 ≤ ENNReal.ofReal (21000 * ∫ ω,
    ⨆ s : ↥({0, 1} : Set ℝ), ⨆ t : ↥({0, 1} : Set ℝ),
      |(s : ℝ) * ω - (t : ℝ) * ω| ∂gaussianReal 0 1) := by
  have : Finite ↥({0, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  exact gammaFunctional_le_integral_iSup_abs_sub_of_isGaussianProcess
    (isGaussianProcess_mul_id.comp_right Subtype.val) fun s t => by
      rw [Subtype.dist_eq]
      exact (sqrt_variance_mul_id_sub s t).symm

end Gaussian

end MajorizingMeasureGeneral
end EmpiricalProcess
