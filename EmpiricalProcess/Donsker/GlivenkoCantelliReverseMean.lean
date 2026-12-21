/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity
import EmpiricalProcess.Symmetrization.SeparableVersions
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.StrongLaw

/-!
# The limit constant in Lemma 2.4.6

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Lemma 2.4.6 (p. 188): for a class `𝓕` with envelope `F`, `P* F < ∞`, versions of the measurable
covers `‖ℙₙ − P‖*_𝓕` adapted to the symmetric σ-fields form a reverse submartingale and
"converge almost surely to a constant". This file identifies the constant: it is
`lim_n E* ‖ℙₙ − P‖_𝓕`, the limit of the outer means on `(𝒳^∞, P^∞)`.

## Setting

`canonEmpiricalSup P 𝓕 n ω = ‖ℙₙ − P‖_𝓕` at the sample `ω : ℕ → 𝒳` (coordinates `ω₀, …, ωₙ₋₁`),
`canonEmpiricalSupCover P 𝓕 n` is its permutation-symmetric measurable cover, and
`outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n) = E* ‖ℙₙ − P‖_𝓕`.

## Main results

* `unifIntegrable_of_ae_norm_le`: a family dominated almost everywhere by a uniformly
  integrable family is uniformly integrable.
* `tendsto_outerLIntegral_canonEmpiricalSup_of_ae_tendsto`: if the covers converge almost
  surely to `c < ∞`, then `E* ‖ℙₙ − P‖_𝓕 → c`.
* `exists_forall_ae_tendsto_and_tendsto_outerLIntegral`: **Lemma 2.4.6, last assertion, with
  the constant identified**, for an integrable envelope.
* `exists_forall_ae_tendsto_and_tendsto_outerLIntegral_of_outerLIntegral_ne_top`: the same
  under the book's hypothesis `P* F < ∞`.

## Proof

The covers are dominated by `Gₙ = n⁻¹ ∑_{i<n} |F(ωᵢ)| + P|F|` almost surely (with a measurable
version of `F`). By the strong law of large numbers in `L₁` (`strong_law_Lp`), `Gₙ → 2 P|F|` in
`L₁`, so `(Gₙ)` is uniformly integrable, hence so are the covers; with their almost sure
convergence (Lemma 2.4.6, last assertion, `exists_ae_tendsto_canonEmpiricalSupCover`), Vitali's
theorem gives convergence in `L₁`, and so convergence of the means. The book does not identify
the constant.

## Deviations from the book

* As in `exists_ae_tendsto_canonEmpiricalSupCover`, the members of `𝓕` need not be measurable.
* In the main form the envelope is `P`-integrable and bounds the members everywhere; the book's
  `P* F < ∞` (envelope possibly non-measurable) is the last theorem.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### Uniform integrability under domination -/

section UnifIntegrable

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- A family dominated almost everywhere (in norm, index by index) by a uniformly integrable
family is uniformly integrable. -/
theorem unifIntegrable_of_ae_norm_le {f g : ι → α → ℝ} (hg : UnifIntegrable g p μ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (h : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ ‖g i x‖) :
    UnifIntegrable f p μ := by
  rw [unifIntegrable_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg ε hε
  exact ⟨δ, hδ, fun i s hs =>
    (eLpNorm_mono_ae (hf i).restrict (ae_restrict_of_ae (h i))).trans (H i s hs)⟩

end UnifIntegrable

/-! ### Convergence in mean of the symmetric covers -/

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Almost sure convergence of the covers gives convergence of the outer means**: for a class
with an integrable envelope `F`, if the symmetric covers `‖ℙₙ − P‖*_𝓕` converge almost surely to
`c < ∞`, then `E* ‖ℙₙ − P‖_𝓕 → c`. The covers are dominated by
`n⁻¹ ∑_{i<n} |F(ωᵢ)| + P|F|`, which converges in `L₁` by the strong law of large numbers; this
gives uniform integrability, and Vitali's theorem applies. -/
theorem tendsto_outerLIntegral_canonEmpiricalSup_of_ae_tendsto {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hlim : ∀ᵐ ω ∂canonLaw P,
      Tendsto (fun n => canonEmpiricalSupCover P 𝓕 n ω) atTop (𝓝 c)) :
    Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 c) := by
  set Fm : 𝒳 → ℝ := hFi.1.aemeasurable.mk F with hFmdef
  have hFm : Measurable Fm := hFi.1.aemeasurable.measurable_mk
  have hFFm : F =ᵐ[P] Fm := hFi.1.aemeasurable.ae_eq_mk
  have hFmi : Integrable Fm P := hFi.congr hFFm
  set a : ℝ := ∫ z, |Fm z| ∂P with hadef
  set G : ℕ → (ℕ → 𝒳) → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Fm (ω i)| + a
    with hGdef
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun n ω => (canonEmpiricalSupCover P 𝓕 n ω).toReal with hYdef
  have hFma : Measurable fun x => |Fm x| := continuous_abs.measurable.comp hFm
  have hXm : ∀ i, Measurable fun ω : ℕ → 𝒳 => |Fm (ω i)| := fun i =>
    hFma.comp (measurable_pi_apply i)
  -- domination of the covers
  have hYG : ∀ n, ∀ᵐ ω ∂canonLaw P, ‖Y n ω‖ ≤ ‖G n ω‖ := by
    intro n
    have hGm : Measurable (G n) :=
      (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ => hXm i)).add measurable_const
    have hle : canonEmpiricalSup P 𝓕 n ≤ᵐ[canonLaw P] fun ω => ENNReal.ofReal (G n ω) := by
      filter_upwards [ae_forall_coord_of_ae hFFm] with ω hω
      refine (canonEmpiricalSup_le_ofReal P hFi hF n ω).trans_eq ?_
      have h1 : ∑ i ∈ Finset.range n, |F (ω i)| = ∑ i ∈ Finset.range n, |Fm (ω i)| :=
        Finset.sum_congr rfl fun i _ => by rw [hω i]
      have h2 : ∫ z, |F z| ∂P = a := integral_congr_ae (hFFm.fun_comp abs)
      rw [h1, h2]
    filter_upwards [(canonEmpiricalSupCover_ae_eq P 𝓕 n).le.trans
      (measurableCover_ae_le (ENNReal.measurable_ofReal.comp hGm) hle)] with ω hω
    have hG0 : 0 ≤ G n ω := by
      have : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg hG0]
    exact ENNReal.toReal_le_of_le_ofReal hG0 hω
  -- the strong law of large numbers in `L₁`
  set X : ℕ → (ℕ → 𝒳) → ℝ := fun i ω => |Fm (ω i)| with hXdef
  have hindep : Pairwise fun i j => IndepFun (X i) (X j) (canonLaw P) := by
    intro i j hij
    exact ((iIndepFun_canonSample P).comp (fun _ x => |Fm x|) fun _ => hFma).indepFun hij
  have hident : ∀ i, IdentDistrib (X i) (X 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hFma
  have hX0 : MemLp (X 0) 1 (canonLaw P) :=
    memLp_one_iff_integrable.2 (integrable_comp_eval_canonLaw P hFmi.abs 0)
  have hslln := strong_law_Lp le_rfl ENNReal.one_ne_top X hX0 hindep hident
  have hmean : ∫ ω, X 0 ω ∂canonLaw P = a :=
    integral_comp_eval_canonLaw P hFmi.abs.aestronglyMeasurable 0
  rw [hmean] at hslln
  have hGconv : Tendsto (fun n => eLpNorm (G n - fun _ => 2 * a) 1 (canonLaw P)) atTop
      (𝓝 0) := by
    refine hslln.congr fun n => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply, smul_eq_mul, hGdef, hXdef]
    ring
  have hGint : ∀ n, Integrable (G n) (canonLaw P) := fun n =>
    ((integrable_finsetSum _ fun i _ => integrable_comp_eval_canonLaw P hFmi.abs i).const_mul
      _).add (integrable_const _)
  have hGui : UnifIntegrable G 1 (canonLaw P) :=
    unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n => memLp_one_iff_integrable.2 (hGint n)) (memLp_const _) hGconv
  have hYui : UnifIntegrable Y 1 (canonLaw P) := unifIntegrable_of_ae_norm_le hGui
    (fun n => (integrable_toReal_canonEmpiricalSupCover hFi hF n).aestronglyMeasurable) hYG
  -- Vitali's theorem
  have hYae : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => Y n ω) atTop (𝓝 c.toReal) := by
    filter_upwards [hlim] with ω hω
    exact (ENNReal.tendsto_toReal hc).comp hω
  have hYL1 := tendsto_Lp_finite_of_tendsto_ae (g := fun _ => c.toReal) le_rfl
    ENNReal.one_ne_top
    (fun n => (integrable_toReal_canonEmpiricalSupCover hFi hF n).aestronglyMeasurable)
    (memLp_const _) hYui hYae
  have hint := tendsto_integral_of_L1' (fun _ => c.toReal)
    (Eventually.of_forall (integrable_toReal_canonEmpiricalSupCover hFi hF)) hYL1
  rw [integral_const, probReal_univ, one_smul] at hint
  have hint' : Tendsto (fun n => (outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)).toReal)
      atTop (𝓝 c.toReal) :=
    hint.congr fun n => integral_toReal_canonEmpiricalSupCover hFi hF n
  refine (ENNReal.tendsto_toReal_iff (fun n => ?_) hc).1 hint'
  rw [← lintegral_canonEmpiricalSupCover]
  exact (lintegral_canonEmpiricalSupCover_lt_top hFi hF n).ne

/-- **Lemma 2.4.6, last assertion, with the constant identified** (van der Vaart and Wellner
2023, p. 188): for any class `𝓕` with an integrable envelope `F`, there is `c < ∞` such that
every sequence `V n` of versions of the measurable covers `‖ℙₙ − P‖*_𝓕` on `(𝒳^∞, P^∞)` converges
almost surely to `c`, and `c = lim_n E* ‖ℙₙ − P‖_𝓕`. The book asserts only that the limit is a
constant. Deviations: the members of `𝓕` need not be measurable; the envelope is `P`-integrable
and bounds the members everywhere (for the book's `P* F < ∞` see
`exists_forall_ae_tendsto_and_tendsto_outerLIntegral_of_outerLIntegral_ne_top`). -/
theorem exists_forall_ae_tendsto_and_tendsto_outerLIntegral {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (∀ V : ℕ → (ℕ → 𝒳) → ℝ≥0∞,
      (∀ n, V n =ᵐ[canonLaw P] measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 n)) →
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := exists_ae_tendsto_canonEmpiricalSupCover hFi hF
  refine ⟨c, hc, fun V hV => ?_,
    tendsto_outerLIntegral_canonEmpiricalSup_of_ae_tendsto hFi hF hc hlim⟩
  have hall : ∀ᵐ ω ∂canonLaw P, ∀ n, V n ω = canonEmpiricalSupCover P 𝓕 n ω :=
    ae_all_iff.2 fun n => (hV n).trans (canonEmpiricalSupCover_ae_eq P 𝓕 n).symm
  filter_upwards [hlim, hall] with ω h1 h2
  exact h1.congr fun n => (h2 n).symm

/-- **Lemma 2.4.6, last assertion, with the constant identified, under the book's hypothesis**
(p. 188): for any class `𝓕` (members not necessarily measurable) with an envelope `F` (not
necessarily measurable) such that `P* F < ∞`, there is `c < ∞` such that every sequence of
versions of the measurable covers `‖ℙₙ − P‖*_𝓕` converges almost surely to `c`, and
`E* ‖ℙₙ − P‖_𝓕 → c`. Off the null set `N` where the measurable cover of `F` is infinite, `F` is
dominated by an integrable `E`; setting the members to zero on `N` changes `‖ℙₙ − P‖_𝓕` only on a
null set, and `exists_forall_ae_tendsto_and_tendsto_outerLIntegral` applies to the modified
class. -/
theorem exists_forall_ae_tendsto_and_tendsto_outerLIntegral_of_outerLIntegral_ne_top
    {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (∀ V : ℕ → (ℕ → 𝒳) → ℝ≥0∞,
      (∀ n, V n =ᵐ[canonLaw P] measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 n)) →
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      Tendsto (fun n => outerLIntegral (canonLaw P) (canonEmpiricalSup P 𝓕 n)) atTop (𝓝 c) := by
  obtain ⟨E, -, hEi, -, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  have hE' : ∀ g ∈ (fun f => Nᶜ.indicator f) '' 𝓕, ∀ z, |g z| ≤ Nᶜ.indicator E z := by
    rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact (hF f hf z).trans (hFE z hz)
  obtain ⟨c, hc, hlim, hmean⟩ := exists_forall_ae_tendsto_and_tendsto_outerLIntegral
    (𝓕 := (fun f => Nᶜ.indicator f) '' 𝓕) (hEi.indicator hNm.compl) hE'
  have hST : ∀ n, canonEmpiricalSup P 𝓕 n =ᵐ[canonLaw P]
      canonEmpiricalSup P ((fun f => Nᶜ.indicator f) '' 𝓕) n := by
    intro n
    filter_upwards [ae_forall_coord_of_ae hNc] with ω hω
    unfold canonEmpiricalSup
    rw [iSup_image]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    have hdev : empDev P canonSample n (Nᶜ.indicator f) ω = empDev P canonSample n f ω := by
      unfold empDev
      rw [integral_congr_ae (heq f)]
      congr 2
      exact Finset.sum_congr rfl fun i _ =>
        indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
    rw [hdev]
  refine ⟨c, hc, fun V hV => hlim V fun n => (hV n).trans ?_, ?_⟩
  · exact (measurableCover_mono_ae (hST n).le).antisymm
      (measurableCover_mono_ae (hST n).symm.le)
  · exact hmean.congr fun n => (outerLIntegral_congr_ae (hST n)).symm

/-- **Non-vacuity**: for the half-lines `1_{(−∞, t]}` under any law on `ℝ`, with the envelope
`1`, the covers of `‖ℙₙ − P‖_𝓕` converge almost surely to the limit of their outer means. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (∀ V : ℕ → (ℕ → ℝ) → ℝ≥0∞,
      (∀ n, V n =ᵐ[canonLaw P] measurableCover (canonLaw P)
        (canonEmpiricalSup P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n)) →
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => V n ω) atTop (𝓝 c)) ∧
      Tendsto (fun n => outerLIntegral (canonLaw P)
        (canonEmpiricalSup P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n)) atTop
        (𝓝 c) := by
  refine exists_forall_ae_tendsto_and_tendsto_outerLIntegral (F := fun _ => 1)
    (integrable_const 1) ?_
  rintro _ ⟨t, rfl⟩ z
  by_cases hz : z ∈ Iic t
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

end Canonical

end EmpiricalProcess
