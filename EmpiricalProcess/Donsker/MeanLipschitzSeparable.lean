/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GaussianDominatedConstructions
import EmpiricalProcess.Donsker.MeanLipschitzProcess

/-!
# Example 2.11.14 for separable processes

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.14** (p. 304): if `Z, Z₁, Z₂, …` are
i.i.d. processes indexed by `[0, 1]` with `‖Z‖_∞ ≤ 1` and `E|Z(f) − Z(g)| ≤ K|f − g|`, then
`n^{-1/2} ∑ᵢ (Zᵢ − E Zᵢ)` converges in distribution in `ℓ^∞[0, 1]` to a tight Gaussian process.
As stated this is false (`not_isDonsker_liouvilleShift` in
`EmpiricalProcess.Donsker.MeanLipschitzProcess`): the book's proof takes separability of `Z` from
continuity in probability, which gives only a separable version. Here the example is proved under
the minimal repair: `Z` is separable with some countable separant `D ⊆ [0, 1]`.

## Main declarations

* `exists_chain_majorant`: for a finite set `s ⊆ [a, b]` there is a majorant `V` of
  `|Z(u) − Z(v)|`, `u, v ∈ s`, with `E V ≤ K (b − a)` (the sum of consecutive increments).
* `lintegral_iSup_enorm_sub_le`: `E sup_{u, v ∈ S} |Z(u) − Z(v)| ≤ K (b − a)` for a countable
  `S ⊆ [a, b]` (monotone convergence over finite subsets).
* `isDonsker_of_meanLipschitz_separable`: **Example 2.11.14** with the separability hypothesis.
* `isDonsker_indicator_Iic_separable_example`: non-vacuity, `Z(f) = 1{X ≤ f}` with a rational
  separant (paths that are not continuous).

## Relation to the book

* **Separability is assumed** (`hsep`): there are a countable `D ⊆ [0, 1]` and a null set off
  which every `Z(f)` is a limit of `Z(uₙ)` with `uₙ ∈ D`, `uₙ → f`. The book claims this follows
  from continuity in probability ("with any dense subset of `[0, 1]` as the separant"); that is
  false (see above). `D` need not be dense in the hypothesis, though separability forces it.
* The book's majorant `lim_n ∑_k |Z(a + εk2⁻ⁿ) − Z(a + ε(k − 1)2⁻ⁿ)|` needs the dyadic grid of
  each interval inside the separant. Here the majorant of `|Z(f) − Z(g)|` over an interval `I` is
  `sup_{u, v ∈ D ∩ I} |Z(u) − Z(v)|`, whose mean is bounded by `K |I|` through finite chains, for
  an arbitrary countable separant.
* The bound `‖Z‖ ≤ 1` is generalized to `|Z(f)| ≤ M`. The semimetric is
  `ρ(f, g) = c |f − g|^{1/2}` with `c = 2 (MK + 1)^{1/2}`, which makes the book's "up to a
  constant" exact; `ρ` is Gaussian-dominated through Brownian motion
  (`isGaussianDominatedBy_mul_sqrt_abs_sub`) rather than through its entropy integral. The book
  applies Theorem 2.11.11 with `ρ`; here Corollary 2.11.12 in the form
  `isDonsker_of_gaussianDominated` is applied, with `e_P ≤ ρ` (from
  `E(Z(f) − Z(g))² ≤ 2M E|Z(f) − Z(g)|`) and the constant envelope `M`.
* As in the book's i.i.d. specialization (p. 303) and in
  `EmpiricalProcess.Donsker.MeanLipschitzProcess`, the process is `y ↦ Z(f)(y)` of an observation
  `y ∼ P`, and the conclusion is `IsDonsker P {Z(f) : f ∈ [0, 1]}`.
* Proposition 2.2.21 is the explicit hypothesis `GaussianContinuityMajorizingCriterion`.

## Non-vacuity

`isDonsker_indicator_Iic_separable_example`: under the uniform law on `[0, 1]`, the process
`Z(f)(y) = 1{y ≤ f}` satisfies all hypotheses with `M = K = 1` and the rationals of `[0, 1]` as
separant. (Its Donsker property is also `isDonsker_indicator_Iic_example`; the example shows that
the hypotheses hold for paths that are not continuous.)
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

section Chains

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Finite chains** (the triangle inequality step behind the dyadic sums in the proof of
Example 2.11.14, van der Vaart and Wellner (2023), p. 304): for a finite `s ⊆ [a, b]` on which
`E|Z(u) − Z(v)| ≤ K |u − v|`, there is `V` with `|Z(u) − Z(v)| ≤ V` for all `u, v ∈ s` and
`E V ≤ K (b − a)`. `V` is the sum of the increments between consecutive points of `s`. -/
theorem exists_chain_majorant (Z : ℝ → Ω → ℝ) {a K : ℝ} (hK : 0 ≤ K) (s : Finset ℝ) :
    ∀ b : ℝ, (∀ x ∈ s, a ≤ x ∧ x ≤ b) → (∀ x ∈ s, Measurable (Z x)) →
      (∀ x ∈ s, ∀ y ∈ s, ∫⁻ ω, ‖Z x ω - Z y ω‖ₑ ∂μ ≤ ENNReal.ofReal (K * |x - y|)) →
      ∃ V : Ω → ℝ≥0∞, (∀ ω, ∀ x ∈ s, ∀ y ∈ s, ‖Z x ω - Z y ω‖ₑ ≤ V ω) ∧
        ∫⁻ ω, V ω ∂μ ≤ ENNReal.ofReal (K * (b - a)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    intro b _ _ _
    exact ⟨0, fun ω x hx => absurd hx (Finset.notMem_empty x), by simp⟩
  | insert x s hlt ih =>
    intro b hab hm hinc
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, fun ω u hu v hv => ?_, by simp⟩
      rw [insert_empty_eq, Finset.mem_singleton] at hu hv
      simp [hu, hv]
    set m := s.max' hne with hmdef
    have hms : m ∈ s := s.max'_mem hne
    obtain ⟨V, hV, hVi⟩ := ih m
      (fun u hu => ⟨(hab u (Finset.mem_insert_of_mem hu)).1, s.le_max' u hu⟩)
      (fun u hu => hm u (Finset.mem_insert_of_mem hu))
      (fun u hu v hv => hinc u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    refine ⟨fun ω => V ω + ‖Z x ω - Z m ω‖ₑ, fun ω u hu v hv => ?_, ?_⟩
    · have key : ∀ v ∈ s, ‖Z x ω - Z v ω‖ₑ ≤ V ω + ‖Z x ω - Z m ω‖ₑ := fun v hv => by
        calc ‖Z x ω - Z v ω‖ₑ = ‖(Z x ω - Z m ω) + (Z m ω - Z v ω)‖ₑ := by ring_nf
          _ ≤ ‖Z x ω - Z m ω‖ₑ + ‖Z m ω - Z v ω‖ₑ := eNorm_add_le _ _
          _ ≤ ‖Z x ω - Z m ω‖ₑ + V ω := add_le_add le_rfl (hV ω m hms v hv)
          _ = V ω + ‖Z x ω - Z m ω‖ₑ := add_comm _ _
      rcases Finset.mem_insert.1 hu with hux | hus <;>
        rcases Finset.mem_insert.1 hv with hvx | hvs
      · simp [hux, hvx]
      · rw [hux]; exact key v hvs
      · rw [hvx, enorm_sub_rev]; exact key u hus
      · exact (hV ω u hus v hvs).trans le_self_add
    · have hxm : m < x := hlt m hms
      have ham : a ≤ m := (hab m (Finset.mem_insert_of_mem hms)).1
      have hxb : x ≤ b := (hab x (Finset.mem_insert_self _ _)).2
      have hme : Measurable fun ω => ‖Z x ω - Z m ω‖ₑ :=
        ((hm x (Finset.mem_insert_self _ _)).sub (hm m (Finset.mem_insert_of_mem hms))).eNorm
      show ∫⁻ ω, (V ω + ‖Z x ω - Z m ω‖ₑ) ∂μ ≤ _
      rw [lintegral_add_right _ hme]
      calc ∫⁻ ω, V ω ∂μ + ∫⁻ ω, ‖Z x ω - Z m ω‖ₑ ∂μ
          ≤ ENNReal.ofReal (K * (m - a)) + ENNReal.ofReal (K * |x - m|) :=
            add_le_add hVi (hinc x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hms))
        _ = ENNReal.ofReal (K * (x - a)) := by
            rw [abs_of_pos (sub_pos.2 hxm), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
            ring_nf
        _ ≤ ENNReal.ofReal (K * (b - a)) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The mean of the oscillation over a countable set** (the display
`E sup_{a < f ≤ g < a + ε} |Z(f) − Z(g)| ≤ Kε` in the proof of Example 2.11.14, van der Vaart and
Wellner (2023), p. 304, over the separant): for a countable `S ⊆ [a, b]` on which
`E|Z(u) − Z(v)| ≤ K |u − v|`, `E sup_{u, v ∈ S} |Z(u) − Z(v)| ≤ K (b − a)`. -/
theorem lintegral_iSup_enorm_sub_le (Z : ℝ → Ω → ℝ) {S : Set ℝ} (hS : S.Countable) {a b K : ℝ}
    (hK : 0 ≤ K) (hSab : S ⊆ Icc a b) (hm : ∀ x ∈ S, Measurable (Z x))
    (hinc : ∀ x ∈ S, ∀ y ∈ S, ∫⁻ ω, ‖Z x ω - Z y ω‖ₑ ∂μ ≤ ENNReal.ofReal (K * |x - y|)) :
    ∫⁻ ω, ⨆ (u : S) (v : S), ‖Z u ω - Z v ω‖ₑ ∂μ ≤ ENNReal.ofReal (K * (b - a)) := by
  classical
  have : Countable S := hS.to_subtype
  have hrepr : ∀ ω, (⨆ (u : S) (v : S), ‖Z u ω - Z v ω‖ₑ) =
      ⨆ F : Finset S, ⨆ u ∈ F, ⨆ v ∈ F, ‖Z u ω - Z v ω‖ₑ := by
    intro ω
    refine le_antisymm (iSup₂_le fun u v => ?_) (iSup_le fun F => iSup₂_le fun u _ =>
      iSup₂_le fun v _ => le_iSup₂ (f := fun u v : S => ‖Z u ω - Z v ω‖ₑ) u v)
    exact le_iSup_of_le {u, v} (le_iSup₂_of_le u (by simp) (le_iSup₂_of_le v (by simp) le_rfl))
  simp_rw [hrepr]
  rw [lintegral_iSup_directed_of_measurable]
  · refine iSup_le fun F => ?_
    obtain ⟨V, hV, hVi⟩ := exists_chain_majorant (μ := μ) Z hK
      (F.map (Function.Embedding.subtype _)) b
      (fun x hx => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
        exact hSab u.2)
      (fun x hx => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
        exact hm u u.2)
      (fun x hx y hy => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hy
        exact hinc u u.2 v v.2)
    refine (lintegral_mono fun ω => iSup₂_le fun u hu => iSup₂_le fun v hv => ?_).trans hVi
    exact hV ω u (Finset.mem_map_of_mem _ hu) v (Finset.mem_map_of_mem _ hv)
  · intro F
    exact Measurable.iSup fun u => Measurable.iSup fun _ => Measurable.iSup fun v =>
      Measurable.iSup fun _ => ((hm u u.2).sub (hm v v.2)).eNorm
  · intro F G
    refine ⟨F ∪ G, fun ω => ?_, fun ω => ?_⟩
    · exact iSup₂_le fun u hu => iSup₂_le fun v hv => le_iSup₂_of_le u
        (Finset.mem_union_left _ hu) (le_iSup₂_of_le v (Finset.mem_union_left _ hv) le_rfl)
    · exact iSup₂_le fun u hu => iSup₂_le fun v hv => le_iSup₂_of_le u
        (Finset.mem_union_right _ hu) (le_iSup₂_of_le v (Finset.mem_union_right _ hv) le_rfl)

end Chains

section Separable

/-- A bounded constant envelope has a weak second moment. -/
theorem hasWeakSecondMoment_const {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (M : ℝ) :
    HasWeakSecondMoment P fun _ => M := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.toNNReal M)] with x hx
  have : {z : 𝒳 | (x : ℝ) < M} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (Real.le_coe_toNNReal M).trans (by exact_mod_cast hx)
  rw [this, measure_empty, mul_zero]

/-- **Example 2.11.14 for separable processes** (van der Vaart and Wellner (2023), p. 304, with
the separability that the book's proof uses made a hypothesis). Let `Z(f)(y)`, `f ∈ [0, 1]`, be
a process of an observation `y ∼ P` with `Z(f)` measurable, `|Z(f)| ≤ M`, and
`E|Z(f) − Z(g)| ≤ K |f − g|`. Suppose `Z` is separable: for a countable `D ⊆ [0, 1]`, off a
`P`-null set every `Z(f)(y)` is the limit of `Z(uₙ)(y)` for some `uₙ ∈ D`, `uₙ → f`. Then
`{Z(f) : f ∈ [0, 1]}` is `P`-Donsker: `n^{-1/2} ∑ᵢ (Zᵢ − E Zᵢ)` converges in `ℓ^∞` to a tight
limit.

Without `hsep` the statement is false (`not_isDonsker_liouvilleShift`); the book asserts that
separability follows from continuity in probability. Deviations: `M` in place of `1`; the
majorant over an interval is the supremum over the separant (any countable separant, not only
one containing dyadic grids); `ρ(f, g) = 2 (MK + 1)^{1/2} |f − g|^{1/2}`, Gaussian-dominated
through Brownian motion; Corollary 2.11.12 in the form `isDonsker_of_gaussianDominated` with
Proposition 2.2.21 as the explicit hypothesis `hcrit`. -/
theorem isDonsker_of_meanLipschitz_separable (hcrit : GaussianContinuityMajorizingCriterion)
    {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] (Z : ℝ → 𝒳 → ℝ)
    (hZm : ∀ f ∈ Icc (0 : ℝ) 1, Measurable (Z f)) {M : ℝ}
    (hZb : ∀ f ∈ Icc (0 : ℝ) 1, ∀ y, |Z f y| ≤ M) {K : ℝ}
    (hK : ∀ f ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (0 : ℝ) 1, ∫ y, |Z f y - Z g y| ∂P ≤ K * |f - g|)
    {D : Set ℝ} (hD : D.Countable) (hDI : D ⊆ Icc 0 1)
    (hsep : ∀ᵐ y ∂P, ∀ f ∈ Icc (0 : ℝ) 1, ∃ u : ℕ → ℝ, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun n => Z (u n) y) atTop (𝓝 (Z f y))) :
    IsDonsker P (range fun f : Icc (0 : ℝ) 1 => Z f) := by
  classical
  set 𝓕 := range fun f : Icc (0 : ℝ) 1 => Z f with h𝓕
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨y₀, -⟩ := nonempty_of_measure_ne_zero (μ := P) (s := univ) (by simp)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hZb 0 hI0 y₀)
  have hZ2 : ∀ f ∈ Icc (0 : ℝ) 1, MemLp (Z f) 2 P := fun f hf =>
    MemLp.of_bound (hZm f hf).aestronglyMeasurable M
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hZb f hf y)
  have hint : ∀ f ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (0 : ℝ) 1,
      Integrable (fun y => Z f y - Z g y) P := fun f hf g hg =>
    ((hZ2 f hf).sub (hZ2 g hg)).integrable one_le_two
  have hK0 : 0 ≤ K := by
    have h := hK 0 hI0 1 hI1
    have h0 : 0 ≤ ∫ y, |Z 0 y - Z 1 y| ∂P := integral_nonneg fun y => abs_nonneg _
    norm_num at h
    linarith
  have hlin : ∀ f ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (0 : ℝ) 1,
      ∫⁻ y, ‖Z f y - Z g y‖ₑ ∂P ≤ ENNReal.ofReal (K * |f - g|) := fun f hf g hg => by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint f hf g hg)]
    simp only [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hK f hf g hg)
  -- the semimetric `ρ(f, g) = c |f − g|^{1/2}`
  set c : ℝ := 2 * √(M * K + 1) with hcdef
  have hMK : 0 < M * K + 1 := by positivity
  have hc : 0 < c := by positivity
  have hc2 : c ^ 2 = 4 * (M * K + 1) := by
    rw [hcdef, mul_pow, Real.sq_sqrt hMK.le]; ring
  let idx : 𝓕 → ℝ := fun g => (g.2.choose : ℝ)
  have hidxI : ∀ g, idx g ∈ Icc (0 : ℝ) 1 := fun g => g.2.choose.2
  have hidx : ∀ g : 𝓕, Z (idx g) = g := fun g => g.2.choose_spec
  set ρ : 𝓕 → 𝓕 → ℝ := fun g h => c * √|idx g - idx h| with hρdef
  have hρ : IsGaussianDominatedBy ρ := isGaussianDominatedBy_mul_sqrt_abs_sub idx (R := 1)
    (fun g => abs_le.2 ⟨by linarith [(hidxI g).1], (hidxI g).2⟩) hc
  have hFm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨f, rfl⟩; exact hZm f f.2
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := by
    rintro _ ⟨f, rfl⟩; exact hZ2 f f.2
  -- `e_P ≤ ρ`
  have hhe : ∀ g h : 𝓕, (eLpNorm ((g : 𝒳 → ℝ) - (h : 𝒳 → ℝ)) 2 P).toReal ≤ ρ g h := by
    intro g h
    have hg := hidxI g
    have hh := hidxI h
    rw [← hidx g, ← hidx h, eLpNorm_two_toReal_eq_sqrt ((hZ2 _ hg).sub (hZ2 _ hh)), hρdef]
    simp only
    rw [show c * √|idx g - idx h| = √(c ^ 2 * |idx g - idx h|) by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]]
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ y, (Z (idx g) - Z (idx h)) y ^ 2 ≤ 2 * M * |Z (idx g) y - Z (idx h) y| := by
      intro y
      have h1 : |Z (idx g) y - Z (idx h) y| ≤ 2 * M := by
        have := abs_sub (Z (idx g) y) (Z (idx h) y)
        linarith [hZb _ hg y, hZb _ hh y]
      rw [Pi.sub_apply, ← sq_abs]
      nlinarith [abs_nonneg (Z (idx g) y - Z (idx h) y)]
    calc ∫ y, (Z (idx g) - Z (idx h)) y ^ 2 ∂P
        ≤ ∫ y, 2 * M * |Z (idx g) y - Z (idx h) y| ∂P :=
          integral_mono (((hZ2 _ hg).sub (hZ2 _ hh)).integrable_sq)
            ((hint _ hg _ hh).abs.const_mul _) hpt
      _ = 2 * M * ∫ y, |Z (idx g) y - Z (idx h) y| ∂P := integral_const_mul _ _
      _ ≤ 2 * M * (K * |idx g - idx h|) :=
          mul_le_mul_of_nonneg_left (hK _ hg _ hh) (by positivity)
      _ ≤ c ^ 2 * |idx g - idx h| := by
          rw [hc2]; nlinarith [abs_nonneg (idx g - idx h), mul_nonneg hM0 hK0]
  refine isDonsker_of_gaussianDominated hcrit hFm hf2 measurable_const
    (by rintro _ ⟨f, rfl⟩ z; exact hZb f f.2 z) (hasWeakSecondMoment_const P M) (hρ.mono hhe)
    ρ hρ fun t r ε hr hrε => ?_
  -- the interval of indices of the ball
  set a : ℝ := idx t - r ^ 2 / c ^ 2 with ha
  set b : ℝ := idx t + r ^ 2 / c ^ 2 with hb
  have hball : ∀ g : 𝓕, ρ g t < r → idx g ∈ Ioo a b := by
    intro g hg
    simp only [hρdef] at hg
    have h1 : √|idx g - idx t| < r / c := by rw [lt_div_iff₀ hc]; linarith
    have h2 : |idx g - idx t| < (r / c) ^ 2 := by
      rwa [Real.sqrt_lt' (by positivity)] at h1
    rw [div_pow] at h2
    have := abs_lt.1 h2
    exact ⟨by linarith, by linarith⟩
  set S := D ∩ Ioo a b with hS
  have hSD : S ⊆ D := inter_subset_left
  set W : 𝒳 → ℝ≥0∞ := fun y => ⨆ (u : S) (v : S), ‖Z u y - Z v y‖ₑ with hWdef
  have : Countable S := (hD.mono hSD).to_subtype
  have hWm : Measurable W := Measurable.iSup fun u => Measurable.iSup fun v =>
    ((hZm u (hDI (hSD u.2))).sub (hZm v (hDI (hSD v.2)))).eNorm
  have hW2 : ∀ y, W y ≤ ENNReal.ofReal (2 * M) := fun y => iSup₂_le fun u v => by
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_sub (Z u y) (Z v y)
    linarith [hZb u (hDI (hSD u.2)) y, hZb v (hDI (hSD v.2)) y]
  have hWt : ∀ y, W y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW2 y)
  have hWi : ∫⁻ y, W y ∂P ≤ ENNReal.ofReal (K * (b - a)) :=
    lintegral_iSup_enorm_sub_le Z (hD.mono hSD) hK0 (fun x hx => Ioo_subset_Icc_self hx.2)
      (fun x hx => hZm x (hDI (hSD hx))) fun x hx y hy => hlin x (hDI (hSD hx)) y (hDI (hSD hy))
  -- the exceptional null set
  set N := toMeasurable P {y | ¬ ∀ f ∈ Icc (0 : ℝ) 1, ∃ u : ℕ → ℝ, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (𝓝 f) ∧ Tendsto (fun n => Z (u n) y) atTop (𝓝 (Z f y))} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hsep
  set Dm : 𝒳 → ℝ := fun y => if y ∈ N then 2 * M else (W y).toReal with hDm
  have hDm0 : ∀ y, 0 ≤ Dm y := fun y => by
    simp only [hDm]; split_ifs
    · positivity
    · exact ENNReal.toReal_nonneg
  have hDmM : ∀ y, Dm y ≤ 2 * M := fun y => by
    simp only [hDm]; split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hW2 y)
  have hDmm : Measurable Dm :=
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const hWm.ennreal_toReal
  refine ⟨Dm, hDmm, fun y g h hg hh => ?_, fun x hx => ?_⟩
  · have hgI := hidxI g
    have hhI := hidxI h
    rw [← hidx g, ← hidx h]
    by_cases hyN : y ∈ N
    · simp only [hDm, hyN, ite_true]
      have := abs_sub (Z (idx g) y) (Z (idx h) y)
      linarith [hZb _ hgI y, hZb _ hhI y]
    · simp only [hDm, hyN, ite_false]
      have hy : ∀ f ∈ Icc (0 : ℝ) 1, ∃ u : ℕ → ℝ, (∀ n, u n ∈ D) ∧
          Tendsto u atTop (𝓝 f) ∧ Tendsto (fun n => Z (u n) y) atTop (𝓝 (Z f y)) := by
        by_contra hc'
        exact hyN (subset_toMeasurable _ _ hc')
      obtain ⟨u, huD, hu, hZu⟩ := hy (idx g) hgI
      obtain ⟨v, hvD, hv, hZv⟩ := hy (idx h) hhI
      have hg' := hball g hg
      have hh' := hball h hh
      have hev : ∀ᶠ n in atTop, u n ∈ Ioo a b ∧ v n ∈ Ioo a b :=
        (hu.eventually (Ioo_mem_nhds hg'.1 hg'.2)).and (hv.eventually (Ioo_mem_nhds hh'.1 hh'.2))
      refine le_of_tendsto ((hZu.sub hZv).abs) (hev.mono fun n hn => ?_)
      have h1 : ‖Z (u n) y - Z (v n) y‖ₑ ≤ W y :=
        le_iSup₂_of_le (f := fun u v : S => ‖Z u y - Z v y‖ₑ) (⟨u n, huD n, hn.1⟩ : S)
          (⟨v n, hvD n, hn.2⟩ : S) le_rfl
      have h2 := ENNReal.toReal_mono (hWt y) h1
      rwa [toReal_enorm, Real.norm_eq_abs] at h2
  · -- Markov's inequality for `Dm²`
    have hae : ∀ᵐ y ∂P, ENNReal.ofReal (Dm y) = W y := by
      have : ∀ᵐ y ∂P, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      filter_upwards [this] with y hy
      simp only [hDm, hy, ite_false]
      exact ENNReal.ofReal_toReal (hWt y)
    have hba : b - a = 2 * (r ^ 2 / c ^ 2) := by rw [ha, hb]; ring
    calc ENNReal.ofReal (x ^ 2) * P {y | x < Dm y}
        ≤ ENNReal.ofReal (x ^ 2) *
            P {y | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (Dm y ^ 2)} := by
          refine mul_le_mul_right (measure_mono fun y hy => ?_) _
          simp only [mem_ofPred_eq] at hy ⊢
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ ∫⁻ y, ENNReal.ofReal (Dm y ^ 2) ∂P :=
          mul_meas_ge_le_lintegral₀ (hDmm.pow_const 2).ennreal_ofReal.aemeasurable _
      _ ≤ ∫⁻ y, ENNReal.ofReal (2 * M) * ENNReal.ofReal (Dm y) ∂P := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hDm0 y, hDmM y])
      _ = ENNReal.ofReal (2 * M) * ∫⁻ y, ENNReal.ofReal (Dm y) ∂P :=
          lintegral_const_mul _ hDmm.ennreal_ofReal
      _ = ENNReal.ofReal (2 * M) * ∫⁻ y, W y ∂P := by rw [lintegral_congr_ae hae]
      _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (K * (b - a)) := mul_le_mul_right hWi _
      _ ≤ ENNReal.ofReal (ε ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hba, hc2]
          have hk : 2 * M * (K * (2 * (r ^ 2 / (4 * (M * K + 1))))) =
              M * K * r ^ 2 / (M * K + 1) := by
            field_simp; ring
          rw [hk, div_le_iff₀ hMK]
          have hr2 : r ^ 2 < ε ^ 2 := pow_lt_pow_left₀ hrε hr.le two_ne_zero
          nlinarith [mul_nonneg (mul_nonneg hM0 hK0) (sq_nonneg r),
            mul_le_mul_of_nonneg_right hr2.le hMK.le]

end Separable

section Example

/-- `E|1{X ≤ f} − 1{X ≤ g}| ≤ |f − g|` for `X` uniform on `[0, 1]`. -/
theorem integral_abs_indicator_Iic_sub_le (f g : ℝ) :
    ∫ y, |(Iic f).indicator (1 : ℝ → ℝ) y - (Iic g).indicator 1 y|
      ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ |f - g| := by
  wlog hfg : f ≤ g generalizing f g
  · rw [abs_sub_comm f g]
    simp_rw [abs_sub_comm ((Iic f).indicator (1 : ℝ → ℝ) _)]
    exact this g f (le_of_not_ge hfg)
  have hpt : (fun y => |(Iic f).indicator (1 : ℝ → ℝ) y - (Iic g).indicator 1 y|) =
      (Ioc f g).indicator 1 := by
    funext y
    by_cases h1 : y ≤ f
    · rw [indicator_of_mem (show y ∈ Iic f from h1),
        indicator_of_mem (show y ∈ Iic g from h1.trans hfg),
        indicator_of_notMem (show y ∉ Ioc f g from fun h => not_lt.2 h1 h.1)]
      simp
    · by_cases h2 : y ≤ g
      · rw [indicator_of_notMem (show y ∉ Iic f from h1),
          indicator_of_mem (show y ∈ Iic g from h2),
          indicator_of_mem (show y ∈ Ioc f g from ⟨not_le.1 h1, h2⟩)]
        simp
      · rw [indicator_of_notMem (show y ∉ Iic f from h1),
          indicator_of_notMem (show y ∉ Iic g from h2),
          indicator_of_notMem (show y ∉ Ioc f g from fun h => h2 h.2)]
        simp
  rw [hpt, integral_indicator_one measurableSet_Ioc, abs_of_nonpos (sub_nonpos.2 hfg), neg_sub,
    measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hfg) ?_
  calc (volume.restrict (Icc (0 : ℝ) 1)) (Ioc f g) ≤ volume (Ioc f g) :=
        Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (g - f) := Real.volume_Ioc

/-- **Non-vacuity of Example 2.11.14 for separable processes**
(`isDonsker_of_meanLipschitz_separable`): under the uniform law on `[0, 1]`, the process
`Z(f)(y) = 1{y ≤ f}` has `|Z| ≤ 1`, `E|Z(f) − Z(g)| ≤ |f − g|`, and is separable with the
rationals of `[0, 1]` as separant (approximation from the right), although its paths are not
continuous. So all hypotheses hold, and the class `{1_{(−∞, f]} : f ∈ [0, 1]}` is Donsker (as also
shown by `isDonsker_indicator_Iic_example`). Proposition 2.2.21 is taken as a hypothesis, as in
the theorem. -/
theorem isDonsker_indicator_Iic_separable_example
    (hcrit : GaussianContinuityMajorizingCriterion) :
    ∃ (_ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))),
      IsDonsker (volume.restrict (Icc (0 : ℝ) 1))
        (range fun f : Icc (0 : ℝ) 1 => fun y : ℝ => (Iic (f : ℝ)).indicator 1 y) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set D : Set ℝ := Icc 0 1 ∩ range ((↑) : ℚ → ℝ) with hDdef
  have hD : D.Countable := (countable_range _).mono inter_subset_right
  -- rational approximation from the right
  have happrox : ∀ f ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ∃ x ∈ D, f ≤ x ∧ x < f + 1 / ((n : ℝ) + 1) := by
    intro f hf n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    rcases eq_or_lt_of_le hf.2 with h1 | h1
    · exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, 1, by simp⟩, h1.le, by rw [h1]; linarith⟩
    · obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn (lt_min (show f < f + 1 / ((n : ℝ) + 1) by linarith) h1)
      exact ⟨q, ⟨⟨hf.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩, q, rfl⟩, hq1.le,
        hq2.trans_le (min_le_left _ _)⟩
  refine ⟨hprob, isDonsker_of_meanLipschitz_separable hcrit
    (Z := fun f y => (Iic f).indicator 1 y) (fun f _ => measurable_one.indicator measurableSet_Iic)
    (M := 1) (fun f _ y => ?_) (K := 1) (fun f _ g _ => ?_) hD inter_subset_left
    (ae_of_all _ fun y f hf => ?_)⟩
  · by_cases h : y ∈ Iic f <;> simp [h]
  · rw [one_mul]
    exact integral_abs_indicator_Iic_sub_le f g
  · choose u huD hu1 hu2 using happrox f hf
    have hu : Tendsto u atTop (𝓝 f) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add f
      rw [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hu1
        fun n => (hu2 n).le
    refine ⟨u, huD, hu, ?_⟩
    by_cases hy : y ≤ f
    · have h : ∀ n, (Iic (u n)).indicator (1 : ℝ → ℝ) y = (Iic f).indicator 1 y := fun n => by
        rw [indicator_of_mem (show y ∈ Iic (u n) from hy.trans (hu1 n)),
          indicator_of_mem (show y ∈ Iic f from hy)]
      simp only [h]
      exact tendsto_const_nhds
    · have hev : ∀ᶠ n in atTop, u n < y := hu.eventually (gt_mem_nhds (not_le.1 hy))
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp only
      rw [indicator_of_notMem (show y ∉ Iic f from hy),
        indicator_of_notMem (show y ∉ Iic (u n) from not_le.2 hn)]

end Example

end EmpiricalProcess
