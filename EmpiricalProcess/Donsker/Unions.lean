/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCLT
import EmpiricalProcess.Statistics.TwoSample

/-!
# Finite unions of Donsker classes

van der Vaart and Wellner (2023), §2.10 (Theorem 2.10.1 (ii), p. 281; Example 2.10.9, p. 284)
and §3.9 (Theorem 3.9.1, pp. 513–514).

## Main results

* `IsDonskerL2.union`, `isDonskerL2_biUnion`: a union of two, or of finitely many (indexed by a
  `Finset`), `IsDonskerL2` classes is `IsDonskerL2`. The book obtains finite unions from sums
  (the remark after Example 2.10.9, p. 284: `𝓕 ∪ 𝓖 ⊂ (𝓕 ∪ {0}) + (𝓖 ∪ {0})`, under
  `‖P‖_{𝓕∪𝓖} < ∞`), through Theorem 2.10.8; the library proves the `L₂(P)` form directly by
  Chebyshev's inequality on finitely many witness pairs, with no measurability or envelope
  (`‖P‖_{𝓕∪𝓖} < ∞` is automatic for `IsDonskerL2` classes, by `L₂(P)` total boundedness).
  `isDonskerL2_empty`, `isDonskerL2_of_finite` (finite classes of `L₂(P)` functions).
* `IsPointwiseMeasurable.union`, `isPointwiseMeasurable_biUnion`, `isPointwiseMeasurable_empty`:
  the pointwise-measurability counterpart.
* `IsDonsker.of_continuous_map` (the library's general form): if `𝓗` is `P`-Donsker and
  `Φ : ℓ^∞(𝓗) → ℓ^∞(𝓒)` is continuous with `Φ(𝔾ₙ|_𝓗) = 𝔾ₙ|_𝓒` at every sample, then `𝓒` is
  `P`-Donsker. Special cases: `IsDonsker.mono` (**Theorem 2.10.1 (ii)**, p. 281, for the book's
  predicate) and `IsDonsker.linearImage`: classes whose members are `κ(c) + ∑_{j<k} a(c, j) h(c, j)`
  with `h(c, j) ∈ 𝓗` integrable and `|a(c, j)| ≤ M` (bounded linear reindexing, through the
  Lipschitz map `lInfLinComb`). `IsDonsker.add_of_union`, `isDonsker_add_of_isDonskerL2`: the
  sum part of Example 2.10.9 (p. 284), `𝓕 + 𝓖` is `P`-Donsker.
* `isDonsker_centeredProdClass`: if `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` (`indepUnionClass`) is
  `H`-Donsker with integrable members and `‖P‖_𝓕, ‖Q‖_𝓖 < ∞`, then the centered product class
  `{(f − Pf) × (g − Qg)}` is `H`-Donsker, via
  `𝔾ₙ((f − Pf)(g − Qg)) = 𝔾ₙ(f × g) − Qg 𝔾ₙ(f ∘ π₁) − Pf 𝔾ₙ(g ∘ π₂)`. This discharges the extra
  hypothesis of `weakConv_indepProc`.
* `weakConv_indepProc_of_isDonskerL2`, `weakConv_indepProc_of_isDonskerL2_of_envelope`: **the
  library's `L₂(P)` analogue of Theorem 3.9.1** (p. 514): `𝓕 × 𝓖`, `𝓕 ∘ π₁`, `𝓖 ∘ π₂`
  `IsDonskerL2` under `H` (in place of the book's `H`-Donsker), measurable members, and an
  `H`-integrable envelope `E` of the union. (`‖P‖_𝓕, ‖Q‖_𝓖 < ∞` already follow from
  `IsDonskerL2`, by `L₂(P)` total boundedness; the envelope is needed only for the bridge
  `IsDonskerL2.isDonsker`.) The second form derives all pointwise-finiteness conditions from `E`
  (`isPointwiseCenteredBounded_centeredProdClass_of_envelope` and the `liftFst`/`liftSnd`
  versions); `indepUnionClass_envelope` builds `E` from envelopes of `𝓕` and `𝓖`.
  Non-vacuity: `weakConv_indepProc_of_finite` (finite classes of bounded measurable functions,
  any `H`).

## Deviations and conventions (the library's own)

* The unions are proved here for `IsDonskerL2`, not for the book's `IsDonsker` (the direct proof
  for `IsDonsker` needs joint marginal convergence on the union). The converse bridge
  `IsDonsker ⇒ IsDonskerL2` (Theorem 1.5.7, necessity) is `IsDonsker.isDonskerL2` in
  `EmpiricalProcess.Donsker.Characterization`, which also derives `IsDonsker.union`,
  `IsDonsker.add` (under an integrable envelope) and `IsDonsker.isDonskerL2_union`. Theorem 3.9.1
  is stated with `IsDonskerL2` hypotheses; the image results (`IsDonsker.of_continuous_map` and
  its corollaries) are for the book's `IsDonsker`.
* The constants in the proof of `IsDonskerL2.union` (thirds of `x` and `η`, net mesh `ρ/2`,
  `δ = min(ρ/2, (x/3)√(r/(N + 1)))`) are the library's.
* Theorem 3.9.1 assumes `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` nonempty (`𝓕` or `𝓖` nonempty), as
  `IsDonskerL2.isDonsker` requires.

## Not formalized

* Sums in the `L₂(P)` form (`𝓕 + 𝓖` `IsDonskerL2`) are not proved here:
  `‖(f + g) − (f' + g')‖_{P,2}` small does not make the chosen summands close. They follow from
  the necessity part of Theorem 1.5.7 under measurable members and an integrable envelope
  (`IsDonskerL2.add`, `IsDonsker.isDonskerL2_add` in
  `EmpiricalProcess.Donsker.Characterization`); a direct proof needs Theorem 2.10.8. Pairwise
  infima and suprema and general Lipschitz transformations (Theorem 2.10.8, Example 2.10.9)
  are not bounded linear images; they follow from Theorem 2.10.8
  (`EmpiricalProcess.Donsker.LipschitzPointwise`).
  `EmpiricalProcess.Donsker.LipschitzTransform` has
  the assembly step of Theorem 2.10.8 under an equicontinuity hypothesis, the affine case
  (including a second proof of the `IsDonsker` sum result,
  `isDonsker_image2_add_of_isDonskerL2`), and (2.10.7) for these examples; the `L₂(P)` form of
  sums still needs Theorem 2.10.8.
* Finite unions for the book's `IsDonsker` without `L₂(P)` hypotheses (so
  `IsDonsker.add_of_union` assumes `𝓕 ∪ 𝓖` Donsker; `IsDonsker.union` in
  `EmpiricalProcess.Donsker.Characterization` needs measurable `L₂(P)` members and an envelope).
* The Gaussianity of the limit in Theorem 3.9.1 is not formalized here: the limit is identified
  as the image of the limit of `𝔾ₙ` on the centered class. It would follow from the Gaussian
  marginals in `IsDonskerL2.exists_weakConv` on the union, uniqueness of weak limits, and the
  linear image of a Gaussian vector.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-! ### Finite unions in the `L₂(P)` form -/

section Union

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The empty class satisfies `IsDonskerL2`. -/
theorem isDonskerL2_empty : IsDonskerL2 P (∅ : Set (𝒳 → ℝ)) :=
  ⟨fun _ hf => hf.elim, fun _ _ => ⟨∅, by simp, fun _ hf => hf.elim⟩,
    fun _ _ _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => by simp⟩⟩

omit [IsProbabilityMeasure P] in
/-- Two `L₂(P)`-balls of radius `ρ/2` about a common point: their centres are within `ρ`. -/
theorem eLpNorm_sub_lt_of_half {a b c : 𝒳 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hab : eLpNorm (a - b) 2 P < ENNReal.ofReal (ρ / 2))
    (hcb : eLpNorm (c - b) 2 P < ENNReal.ofReal (ρ / 2)) :
    eLpNorm (a - c) 2 P < ENNReal.ofReal ρ := by
  have hsplit : a - c = (a - b) + (b - c) := by abel
  calc eLpNorm (a - c) 2 P ≤ eLpNorm (a - b) 2 P + eLpNorm (b - c) 2 P := by
        rw [hsplit]; exact eLpNorm_add_le one_le_two
    _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := by
        rw [eLpNorm_sub_comm b c]; exact ENNReal.add_lt_add hab hcb
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (half_pos hρ).le (half_pos hρ).le, add_halves]

/-- **A union of two `IsDonskerL2` classes is `IsDonskerL2`** (the `L₂(P)` form of the union
statement in the remark after Example 2.10.9, p. 284; the library's own proof, which uses no
measurability and no envelope).

Nets of `𝓕 ∪ 𝓖` are unions of nets. For the asymptotic equicontinuity, the pairs inside `𝓕` or
inside `𝓖` are controlled by the two moduli. For a cross pair `f ∈ 𝓕`, `g ∈ 𝓖` with
`‖f − g‖_{P,2} < δ`, pick net points `f₀`, `g₀` of mesh `ρ/2`; for each of the finitely many
net pairs `(f₀, g₀)` that admit such a cross pair, fix one *witness* cross pair `(f*, g*)` with
`‖f* − g*‖_{P,2} < δ`. Then `𝔾ₙ(f − g) = 𝔾ₙ(f − f*) + 𝔾ₙ(f* − g*) + 𝔾ₙ(g* − g)`, where the
outer terms are controlled by the moduli of `𝓕` and `𝓖` (`‖f − f*‖, ‖g − g*‖ < ρ`) and the
middle term, over the finitely many witnesses, by Chebyshev's inequality. The radius `δ` is
chosen after the nets, so that the number of witnesses times `δ²/(x/3)²` is small. -/
theorem IsDonskerL2.union {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓕 : IsDonskerL2 P 𝓕)
    (h𝓖 : IsDonskerL2 P 𝓖) : IsDonskerL2 P (𝓕 ∪ 𝓖) := by
  classical
  obtain ⟨h2F, hnetF, haecF⟩ := h𝓕
  obtain ⟨h2G, hnetG, haecG⟩ := h𝓖
  have h2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P := fun f hf => hf.elim (h2F f) (h2G f)
  have hint : ∀ f ∈ 𝓕 ∪ 𝓖, Integrable f P := fun f hf => (h2 f hf).integrable one_le_two
  refine ⟨h2, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨S, hS, hSn⟩ := hnetF ε hε
    obtain ⟨T, hT, hTn⟩ := hnetG ε hε
    refine ⟨S ∪ T, ?_, fun f hf => ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset_union hS hT
    · rcases hf with hf | hf
      · obtain ⟨g, hg, hfg⟩ := hSn f hf
        exact ⟨g, Finset.mem_union_left _ hg, hfg⟩
      · obtain ⟨g, hg, hfg⟩ := hTn f hf
        exact ⟨g, Finset.mem_union_right _ hg, hfg⟩
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  have hx3 : 0 < x / 3 := by positivity
  have hη3 : (0 : ℝ≥0∞) < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨δ₁, hδ₁, hevF⟩ := haecF (x / 3) hx3 (η / 3) hη3
  obtain ⟨δ₂, hδ₂, hevG⟩ := haecG (x / 3) hx3 (η / 3) hη3
  set ρ := min δ₁ δ₂ with hρdef
  have hρ : 0 < ρ := lt_min hδ₁ hδ₂
  obtain ⟨S, -, hSn⟩ := hnetF (ρ / 2) (half_pos hρ)
  obtain ⟨T, -, hTn⟩ := hnetG (ρ / 2) (half_pos hρ)
  obtain ⟨r, -, hrpos, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη3
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hrpos
  set N : ℕ := (S ×ˢ T).card with hNdef
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set δ := min (ρ / 2) (x / 3 * √(r / (N + 1))) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hρ) (mul_pos hx3 (Real.sqrt_pos.2 (div_pos hr0 hN1)))
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  -- the witnesses
  let W : (𝒳 → ℝ) × (𝒳 → ℝ) → Prop := fun p => ∃ q : (𝒳 → ℝ) × (𝒳 → ℝ), q.1 ∈ 𝓕 ∧ q.2 ∈ 𝓖 ∧
    eLpNorm (q.1 - p.1) 2 P < ENNReal.ofReal (ρ / 2) ∧
    eLpNorm (q.2 - p.2) 2 P < ENNReal.ofReal (ρ / 2) ∧ eLpNorm (q.1 - q.2) 2 P < ENNReal.ofReal δ
  let wit : (𝒳 → ℝ) × (𝒳 → ℝ) → (𝒳 → ℝ) × (𝒳 → ℝ) := fun p =>
    if h : W p then h.choose else 0
  have hwit : ∀ p, W p → (wit p).1 ∈ 𝓕 ∧ (wit p).2 ∈ 𝓖 ∧
      eLpNorm ((wit p).1 - p.1) 2 P < ENNReal.ofReal (ρ / 2) ∧
      eLpNorm ((wit p).2 - p.2) 2 P < ENNReal.ofReal (ρ / 2) ∧
      eLpNorm ((wit p).1 - (wit p).2) 2 P < ENNReal.ofReal δ := fun p h => by
    simp only [wit, h, ↓reduceDIte]; exact h.choose_spec
  set U := (S ×ˢ T).filter W with hUdef
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hevF, hevG] with n hnF hnG
  set E₁ := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ₁ ∧
    x / 3 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} with hE₁
  set E₂ := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓖, ∃ g ∈ 𝓖, eLpNorm (f - g) 2 P < ENNReal.ofReal δ₂ ∧
    x / 3 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} with hE₂
  set E₃ := ⋃ p ∈ U, {ω : ℕ → 𝒳 |
    x / 3 ≤ |empProc P ((wit p).1 - (wit p).2) (fun i : Fin n => canonSample i ω)|} with hE₃
  have hE₃le : canonLaw P E₃ ≤ η / 3 := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ p ∈ U, canonLaw P {ω : ℕ → 𝒳 |
        x / 3 ≤ |empProc P ((wit p).1 - (wit p).2) (fun i : Fin n => canonSample i ω)|} ≤
        ENNReal.ofReal (r / (N + 1)) := by
      intro p hp
      obtain ⟨hp1, hp2, -, -, hpδ⟩ := hwit p (Finset.mem_filter.1 hp).2
      have hm := (h2F _ hp1).sub (h2G _ hp2)
      refine (measure_le_abs_empProc_canonSample_le hm hx3 n).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hsq := integral_sq_lt_of_eLpNorm_lt hm hδ hpδ
      rw [div_le_iff₀ (by positivity)]
      calc ∫ z, ((wit p).1 - (wit p).2) z ^ 2 ∂P ≤ δ ^ 2 := hsq.le
        _ ≤ (x / 3 * √(r / (N + 1))) ^ 2 := pow_le_pow_left₀ hδ.le (min_le_right _ _) 2
        _ = r / (N + 1) * (x / 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos hr0 hN1).le]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans ?_ hr.le
    have hcard : (U.card : ℝ) ≤ N := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hN1]
    nlinarith
  -- cross pairs
  have hcross : ∀ ω, ∀ f ∈ 𝓕, ∀ g ∈ 𝓖, eLpNorm (f - g) 2 P < ENNReal.ofReal δ →
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)| → ω ∈ E₁ ∪ E₂ ∪ E₃ := by
    intro ω f hf g hg hfg hlt
    obtain ⟨f₀, hf₀S, hff₀⟩ := hSn f hf
    obtain ⟨g₀, hg₀T, hgg₀⟩ := hTn g hg
    have hW : W (f₀, g₀) := ⟨(f, g), hf, hg, hff₀, hgg₀, hfg⟩
    have hU : (f₀, g₀) ∈ U := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hf₀S, hg₀T⟩, hW⟩
    obtain ⟨hf', hg', hf'f₀, hg'g₀, -⟩ := hwit (f₀, g₀) hW
    set f' := (wit (f₀, g₀)).1
    set g' := (wit (f₀, g₀)).2
    have hff' : eLpNorm (f - f') 2 P < ENNReal.ofReal δ₁ :=
      (eLpNorm_sub_lt_of_half hρ hff₀ hf'f₀).trans_le
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hg'g : eLpNorm (g' - g) 2 P < ENNReal.ofReal δ₂ :=
      (eLpNorm_sub_lt_of_half hρ hg'g₀ hgg₀).trans_le
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hiF : ∀ u ∈ 𝓕, Integrable u P := fun u hu => hint u (Or.inl hu)
    have hiG : ∀ u ∈ 𝓖, Integrable u P := fun u hu => hint u (Or.inr hu)
    set y := fun i : Fin n => canonSample i ω
    have e₀ := empProc_sub (hiF f hf) (hiG g hg) y
    have e₁ := empProc_sub (hiF f hf) (hiF f' hf') y
    have e₂ := empProc_sub (hiF f' hf') (hiG g' hg') y
    have e₃ := empProc_sub (hiG g' hg') (hiG g hg) y
    by_cases h1 : x / 3 < |empProc P (f - f') y|
    · exact Or.inl (Or.inl ⟨f, hf, f', hf', hff', h1⟩)
    by_cases h3 : x / 3 < |empProc P (g' - g) y|
    · exact Or.inl (Or.inr ⟨g', hg', g, hg, hg'g, h3⟩)
    refine Or.inr (mem_iUnion₂.2 ⟨(f₀, g₀), hU, show x / 3 ≤ _ from ?_⟩)
    push Not at h1 h3
    rw [e₀] at hlt
    rw [e₁] at h1
    rw [e₃] at h3
    rw [e₂]
    have := abs_add_le (empProc P f y - empProc P f' y)
      (empProc P f' y - empProc P g' y + (empProc P g' y - empProc P g y))
    have := abs_add_le (empProc P f' y - empProc P g' y) (empProc P g' y - empProc P g y)
    have hsum : empProc P f y - empProc P g y = (empProc P f y - empProc P f' y) +
        ((empProc P f' y - empProc P g' y) + (empProc P g' y - empProc P g y)) := by ring
    rw [hsum] at hlt
    linarith
  have hinc : {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕 ∪ 𝓖, ∃ g ∈ 𝓕 ∪ 𝓖, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    have hδ₁' : eLpNorm (f - g) 2 P < ENNReal.ofReal δ₁ :=
      hfg.trans_le (ENNReal.ofReal_le_ofReal (hδρ.trans (min_le_left _ _)))
    have hδ₂' : eLpNorm (f - g) 2 P < ENNReal.ofReal δ₂ :=
      hfg.trans_le (ENNReal.ofReal_le_ofReal (hδρ.trans (min_le_right _ _)))
    have hx' : x / 3 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)| := by
      linarith
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl (Or.inl ⟨f, hf, g, hg, hδ₁', hx'⟩)
    · exact hcross ω f hf g hg hfg hlt
    · rw [empProc_sub (hint f (Or.inr hf)) (hint g (Or.inl hg)), abs_sub_comm,
        ← empProc_sub (hint g (Or.inl hg)) (hint f (Or.inr hf))] at hlt
      rw [eLpNorm_sub_comm] at hfg
      exact hcross ω g hg f hf hfg hlt
    · exact Or.inl (Or.inr ⟨f, hf, g, hg, hδ₂', hx'⟩)
  refine (measure_mono hinc).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) hE₃le).trans ?_
  calc canonLaw P E₁ + canonLaw P E₂ + η / 3 ≤ η / 3 + η / 3 + η / 3 :=
        add_le_add (add_le_add hnF hnG) le_rfl
    _ = η := ENNReal.add_thirds η

/-- **Finite unions of `IsDonskerL2` classes are `IsDonskerL2`** (the `L₂(P)` form of the union
statement after Example 2.10.9, p. 284), for any finite index set. -/
theorem isDonskerL2_biUnion {ι : Type*} (s : Finset ι) {𝓕 : ι → Set (𝒳 → ℝ)}
    (h : ∀ i ∈ s, IsDonskerL2 P (𝓕 i)) : IsDonskerL2 P (⋃ i ∈ s, 𝓕 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isDonskerL2_empty (P := P))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Union

section UnionFinite

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- A finite class of `L₂(P)` functions satisfies `IsDonskerL2`. -/
theorem isDonskerL2_of_finite {𝓕 : Set (𝒳 → ℝ)} (hfin : 𝓕.Finite)
    (h2 : ∀ f ∈ 𝓕, MemLp f 2 P) : IsDonskerL2 P 𝓕 := by
  have hset : 𝓕 = ⋃ f ∈ hfin.toFinset, ({f} : Set (𝒳 → ℝ)) := by
    ext f; simp
  rw [hset]
  refine isDonskerL2_biUnion _ fun f hf => ?_
  rw [← insert_empty_eq]
  exact isDonskerL2_empty.adjoin (h2 f ((Set.Finite.mem_toFinset hfin).1 hf))

/-- The empty class is pointwise measurable. -/
theorem isPointwiseMeasurable_empty :
    IsPointwiseMeasurable (∅ : Set (𝒳 → ℝ)) :=
  ⟨fun _ hf => hf.elim, ∅, subset_rfl, countable_empty, fun _ hf => hf.elim⟩

/-- A union of two pointwise measurable classes is pointwise measurable. -/
theorem IsPointwiseMeasurable.union {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓕 : IsPointwiseMeasurable 𝓕) (h𝓖 : IsPointwiseMeasurable 𝓖) :
    IsPointwiseMeasurable (𝓕 ∪ 𝓖) := by
  obtain ⟨hm, 𝓕₀, h𝓕₀, hc, happ⟩ := h𝓕
  obtain ⟨hm', 𝓖₀, h𝓖₀, hc', happ'⟩ := h𝓖
  refine ⟨fun f hf => hf.elim (hm f) (hm' f), 𝓕₀ ∪ 𝓖₀, union_subset_union h𝓕₀ h𝓖₀,
    hc.union hc', fun f hf => ?_⟩
  rcases hf with hf | hf
  · obtain ⟨g, hg, hlim⟩ := happ f hf
    exact ⟨g, fun m => Or.inl (hg m), hlim⟩
  · obtain ⟨g, hg, hlim⟩ := happ' f hf
    exact ⟨g, fun m => Or.inr (hg m), hlim⟩

/-- A finite union of pointwise measurable classes is pointwise measurable. -/
theorem isPointwiseMeasurable_biUnion {ι : Type*} (s : Finset ι)
    {𝓕 : ι → Set (𝒳 → ℝ)} (h : ∀ i ∈ s, IsPointwiseMeasurable (𝓕 i)) :
    IsPointwiseMeasurable (⋃ i ∈ s, 𝓕 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPointwiseMeasurable_empty (𝒳 := 𝒳))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end UnionFinite

/-! ### Continuous and bounded linear reindexing of the empirical process -/

section LinComb

variable {S T : Type*}

/-- `|∑ⱼ a(t, j) z(h(t, j))| ≤ k M ‖z‖` when `|a| ≤ M`. -/
theorem norm_sum_mul_lInf_le {k : ℕ} (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) (z : LInf S) (t : T) :
    ‖∑ j, a t j * z (h t j)‖ ≤ k * (M * ‖z‖) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖a t j * z (h t j)‖ ≤ ∑ _j : Fin k, M * ‖z‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hM t j) (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
          (norm_nonneg _) ((abs_nonneg _).trans (hM t j))
    _ = k * (M * ‖z‖) := by simp

/-- The bounded linear map `ℓ^∞(S) → ℓ^∞(T)`, `z ↦ (t ↦ ∑ⱼ a(t, j) z(h(t, j)))`, for
coefficients bounded by `M` (the library's own construction). -/
noncomputable def lInfLinComb {k : ℕ} (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) (z : LInf S) : LInf T :=
  ⟨fun t => ∑ j, a t j * z (h t j), memℓp_infty_iff.2 ⟨k * (M * ‖z‖), by
    rintro _ ⟨t, rfl⟩
    exact norm_sum_mul_lInf_le a h hM z t⟩⟩

@[simp] theorem lInfLinComb_apply {k : ℕ} (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) (z : LInf S) (t : T) :
    lInfLinComb a h hM z t = ∑ j, a t j * z (h t j) := rfl

/-- `lInfLinComb` is Lipschitz with constant `max(kM, 0)`. -/
theorem continuous_lInfLinComb {k : ℕ} (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) : Continuous (lInfLinComb a h hM) :=
  LipschitzWith.continuous (K := Real.toNNReal (k * M)) (LipschitzWith.of_dist_le_mul
    fun z w => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
      refine lp.norm_le_of_forall_le (mul_nonneg (le_max_right _ _) (norm_nonneg _))
        fun t => ?_
      have heq : (lInfLinComb a h hM z - lInfLinComb a h hM w) t =
          ∑ j, a t j * (z - w) (h t j) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [heq]
      refine (norm_sum_mul_lInf_le a h hM (z - w) t).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end LinComb

section Image

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `𝔾ₙ(κ + ∑ⱼ aⱼ gⱼ) = ∑ⱼ aⱼ 𝔾ₙ gⱼ` for integrable `gⱼ` (constants have `𝔾ₙ κ = 0`). -/
theorem empProc_const_add_sum {k : ℕ} (κ : ℝ) (a : Fin k → ℝ)
    {g : Fin k → 𝒳 → ℝ} (hg : ∀ j, Integrable (g j) P) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun x => κ + ∑ j, a j * g j x) y = ∑ j, a j * empProc P (g j) y := by
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin k)), Integrable (fun x => a j * g j x) P :=
    fun j _ => (hg j).const_mul (a j)
  simp only [empProc]
  rw [integral_add (integrable_const κ) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  calc (√(n : ℝ))⁻¹ * ∑ i, (κ + ∑ j, a j * g j (y i) - (κ + ∑ j, a j * ∫ x, g j x ∂P))
      = (√(n : ℝ))⁻¹ * ∑ i, ∑ j, a j * (g j (y i) - ∫ x, g j x ∂P) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        simp only [mul_sub]
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        ring

/-- **Donsker classes are preserved by continuous reindexings of the empirical process** (the
library's general form of the continuous-mapping step used for §2.10 and §3.9). Let `𝓗` be
`P`-Donsker, and let `Φ : ℓ^∞(𝓗) → ℓ^∞(𝓒)` be continuous with `Φ(𝔾ₙ|_𝓗) = 𝔾ₙ|_𝓒` at every
sample (stated for every `z` agreeing with `𝔾ₙ` on `𝓗`). Then `𝓒` is `P`-Donsker, with limit
the image of the limit for `𝓗`. Pointwise finiteness for `𝓒` follows from that for `𝓗`
through the samples of size `1`. -/
theorem IsDonsker.of_continuous_map {𝓗 𝓒 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓗)
    {Φ : LInf 𝓗 → LInf 𝓒} (hΦ : Continuous Φ)
    (hΦe : ∀ n (y : Fin n → 𝒳) (z : LInf 𝓗), (∀ h : 𝓗, z h = empProc P h y) →
      ∀ c : 𝓒, Φ z c = empProc P c y) :
    IsDonsker P 𝓒 := by
  obtain ⟨hB, ν, hν, htν, hw⟩ := hD
  have hB' : IsPointwiseCenteredBounded P 𝓒 := by
    intro x
    refine ⟨‖Φ (empProcLInfOf P hB (fun _ : Fin 1 => x))‖, ?_⟩
    rintro _ ⟨c, rfl⟩
    have := hΦe 1 (fun _ => x) (empProcLInfOf P hB (fun _ : Fin 1 => x)) (fun h => rfl) c
    have h1 : empProc P (c : 𝒳 → ℝ) (fun _ : Fin 1 => x) =
        (c : 𝒳 → ℝ) x - ∫ z, (c : 𝒳 → ℝ) z ∂P := by
      simp [empProc]
    show |(c : 𝒳 → ℝ) x - ∫ z, (c : 𝒳 → ℝ) z ∂P| ≤ _
    rw [← h1, ← this, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ c
  refine ⟨hB', ν.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hν,
    isTight_map_of_continuous htν hΦ, ?_⟩
  have hw' := hw.map hΦ
  have heq : (fun n (ω : ℕ → 𝒳) => Φ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))) =
      fun n ω => empProcLInfOf P hB' (fun i : Fin n => canonSample i ω) := by
    funext n ω
    ext c
    exact hΦe n _ _ (fun h => rfl) c
  rwa [heq] at hw'

/-- **Theorem 2.10.1 (ii)** (p. 281) for the book's predicate `IsDonsker`: a subclass of a
`P`-Donsker class is `P`-Donsker (restriction `ℓ^∞(𝓕) → ℓ^∞(𝓖)` is continuous). -/
theorem IsDonsker.mono {𝓕 𝓖 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕) (h𝓖 : 𝓖 ⊆ 𝓕) :
    IsDonsker P 𝓖 :=
  hD.of_continuous_map (continuous_lInfPrecomp fun g : 𝓖 => (⟨g, h𝓖 g.2⟩ : 𝓕))
    fun _ _ _ hz _ => hz _

/-- **Bounded linear images of a Donsker class** (the library's own general form; §2.10 and
the proof of Theorem 3.9.1, p. 513). Let `𝓗` be `P`-Donsker and let every member of `𝓒` be
`c = κ(c) + ∑_{j<k} a(c, j) h(c, j)` pointwise, with `h(c, j) ∈ 𝓗` integrable, constants
`κ(c)`, and coefficients `|a(c, j)| ≤ M` bounded uniformly. Then `𝓒` is `P`-Donsker: `𝔾ₙ` on
`𝓒` is the image of `𝔾ₙ` on `𝓗` under the bounded linear map `lInfLinComb`. -/
theorem IsDonsker.linearImage {𝓗 𝓒 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓗) {k : ℕ}
    (a : 𝓒 → Fin k → ℝ) (h : 𝓒 → Fin k → 𝓗) (κ : 𝓒 → ℝ) {M : ℝ} (hM : ∀ c j, |a c j| ≤ M)
    (hint : ∀ c j, Integrable (h c j : 𝒳 → ℝ) P)
    (hrep : ∀ c : 𝓒, ∀ x, (c : 𝒳 → ℝ) x = κ c + ∑ j, a c j * (h c j : 𝒳 → ℝ) x) :
    IsDonsker P 𝓒 := by
  refine hD.of_continuous_map (continuous_lInfLinComb a h hM) fun n y z hz c => ?_
  have hc : (c : 𝒳 → ℝ) = fun x => κ c + ∑ j, a c j * (h c j : 𝒳 → ℝ) x := funext (hrep c)
  rw [hc, empProc_const_add_sum _ _ (hint c)]
  simp [hz]

/-- **Pairwise sums** (the sum part of Example 2.10.9, p. 284, for the book's predicate): if
`𝓕 ∪ 𝓖` is `P`-Donsker with integrable members, then `𝓕 + 𝓖 = {f + g}` is `P`-Donsker. The
book derives this from Theorem 2.10.8 assuming only `𝓕`, `𝓖` Donsker and `‖P‖_{𝓕∪𝓖} < ∞`;
here the Donsker property of the union `𝓕 ∪ 𝓖` is a hypothesis (`IsDonsker.union` in
`EmpiricalProcess.Donsker.Characterization` supplies it for measurable `L₂(P)` members under an
integrable envelope, giving `IsDonsker.add`; `isDonsker_add_of_isDonskerL2` takes the `L₂(P)`
route), and
`𝓕 + 𝓖` is a bounded linear image (`IsDonsker.linearImage`, with a chosen decomposition of each
member). -/
theorem IsDonsker.add_of_union {𝓕 𝓖 : Set (𝒳 → ℝ)} (hU : IsDonsker P (𝓕 ∪ 𝓖))
    (hint : ∀ f ∈ 𝓕 ∪ 𝓖, Integrable f P) : IsDonsker P (image2 (· + ·) 𝓕 𝓖) := by
  classical
  have hpick : ∀ c : image2 (· + ·) 𝓕 𝓖, ∃ p : (𝒳 → ℝ) × (𝒳 → ℝ),
      p.1 ∈ 𝓕 ∧ p.2 ∈ 𝓖 ∧ p.1 + p.2 = c := by
    rintro ⟨_, f, hf, g, hg, rfl⟩
    exact ⟨(f, g), hf, hg, rfl⟩
  choose p hp1 hp2 hpc using hpick
  let h : image2 (· + ·) 𝓕 𝓖 → Fin 2 → (𝓕 ∪ 𝓖 : Set (𝒳 → ℝ)) := fun c =>
    ![⟨(p c).1, Or.inl (hp1 c)⟩, ⟨(p c).2, Or.inr (hp2 c)⟩]
  refine hU.linearImage (fun _ => ![1, 1]) h (fun _ => 0) (M := 1) ?_
    (fun c j => hint _ (h c j).2) ?_
  · intro c j
    fin_cases j <;> simp
  · intro c x
    rw [← hpc c]
    simp [h, Fin.sum_univ_two]

/-- **Pairwise sums of `IsDonskerL2` classes are Donsker** (Example 2.10.9, p. 284, sum part):
for `IsDonskerL2` classes `𝓕`, `𝓖` of measurable functions, at least one nonempty, with an
integrable envelope of `𝓕 ∪ 𝓖`, the class `𝓕 + 𝓖` is `P`-Donsker (the book's predicate).
Deviations from the book: the hypotheses are `IsDonskerL2` (not the book's Donsker property),
measurability of the members and an integrable envelope of `𝓕 ∪ 𝓖` (needed for the bridge
`IsDonskerL2.isDonsker`), in place of `𝓕`, `𝓖` Donsker with `‖P‖_{𝓕∪𝓖} < ∞`. -/
theorem isDonsker_add_of_isDonskerL2 {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty (𝓕 ∪ 𝓖 : Set (𝒳 → ℝ))]
    (h𝓕 : IsDonskerL2 P 𝓕) (h𝓖 : IsDonskerL2 P 𝓖) (hm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonsker P (image2 (· + ·) 𝓕 𝓖) :=
  have hU := h𝓕.union h𝓖
  (hU.isDonsker hm hGi hG).add_of_union fun f hf => (hU.1 f hf).integrable one_le_two

end Image

/-! ### Theorem 3.9.1: the library's `L₂(P)` analogue -/

section Independence

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}

/-- The class `𝓕 × 𝓖 = {f × g : (x, y) ↦ f(x) g(y)}` of §3.9 (p. 513). -/
def tensorClass (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) : Set (𝒳 × 𝒴 → ℝ) :=
  image2 (fun f g z => f z.1 * g z.2) 𝓕 𝓖

/-- The union `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` (classes on `𝒳 × 𝒴`) whose `H`-Donsker property the
proof of Theorem 3.9.1 uses. -/
def indepUnionClass (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) : Set (𝒳 × 𝒴 → ℝ) :=
  tensorClass 𝓕 𝓖 ∪ liftFstClass 𝓕 ∪ liftSndClass 𝓖

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
theorem tensorClass_subset_indepUnionClass : tensorClass 𝓕 𝓖 ⊆ indepUnionClass 𝓕 𝓖 :=
  subset_union_left.trans subset_union_left

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
theorem liftFstClass_subset_indepUnionClass :
    liftFstClass (𝒴 := 𝒴) 𝓕 ⊆ indepUnionClass 𝓕 𝓖 :=
  subset_union_right.trans subset_union_left

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
theorem liftSndClass_subset_indepUnionClass :
    liftSndClass (𝒳 := 𝒳) 𝓖 ⊆ indepUnionClass 𝓕 𝓖 :=
  subset_union_right

/-- **The centered product class is Donsker** (the step of the proof of Theorem 3.9.1, p. 513,
left implicit in the book), under the library's general hypotheses: the union
`𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` is `H`-Donsker with `H`-integrable members, and
`‖P‖_𝓕 = sup_f |∫ f(x) dH| ≤ M_P`, `‖Q‖_𝓖 ≤ M_Q`. Then `{(f − Pf) × (g − Qg)}` is `H`-Donsker:
`(f − Pf)(g − Qg) = PfQg + f × g − Qg · f ∘ π₁ − Pf · g ∘ π₂`, a bounded linear image
(`IsDonsker.linearImage`). No measurability is used. -/
theorem isDonsker_centeredProdClass (hU : IsDonsker H (indepUnionClass 𝓕 𝓖))
    (hint : ∀ u ∈ indepUnionClass 𝓕 𝓖, Integrable u H) {MP MQ : ℝ}
    (hP : ∀ f ∈ 𝓕, |∫ z, f z.1 ∂H| ≤ MP) (hQ : ∀ g ∈ 𝓖, |∫ z, g z.2 ∂H| ≤ MQ) :
    IsDonsker H (centeredProdClass H 𝓕 𝓖) := by
  classical
  have hpick : ∀ c : centeredProdClass H 𝓕 𝓖, ∃ p : (𝒳 → ℝ) × (𝒴 → ℝ),
      p.1 ∈ 𝓕 ∧ p.2 ∈ 𝓖 ∧ centeredProd H p.1 p.2 = c := by
    rintro ⟨_, f, hf, g, hg, rfl⟩
    exact ⟨(f, g), hf, hg, rfl⟩
  choose p hp1 hp2 hpc using hpick
  let A : (𝒳 → ℝ) → ℝ := fun f => ∫ z, f z.1 ∂H
  let B : (𝒴 → ℝ) → ℝ := fun g => ∫ z, g z.2 ∂H
  let h : centeredProdClass H 𝓕 𝓖 → Fin 3 → indepUnionClass 𝓕 𝓖 := fun c =>
    ![⟨fun z => (p c).1 z.1 * (p c).2 z.2,
        tensorClass_subset_indepUnionClass (mem_image2_of_mem (hp1 c) (hp2 c))⟩,
      ⟨fun z => (p c).1 z.1, liftFstClass_subset_indepUnionClass (mem_image_of_mem _ (hp1 c))⟩,
      ⟨fun z => (p c).2 z.2, liftSndClass_subset_indepUnionClass (mem_image_of_mem _ (hp2 c))⟩]
  let a : centeredProdClass H 𝓕 𝓖 → Fin 3 → ℝ := fun c => ![1, -B (p c).2, -A (p c).1]
  refine hU.linearImage a h (fun c => A (p c).1 * B (p c).2) (M := 1 + |MP| + |MQ|) ?_
    (fun c j => hint _ (h c j).2) ?_
  · intro c j
    have h1 := (hP _ (hp1 c)).trans (le_abs_self MP)
    have h2 := (hQ _ (hp2 c)).trans (le_abs_self MQ)
    have h3 := abs_nonneg MP
    have h4 := abs_nonneg MQ
    fin_cases j <;> simp only [a, A, B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, abs_neg, abs_one] <;> linarith
  · intro c z
    rw [← hpc c]
    simp only [h, a, A, B, Fin.sum_univ_three, Matrix.cons_val, centeredProd]
    ring

/-- **The library's `L₂(P)` analogue of Theorem 3.9.1** (p. 514). Let `𝓕`, `𝓖` be classes
of measurable functions, not both empty, such that `𝓕 × 𝓖`, `𝓕 ∘ π₁` and
`𝓖 ∘ π₂` satisfy `IsDonskerL2` under `H` and have a common `H`-integrable envelope `E`. Then
the conclusion of `weakConv_indepProc` holds: `ℤₙ ⇝ ℤ_H(f, g) = 𝔾_H((f − Pf) × (g − Qg))` in
`ℓ^∞(𝓕 × 𝓖)`.

The proof follows the book's: `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` is `IsDonskerL2` (`IsDonskerL2.union`),
hence `H`-Donsker (`IsDonskerL2.isDonsker`), so the centered product class and the lifted classes
are `H`-Donsker (`isDonsker_centeredProdClass`, `IsDonsker.mono`), and `weakConv_indepProc`
applies. Deviations: `IsDonskerL2` (the library's working form) in place of `IsDonsker` for the
three hypotheses. Book-style `IsDonsker` hypotheses can be converted with the necessity bridge
`IsDonsker.isDonskerL2` (`EmpiricalProcess.Donsker.Characterization`, which imports this file)
for measurable `L₂(H)` members with bounded means; that variant is not stated. The book's
`‖P‖_𝓕, ‖Q‖_𝓖 < ∞` already follow from `IsDonskerL2` (`L₂(P)` total boundedness); the
integrable envelope is needed only for the bridge
`IsDonskerL2.isDonsker` (the proof also uses its bound `∫ E dH` on the means). Nonemptiness of
the union is the library's assumption. The limit is identified as an image of the limit of `𝔾ₙ`
on the centered class; its Gaussianity is not formalized here. The pointwise-finiteness
arguments `hBC`, `hBA`, `hBB` are propositions (any proofs);
`weakConv_indepProc_of_isDonskerL2_of_envelope` derives them from `E`
(`isPointwiseCenteredBounded_centeredProdClass_of_envelope` and the `liftFst`/`liftSnd`
versions). -/
theorem weakConv_indepProc_of_isDonskerL2 [Nonempty (indepUnionClass 𝓕 𝓖)]
    (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGm : ∀ g ∈ 𝓖, Measurable g) (hT : IsDonskerL2 H (tensorClass 𝓕 𝓖))
    (hA : IsDonskerL2 H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonskerL2 H (liftSndClass (𝒳 := 𝒳) 𝓖)) {E : 𝒳 × 𝒴 → ℝ} (hEi : Integrable E H)
    (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z)
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) :
    ∃ ν : Measure (LInf (centeredProdClass H 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf (centeredProdClass H 𝓕 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => empProcLInfOf H hBC (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖)) K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω)) atTop
        (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) := by
  have hUL2 : IsDonskerL2 H (indepUnionClass 𝓕 𝓖) := (hT.union hA).union hB
  have hUm : ∀ u ∈ indepUnionClass 𝓕 𝓖, Measurable u := by
    rintro u ((⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact ((hFm f hf).comp measurable_fst).mul ((hGm g hg).comp measurable_snd)
    · exact (hFm f hf).comp measurable_fst
    · exact (hGm g hg).comp measurable_snd
  have hU := hUL2.isDonsker hUm hEi hE
  have hint : ∀ u ∈ indepUnionClass 𝓕 𝓖, Integrable u H :=
    fun u hu => (hUL2.1 u hu).integrable one_le_two
  have hmean : ∀ u ∈ indepUnionClass 𝓕 𝓖, |∫ z, u z ∂H| ≤ ∫ z, E z ∂H := fun u hu => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hEi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hE u hu z)
  have hC := isDonsker_centeredProdClass hU hint
    (fun f hf => hmean _ (liftFstClass_subset_indepUnionClass (mem_image_of_mem _ hf)))
    (fun g hg => hmean _ (liftSndClass_subset_indepUnionClass (mem_image_of_mem _ hg)))
  exact weakConv_indepProc hC (hU.mono liftFstClass_subset_indepUnionClass)
    (hU.mono liftSndClass_subset_indepUnionClass) hBC hBA hBB

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [IsProbabilityMeasure H] in
/-- An envelope of `indepUnionClass` from envelopes `F` of `𝓕` and `G` of `𝓖`:
`|F(x)| + |G(y)| + |F(x) G(y)|`. -/
theorem indepUnionClass_envelope {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hG : ∀ g ∈ 𝓖, ∀ y, |g y| ≤ G y) :
    ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z : 𝒳 × 𝒴, |u z| ≤ |F z.1| + |G z.2| + |F z.1 * G z.2| := by
  rintro u ((⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨g, hg, rfl⟩) z
  · have h1 := hF f hf z.1
    have h2 := hG g hg z.2
    have : |f z.1 * g z.2| ≤ |F z.1 * G z.2| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _)) (abs_nonneg _)
        (abs_nonneg _)
    linarith [abs_nonneg (F z.1), abs_nonneg (G z.2)]
  · linarith [hF f hf z.1, le_abs_self (F z.1), abs_nonneg (G z.2), abs_nonneg (F z.1 * G z.2)]
  · linarith [hG g hg z.2, le_abs_self (G z.2), abs_nonneg (F z.1), abs_nonneg (F z.1 * G z.2)]

omit [IsProbabilityMeasure H] in
/-- Pointwise finiteness of `𝓕 ∘ π₁` from an `H`-integrable envelope of `indepUnionClass`. -/
theorem isPointwiseCenteredBounded_liftFstClass_of_envelope {E : 𝒳 × 𝒴 → ℝ}
    (hEi : Integrable E H) (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z) :
    IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕) :=
  isPointwiseCenteredBounded_of_envelope hEi fun u hu =>
    hE u (liftFstClass_subset_indepUnionClass hu)

omit [IsProbabilityMeasure H] in
/-- Pointwise finiteness of `𝓖 ∘ π₂` from an `H`-integrable envelope of `indepUnionClass`. -/
theorem isPointwiseCenteredBounded_liftSndClass_of_envelope {E : 𝒳 × 𝒴 → ℝ}
    (hEi : Integrable E H) (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z) :
    IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖) :=
  isPointwiseCenteredBounded_of_envelope hEi fun u hu =>
    hE u (liftSndClass_subset_indepUnionClass hu)

/-- Pointwise finiteness of the centered product class from an `H`-integrable envelope `E` of
`indepUnionClass`: with `m = ∫ E dH` (so `|Pf|, |Qg| ≤ m`),
`|(f − Pf)(g − Qg)| ≤ |fg| + |Qg||f| + |Pf||g| + |Pf||Qg| ≤ E + 2mE + m²`, an integrable
envelope of the centered class. -/
theorem isPointwiseCenteredBounded_centeredProdClass_of_envelope {E : 𝒳 × 𝒴 → ℝ}
    (hEi : Integrable E H) (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z) :
    IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖) := by
  set m := ∫ z, E z ∂H with hmdef
  have hmean : ∀ u ∈ indepUnionClass 𝓕 𝓖, |∫ z, u z ∂H| ≤ m := fun u hu => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hEi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hE u hu z)
  refine isPointwiseCenteredBounded_of_envelope (G := fun z => E z + 2 * m * E z + m ^ 2)
    ((hEi.add (hEi.const_mul (2 * m))).add (integrable_const _)) ?_
  rintro _ ⟨f, hf, g, hg, rfl⟩ z
  have hf' := liftFstClass_subset_indepUnionClass (𝓖 := 𝓖) (mem_image_of_mem _ hf)
  have hg' := liftSndClass_subset_indepUnionClass (𝓕 := 𝓕) (mem_image_of_mem _ hg)
  have hA : |∫ w, f w.1 ∂H| ≤ m := hmean _ hf'
  have hB : |∫ w, g w.2 ∂H| ≤ m := hmean _ hg'
  have hfz : |f z.1| ≤ E z := hE _ hf' z
  have hgz : |g z.2| ≤ E z := hE _ hg' z
  have hfg : |f z.1 * g z.2| ≤ E z :=
    hE _ (tensorClass_subset_indepUnionClass (mem_image2_of_mem hf hg)) z
  set A := ∫ w, f w.1 ∂H
  set B := ∫ w, g w.2 ∂H
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hA
  have h1 : |B * f z.1| ≤ m * E z := by
    rw [abs_mul]; exact mul_le_mul hB hfz (abs_nonneg _) hm0
  have h2 : |A * g z.2| ≤ m * E z := by
    rw [abs_mul]; exact mul_le_mul hA hgz (abs_nonneg _) hm0
  have h3 : |A * B| ≤ m * m := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) hm0
  have e : centeredProd H f g z = f z.1 * g z.2 - B * f z.1 - A * g z.2 + A * B := by
    simp only [centeredProd, A, B]; ring
  show |centeredProd H f g z| ≤ E z + 2 * m * E z + m ^ 2
  rw [e, abs_le]
  obtain ⟨a1, a2⟩ := abs_le.1 hfg
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  obtain ⟨c1, c2⟩ := abs_le.1 h2
  obtain ⟨d1, d2⟩ := abs_le.1 h3
  have hsq : m ^ 2 = m * m := sq m
  constructor <;> linarith

/-- **The library's `L₂(P)` analogue of Theorem 3.9.1** (p. 514), with all pointwise-finiteness
conditions derived from the envelope: the conclusion of `weakConv_indepProc_of_isDonskerL2`
for the proofs `isPointwiseCenteredBounded_centeredProdClass_of_envelope`,
`isPointwiseCenteredBounded_liftFstClass_of_envelope` and
`isPointwiseCenteredBounded_liftSndClass_of_envelope`. -/
theorem weakConv_indepProc_of_isDonskerL2_of_envelope [Nonempty (indepUnionClass 𝓕 𝓖)]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hT : IsDonskerL2 H (tensorClass 𝓕 𝓖)) (hA : IsDonskerL2 H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonskerL2 H (liftSndClass (𝒳 := 𝒳) 𝓖)) {E : 𝒳 × 𝒴 → ℝ} (hEi : Integrable E H)
    (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z) :
    ∃ ν : Measure (LInf (centeredProdClass H 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf (centeredProdClass H 𝓕 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => empProcLInfOf H
          (isPointwiseCenteredBounded_centeredProdClass_of_envelope hEi hE)
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖)) K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => indepProc (isPointwiseCenteredBounded_centeredProdClass_of_envelope hEi hE)
          (isPointwiseCenteredBounded_liftFstClass_of_envelope hEi hE)
          (isPointwiseCenteredBounded_liftSndClass_of_envelope hEi hE)
          (fun i : Fin n => canonSample i ω)) atTop
        (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) :=
  weakConv_indepProc_of_isDonskerL2 hFm hGm hT hA hB hEi hE _ _ _

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [IsProbabilityMeasure H] in
/-- The constant envelope `|C| + |C| + |C·C|` of `indepUnionClass` when `𝓕`, `𝓖` are bounded
by `C`. -/
theorem indepUnionClass_bound {C : ℝ} (hFC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C)
    (hGC : ∀ g ∈ 𝓖, ∀ y, |g y| ≤ C) :
    ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z : 𝒳 × 𝒴,
      |u z| ≤ (fun _ : 𝒳 × 𝒴 => |C| + |C| + |C * C|) z := by
  intro u hu z
  simpa using indepUnionClass_envelope (𝓕 := 𝓕) (𝓖 := 𝓖) hFC hGC u hu z

/-- **Non-vacuity of `weakConv_indepProc_of_isDonskerL2`**: finite classes. If `𝓕` and `𝓖`
are finite classes of measurable functions bounded by a constant `C`, not both empty, the
`L₂(P)` analogue of Theorem 3.9.1 holds for every probability measure `H` on `𝒳 × 𝒴`; the
pointwise-finiteness conditions are derived from the constant envelope. -/
theorem weakConv_indepProc_of_finite [Nonempty (indepUnionClass 𝓕 𝓖)] (hF : 𝓕.Finite)
    (hG : 𝓖.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g) {C : ℝ}
    (hFC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C) (hGC : ∀ g ∈ 𝓖, ∀ y, |g y| ≤ C) :
    ∃ ν : Measure (LInf (centeredProdClass H 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf (centeredProdClass H 𝓕 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => empProcLInfOf H (isPointwiseCenteredBounded_centeredProdClass_of_envelope
          (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖)) K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => indepProc (isPointwiseCenteredBounded_centeredProdClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (isPointwiseCenteredBounded_liftFstClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (isPointwiseCenteredBounded_liftSndClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (fun i : Fin n => canonSample i ω)) atTop
        (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) := by
  have hb := indepUnionClass_bound (𝓕 := 𝓕) (𝓖 := 𝓖) hFC hGC
  have hm : ∀ u ∈ indepUnionClass 𝓕 𝓖, Measurable u := by
    rintro u ((⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact ((hFm f hf).comp measurable_fst).mul ((hGm g hg).comp measurable_snd)
    · exact (hFm f hf).comp measurable_fst
    · exact (hGm g hg).comp measurable_snd
  have h2 : ∀ u ∈ indepUnionClass 𝓕 𝓖, MemLp u 2 H := fun u hu =>
    MemLp.of_bound (hm u hu).aestronglyMeasurable _
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb u hu z)
  exact weakConv_indepProc_of_isDonskerL2_of_envelope hFm hGm
    (isDonskerL2_of_finite (hF.image2 _ hG) fun u hu => h2 u
      (tensorClass_subset_indepUnionClass hu))
    (isDonskerL2_of_finite (hF.image _) fun u hu => h2 u
      (liftFstClass_subset_indepUnionClass hu))
    (isDonskerL2_of_finite (hG.image _) fun u hu => h2 u
      (liftSndClass_subset_indepUnionClass hu))
    (integrable_const _) hb

end Independence

end EmpiricalProcess
