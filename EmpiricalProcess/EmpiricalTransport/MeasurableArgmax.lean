/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable maximizers over a compact metric space

The CLT for the empirical transportation cost of del Barrio and Loubes (2019, Ann. Probab. 47,
926–951, proof of Theorem 3.2, pp. 940–941) uses an optimal dual potential `φₙ` of the empirical
problem as a function of the sample; the paper does not address its measurability. This file
supplies a measurable choice of maximizers for any criterion on a compact metric space.

## Main declarations

* `exists_measurable_forall_le_of_cantor` — for `F : (ℕ → Bool) → 𝒳 → ℝ`, continuous in the
  first argument and jointly measurable, there is a measurable `s : 𝒳 → (ℕ → Bool)` with
  `F c x ≤ F (s x) x` for all `c` and `x`: `s x` is the lexicographically least maximizer, whose
  digits are determined by countably many comparisons of suprema over cylinders.
* `exists_measurable_forall_le_of_compactSpace` — the same over any nonempty compact metric
  space `Θ` with its Borel σ-algebra, via the Hausdorff–Alexandroff theorem (a continuous
  surjection of the Cantor space onto `Θ`).

This is a special case of the Kuratowski–Ryll-Nardzewski measurable selection theorem for the
argmax correspondence; the lexicographic construction avoids the general theorem.
-/

namespace EmpiricalProcess.EmpiricalTransport

open MeasureTheory Set Filter Topology

section Cantor

/-- The cylinder of sequences agreeing with `c` in the first `m` digits. -/
def cantorCyl (m : ℕ) (c : ℕ → Bool) : Set (ℕ → Bool) := {c' | ∀ i < m, c' i = c i}

theorem mem_cantorCyl_self (m : ℕ) (c : ℕ → Bool) : c ∈ cantorCyl m c := fun _ _ => rfl

theorem isClosed_cantorCyl (m : ℕ) (c : ℕ → Bool) : IsClosed (cantorCyl m c) := by
  have : cantorCyl m c = ⋂ i ∈ Finset.range m, {c' : ℕ → Bool | c' i = c i} := by
    ext c'
    simp [cantorCyl]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

/-- The sequence that agrees with `c` below `m`, continues with the finite word `p.2` of length
`p.1`, and is `false` afterwards. -/
def cantorExt (m : ℕ) (c : ℕ → Bool) (p : Σ N : ℕ, Fin N → Bool) : ℕ → Bool := fun i =>
  if i < m then c i else if h : i - m < p.1 then p.2 ⟨i - m, h⟩ else false

theorem cantorExt_mem (m : ℕ) (c : ℕ → Bool) (p : Σ N : ℕ, Fin N → Bool) :
    cantorExt m c p ∈ cantorCyl m c := fun i hi => by simp [cantorExt, hi]

/-- Every point of a cylinder is a limit of finite extensions of its prefix. -/
theorem tendsto_cantorExt {m : ℕ} {c c' : ℕ → Bool} (hc' : c' ∈ cantorCyl m c) :
    Tendsto (fun N : ℕ => cantorExt m c ⟨N, fun k => c' (m + k)⟩) atTop (𝓝 c') := by
  refine tendsto_pi_nhds.2 fun i => tendsto_atTop_of_eventually_const (i₀ := i + 1) fun N hN => ?_
  simp only [cantorExt]
  split_ifs with h1 h2
  · exact (hc' i h1).symm
  · congr 1
    omega
  · omega

variable {𝒳 : Type*} {F : (ℕ → Bool) → 𝒳 → ℝ}

/-- The supremum of `F · x` over the finite extensions of the prefix of length `m` of `c`. -/
noncomputable def cylSup (F : (ℕ → Bool) → 𝒳 → ℝ) (m : ℕ) (c : ℕ → Bool) (x : 𝒳) : ℝ :=
  ⨆ p : Σ N : ℕ, Fin N → Bool, F (cantorExt m c p) x

theorem bddAbove_range_apply_of_continuous (hc : ∀ x, Continuous (F · x)) (x : 𝒳) :
    BddAbove (range fun c => F c x) :=
  (isCompact_range (hc x)).bddAbove

theorem le_cylSup (hc : ∀ x, Continuous (F · x)) {m : ℕ} {c c' : ℕ → Bool}
    (hc' : c' ∈ cantorCyl m c) (x : 𝒳) : F c' x ≤ cylSup F m c x := by
  have hb : BddAbove (range fun p : Σ N : ℕ, Fin N → Bool => F (cantorExt m c p) x) :=
    (bddAbove_range_apply_of_continuous hc x).mono (range_subset_iff.2 fun _ => mem_range_self _)
  exact le_of_tendsto' (((hc x).tendsto c').comp (tendsto_cantorExt hc'))
    fun N => le_ciSup hb (⟨N, fun k => c' (m + k)⟩ : Σ N : ℕ, Fin N → Bool)

theorem cylSup_le {m : ℕ} {c c' : ℕ → Bool} {x : 𝒳}
    (h : ∀ c'' ∈ cantorCyl m c, F c'' x ≤ F c' x) : cylSup F m c x ≤ F c' x :=
  ciSup_le fun p => h _ (cantorExt_mem m c p)

theorem measurable_cylSup [MeasurableSpace 𝒳] (hm : ∀ c, Measurable (F c)) (m : ℕ) (c : ℕ → Bool) :
    Measurable (cylSup F m c) :=
  Measurable.iSup fun _ => hm _

/-- `F · x` has a global maximizer in the cylinder `cantorCyl m c`. -/
def HasMaxIn (F : (ℕ → Bool) → 𝒳 → ℝ) (m : ℕ) (c : ℕ → Bool) (x : 𝒳) : Prop :=
  ∃ c' ∈ cantorCyl m c, ∀ c'', F c'' x ≤ F c' x

theorem hasMaxIn_iff (hc : ∀ x, Continuous (F · x)) (m : ℕ) (c : ℕ → Bool) (x : 𝒳) :
    HasMaxIn F m c x ↔ cylSup F 0 c x ≤ cylSup F m c x := by
  constructor
  · rintro ⟨c', hc'm, hmax⟩
    exact (cylSup_le fun c'' _ => hmax c'').trans (le_cylSup hc hc'm x)
  · intro h
    obtain ⟨c', hc'm, hmax⟩ := (isClosed_cantorCyl m c).isCompact.exists_isMaxOn
      ⟨c, mem_cantorCyl_self m c⟩ (hc x).continuousOn
    refine ⟨c', hc'm, fun c'' => ?_⟩
    calc F c'' x ≤ cylSup F 0 c x := le_cylSup hc (fun i hi => absurd hi (Nat.not_lt_zero i)) x
      _ ≤ cylSup F m c x := h
      _ ≤ F c' x := cylSup_le fun c₁ hc₁ => hmax hc₁

theorem hasMaxIn_zero (hc : ∀ x, Continuous (F · x)) (c : ℕ → Bool) (x : 𝒳) :
    HasMaxIn F 0 c x :=
  (hasMaxIn_iff hc 0 c x).2 le_rfl

open Classical in
/-- The prefixes of the lexicographically least maximizer: digit `k` is `false` if the cylinder
of the current prefix extended by `false` contains a maximizer, and `true` otherwise. -/
noncomputable def lexPrefix (F : (ℕ → Bool) → 𝒳 → ℝ) : ℕ → 𝒳 → ℕ → Bool
  | 0 => fun _ _ => false
  | k + 1 => fun x =>
      if HasMaxIn F (k + 1) (lexPrefix F k x) x then lexPrefix F k x
      else Function.update (lexPrefix F k x) k true

theorem lexPrefix_succ_of_lt {k i : ℕ} (hi : i < k) (x : 𝒳) :
    lexPrefix F (k + 1) x i = lexPrefix F k x i := by
  simp only [lexPrefix]
  split_ifs
  · rfl
  · exact Function.update_of_ne hi.ne _ _

theorem lexPrefix_of_le {k i : ℕ} (hi : k ≤ i) (x : 𝒳) : lexPrefix F k x i = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lexPrefix]
    split_ifs
    · exact ih (by omega)
    · rw [Function.update_of_ne (by omega)]
      exact ih (by omega)

theorem hasMaxIn_lexPrefix (hc : ∀ x, Continuous (F · x)) (k : ℕ) (x : 𝒳) :
    HasMaxIn F k (lexPrefix F k x) x := by
  induction k with
  | zero => exact hasMaxIn_zero hc _ x
  | succ k ih =>
    simp only [lexPrefix]
    split_ifs with h
    · exact h
    · obtain ⟨c', hc'm, hmax⟩ := ih
      refine ⟨c', fun i hi => ?_, hmax⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        exact hc'm i hi
      · rw [Function.update_self]
        by_contra hne
        refine h ⟨c', fun j hj => ?_, hmax⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hc'm j hj
        · rw [lexPrefix_of_le le_rfl]
          simpa using hne

theorem lexPrefix_eq_of_lt {k i : ℕ} (hi : i < k) (x : 𝒳) :
    lexPrefix F k x i = lexPrefix F (i + 1) x i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [lexPrefix_succ_of_lt hi, ih hi]
    · rfl

theorem measurable_lexPrefix [MeasurableSpace 𝒳] (hc : ∀ x, Continuous (F · x))
    (hF : Measurable (Function.uncurry F)) (k : ℕ) : Measurable (lexPrefix F k) := by
  have hext : ∀ (m : ℕ) (p : Σ N : ℕ, Fin N → Bool),
      Measurable fun z : (ℕ → Bool) × 𝒳 => F (cantorExt m z.1 p) z.2 := by
    intro m p
    refine hF.comp (Measurable.prodMk ?_ measurable_snd)
    refine measurable_pi_iff.2 fun i => ?_
    change Measurable fun z : (ℕ → Bool) × 𝒳 =>
      if i < m then z.1 i else if h : i - m < p.1 then p.2 ⟨i - m, h⟩ else false
    by_cases h1 : i < m
    · simp only [h1, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [h1, ite_false]
      exact measurable_const
  have hset : ∀ m, MeasurableSet {z : (ℕ → Bool) × 𝒳 | HasMaxIn F m z.1 z.2} := by
    intro m
    simp only [hasMaxIn_iff hc]
    exact measurableSet_le (Measurable.iSup fun p => hext 0 p) (Measurable.iSup fun p => hext m p)
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hS : MeasurableSet {x | HasMaxIn F (k + 1) (lexPrefix F k x) x} :=
      (hset (k + 1)).preimage (ih.prodMk measurable_id)
    classical
    have : lexPrefix F (k + 1) = fun x =>
        if HasMaxIn F (k + 1) (lexPrefix F k x) x then lexPrefix F k x
        else Function.update (lexPrefix F k x) k true := by
      funext x
      simp only [lexPrefix]
    rw [this]
    exact Measurable.ite hS ih ((measurable_update' (a := k)).comp (ih.prodMk measurable_const))

/-- **Measurable maximizers over the Cantor space**, for `F` continuous in the first argument and
jointly measurable. -/
theorem exists_measurable_forall_le_of_cantor [MeasurableSpace 𝒳]
    (hc : ∀ x, Continuous (F · x)) (hF : Measurable (Function.uncurry F)) :
    ∃ s : 𝒳 → ℕ → Bool, Measurable s ∧ ∀ x c, F c x ≤ F (s x) x := by
  let s : 𝒳 → ℕ → Bool := fun x i => lexPrefix F (i + 1) x i
  refine ⟨s, measurable_pi_iff.2 fun i =>
    (measurable_pi_apply i).comp (measurable_lexPrefix hc hF (i + 1)), fun x c => ?_⟩
  choose a ha hmax using fun k => hasMaxIn_lexPrefix hc k x
  have hlim : Tendsto a atTop (𝓝 (s x)) := by
    refine tendsto_pi_nhds.2 fun i =>
      tendsto_atTop_of_eventually_const (i₀ := i + 1) fun k hk => ?_
    rw [ha k i (by omega), lexPrefix_eq_of_lt (by omega)]
  exact ge_of_tendsto (((hc x).tendsto (s x)).comp hlim) (Eventually.of_forall fun k => hmax k c)

end Cantor

/-- **Measurable maximizers over a compact metric space.** Let `Θ` be a nonempty compact metric
space with its Borel σ-algebra and `f : Θ → 𝒳 → ℝ` continuous in `θ` for every `x` and
measurable in `x` for every `θ`. Then some measurable `s : 𝒳 → Θ` satisfies
`f θ x ≤ f (s x) x` for all `θ` and `x`. -/
theorem exists_measurable_forall_le_of_compactSpace {Θ 𝒳 : Type*} [MetricSpace Θ]
    [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace 𝒳]
    {f : Θ → 𝒳 → ℝ} (hc : ∀ x, Continuous (f · x)) (hm : ∀ θ, Measurable (f θ)) :
    ∃ s : 𝒳 → Θ, Measurable s ∧ ∀ x θ, f θ x ≤ f (s x) x := by
  obtain ⟨g, hg, hgs⟩ := exists_nat_bool_continuous_surjective_of_compact Θ
  have hf : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  obtain ⟨s, hs, hmax⟩ := exists_measurable_forall_le_of_cantor (F := fun c x => f (g c) x)
    (fun x => (hc x).comp hg) (hf.comp ((hg.measurable.comp measurable_fst).prodMk measurable_snd))
  refine ⟨g ∘ s, hg.measurable.comp hs, fun x θ => ?_⟩
  obtain ⟨c, rfl⟩ := hgs θ
  exact hmax x c

end EmpiricalProcess.EmpiricalTransport
