/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# del Barrio and Loubes (2019), §2: Painlevé–Kuratowski and graphical convergence

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The stability theory of §2 (pp. 932–937) rests on set convergence in the Painlevé–Kuratowski
sense and on graphical convergence of multivalued maps. This file formalizes the definitions of
p. 932–933 and the results of the paper that are about them alone: Proposition 2.4 (p. 933,
characterization of graphical convergence; corrected), Theorem 2.5 (p. 933, sequential
compactness) and the first assertion of Theorem 2.6 (p. 934, a graphical limit of cyclically
monotone maps is cyclically monotone).

## Definitions (p. 932–933)

For a sequence of sets `C : ℕ → Set α` in a topological space,
* `outerLimit C` is the set of limits of sequences `y j ∈ C (φ j)` along a subsequence `φ`;
* `innerLimit C` is the set of limits of sequences `y n` with `y n ∈ C n` for all large `n`;
* `IsPKLimit C L` means `outerLimit C = L = innerLimit C` (convergence to `L` in the
  Painlevé–Kuratowski sense).
A multivalued map `T : α → Set β` has graph `setGraph T = {(x, t) | t ∈ T x}`; a sequence `T n`
converges graphically to `T'` (`GraphConverges`) when the graphs converge in the
Painlevé–Kuratowski sense.

## Main declarations

* `mem_outerLimit_iff`, `mem_innerLimit_iff` — in a first-countable space, `x` is in the outer
  (inner) limit iff every neighbourhood of `x` meets `C n` for infinitely many (all large) `n`.
* `graphConverges_iff` — **Proposition 2.4** (p. 933; Rockafellar and Wets (1998),
  Proposition 5.33), in corrected form and for arbitrary topological spaces: graphical
  convergence holds iff for every `x` (a) whenever `xₙ → x` and `yⱼ ∈ T_{φ j}(x_{φ j})` along a
  subsequence with `yⱼ → y`, then `y ∈ T'(x)`, and (b) every `y ∈ T'(x)` is the limit of
  `yₙ ∈ Tₙ(xₙ)` (for large `n`) with `xₙ → x`.
* `exists_eventualGraphOuterCond_not_graphConverges` — the paper's literal condition (a), which asks
  for `yₙ ∈ Tₙ(xₙ)` for *all* large `n`, is too weak: with `Tₙ(0) = {0}` for even `n` and all
  other values empty, (a) and (b) hold for `T' = ∅` but the maps have no graphical limit at all.
* `exists_strictMono_isPKLimit` — **Theorem 2.5 (a)** (p. 933; Rockafellar and Wets (1998),
  Theorem 4.18) in any second-countable space: every sequence of sets has a
  Painlevé–Kuratowski convergent subsequence (the limit may be empty).
  `exists_strictMono_isPKLimit_nonempty` gives a nonempty limit when infinitely many `C n` meet
  a fixed compact set; `exists_strictMono_isPKLimit_nonempty_of_isBounded` is the paper's form
  (a bounded set in a proper metric space, such as `ℝᵈ`).
* `exists_strictMono_graphConverges`, `exists_strictMono_graphConverges_nonempty_dom` —
  **Theorem 2.5 (b)** (p. 933; Rockafellar and Wets (1998), Theorem 5.36), in second-countable
  spaces, and with nonempty domain of the limit under the paper's boundedness condition in
  proper metric spaces.
* `IsCyclicallyMonotone.of_subset_innerLimit`, `GraphConverges.isCyclicallyMonotone` —
  **Theorem 2.6**, first assertion (p. 934): the graphical limit of cyclically monotone maps on
  a real inner product space is cyclically monotone. Only `gph T' ⊆ lim inf gph Tₙ` is used.
  `IsCyclicallyMonotone.isMonotoneOperator` is the remark on p. 934 that cyclically monotone
  maps are monotone; the monotone analogue of the limit statement is
  `GraphConverges.isMonotoneOperator`. Non-vacuity: `graphConverges_singleton` with
  `isCyclicallyMonotone_singleton` (the subdifferential of `‖x‖²/2`); `isPKLimit_const`.

## Deviations and what is not formalized

* **Proposition 2.4 is corrected.** As printed, condition (a) reads "if `xₙ → x`, `yₙ ∈ Tₙ(xₙ)`
  for large `n` and there is a subsequence `y_{n_j} → y`, then `y ∈ T(x)`". With membership
  required for all large `n`, the "if" direction fails
  (`exists_eventualGraphOuterCond_not_graphConverges`).
  The source (Rockafellar and Wets (1998), Proposition 5.33) uses the outer limit of the sets
  `Tₙ(xₙ)`, i.e. membership only along the subsequence; that is the form proved here. The
  "only if" direction holds as printed.
* The results are stated for general topological spaces (Proposition 2.4), second-countable
  spaces (Theorem 2.5) and real inner product spaces (Theorem 2.6), instead of `ℝᵈ`.
* The second and third assertions of Theorem 2.6 (the second corrected: the printed form
  omits the nonemptiness of the limit graph) are in
  `EmpiricalProcess.EmpiricalTransport.Subdifferential`, with the results of Rockafellar
  and Wets (1998) they rest on (Theorems 12.17, 12.25 and 12.32) as explicit hypotheses;
  Proposition 2.7 and Theorem 2.8 are in
  `EmpiricalProcess.EmpiricalTransport.PotentialStability`. Remark 2.9 is in
  `EmpiricalProcess.EmpiricalTransport.GradientStability`.
-/

namespace EmpiricalProcess.EmpiricalTransport

open Filter Set Topology

variable {α β : Type*}

/-! ### Outer and inner limits of sets -/

section Limits

variable [TopologicalSpace α]

/-- The outer limit `lim sup Cₙ` (p. 932): the limits of sequences `y j ∈ C (φ j)` along a
subsequence `φ`. -/
def outerLimit (C : ℕ → Set α) : Set α :=
  {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → α, (∀ j, y j ∈ C (φ j)) ∧
    Tendsto y atTop (𝓝 x)}

/-- The inner limit `lim inf Cₙ` (p. 933): the limits of sequences `y n` with `y n ∈ C n` for
all large `n`. -/
def innerLimit (C : ℕ → Set α) : Set α :=
  {x | ∃ y : ℕ → α, (∀ᶠ n in atTop, y n ∈ C n) ∧ Tendsto y atTop (𝓝 x)}

/-- `Cₙ` converges to `L` in the Painlevé–Kuratowski sense (p. 933): the outer and inner limits
both equal `L`. -/
def IsPKLimit (C : ℕ → Set α) (L : Set α) : Prop :=
  outerLimit C = L ∧ innerLimit C = L

theorem innerLimit_subset_outerLimit (C : ℕ → Set α) : innerLimit C ⊆ outerLimit C := by
  rintro x ⟨y, hy, hlim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  refine ⟨fun j => j + N, fun a b h => by simpa using h, fun j => y (j + N),
    fun j => hN _ (Nat.le_add_left N j), hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Painlevé–Kuratowski convergence to some set is equivalent to `lim sup ⊆ lim inf`. -/
theorem isPKLimit_outerLimit_iff (C : ℕ → Set α) :
    IsPKLimit C (outerLimit C) ↔ outerLimit C ⊆ innerLimit C :=
  ⟨fun h => h.2.symm ▸ subset_rfl,
    fun h => ⟨rfl, (h.antisymm (innerLimit_subset_outerLimit C)).symm⟩⟩

/-- A constant sequence of closed sets converges to that set. -/
theorem isPKLimit_const {C : Set α} (hC : IsClosed C) : IsPKLimit (fun _ => C) C := by
  have hout : outerLimit (fun _ : ℕ => C) ⊆ C := by
    rintro x ⟨φ, -, y, hy, hlim⟩
    exact hC.mem_of_tendsto hlim (Eventually.of_forall hy)
  have hin : C ⊆ innerLimit (fun _ : ℕ => C) := fun x hx =>
    ⟨fun _ => x, Eventually.of_forall fun _ => hx, tendsto_const_nhds⟩
  exact ⟨hout.antisymm (hin.trans (innerLimit_subset_outerLimit _)),
    ((innerLimit_subset_outerLimit _).trans hout).antisymm hin⟩

theorem outerLimit_mono_seq {C : ℕ → Set α} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    outerLimit (C ∘ φ) ⊆ outerLimit C := by
  rintro x ⟨ψ, hψ, y, hy, hlim⟩
  exact ⟨φ ∘ ψ, hφ.comp hψ, y, hy, hlim⟩

theorem frequently_inter_nonempty_of_mem_outerLimit {C : ℕ → Set α} {x : α}
    (hx : x ∈ outerLimit C) {V : Set α} (hV : V ∈ 𝓝 x) :
    ∃ᶠ n in atTop, (C n ∩ V).Nonempty := by
  obtain ⟨φ, hφ, y, hy, hlim⟩ := hx
  rw [frequently_atTop]
  intro N
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim hV)
  exact ⟨φ (max J N), (le_max_right J N).trans (hφ.id_le _),
    ⟨y (max J N), hy _, hJ _ (le_max_left J N)⟩⟩

theorem eventually_inter_nonempty_of_mem_innerLimit {C : ℕ → Set α} {x : α}
    (hx : x ∈ innerLimit C) {V : Set α} (hV : V ∈ 𝓝 x) :
    ∀ᶠ n in atTop, (C n ∩ V).Nonempty := by
  obtain ⟨y, hy, hlim⟩ := hx
  filter_upwards [hy, hlim hV] with n h1 h2 using ⟨y n, h1, h2⟩

variable [FirstCountableTopology α]

/-- In a first-countable space, `x ∈ lim sup Cₙ` iff every neighbourhood of `x` meets
infinitely many `Cₙ`. -/
theorem mem_outerLimit_iff {C : ℕ → Set α} {x : α} :
    x ∈ outerLimit C ↔ ∀ V ∈ 𝓝 x, ∃ᶠ n in atTop, (C n ∩ V).Nonempty := by
  refine ⟨fun hx V hV => frequently_inter_nonempty_of_mem_outerLimit hx hV, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently fun m => h (u m) (hu.mem m)
  choose y hy using hP
  exact ⟨φ, hφ, y, fun m => (hy m).1, hu.tendsto fun m => (hy m).2⟩

/-- In a first-countable space, `x ∈ lim inf Cₙ` iff every neighbourhood of `x` meets `Cₙ` for
all large `n`. -/
theorem mem_innerLimit_iff {C : ℕ → Set α} {x : α} :
    x ∈ innerLimit C ↔ ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, (C n ∩ V).Nonempty := by
  classical
  refine ⟨fun hx V hV => eventually_inter_nonempty_of_mem_innerLimit hx hV, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  have hN : ∀ m, ∃ N, ∀ n ≥ N, (C n ∩ u m).Nonempty := fun m =>
    eventually_atTop.1 (h (u m) (hu.mem m))
  choose N hN using hN
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n
  have hk : ∀ n, N 0 ≤ n → (C n ∩ u (k n)).Nonempty := fun n hn =>
    hN _ n (Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn)
  have hkge : ∀ M, ∀ n, max (N M) M ≤ n → M ≤ k n := fun M n hn =>
    Nat.le_findGreatest ((le_max_right _ _).trans hn) ((le_max_left _ _).trans hn)
  let y : ℕ → α := fun n => if hne : (C n ∩ u (k n)).Nonempty then hne.some else x
  refine ⟨y, eventually_atTop.2 ⟨N 0, fun n hn => ?_⟩, ?_⟩
  · simp only [y, hk n hn, ↓reduceDIte]
    exact (hk n hn).some_mem.1
  · refine hu.toHasBasis.tendsto_right_iff.2 fun M _ => eventually_atTop.2
      ⟨max (max (N M) M) (N 0), fun n hn => ?_⟩
    have hn0 : N 0 ≤ n := (le_max_right _ _).trans hn
    simp only [y, (hk n hn0), ↓reduceDIte]
    exact hu.antitone (hkge M n ((le_max_left _ _).trans hn)) (hk n hn0).some_mem.2

end Limits

/-! ### Graphical convergence and Proposition 2.4 -/

section Graphical

variable [TopologicalSpace α] [TopologicalSpace β]

/-- The graph `{(x, t) | t ∈ T x}` of a multivalued map (p. 933). -/
def setGraph (T : α → Set β) : Set (α × β) := {p | p.2 ∈ T p.1}

omit [TopologicalSpace α] [TopologicalSpace β] in
@[simp] theorem mem_setGraph {T : α → Set β} {p : α × β} : p ∈ setGraph T ↔ p.2 ∈ T p.1 :=
  Iff.rfl

/-- Graphical convergence (p. 933): the graphs converge in the Painlevé–Kuratowski sense. -/
def GraphConverges (T : ℕ → α → Set β) (T' : α → Set β) : Prop :=
  IsPKLimit (fun n => setGraph (T n)) (setGraph T')

/-- Condition (a) of Proposition 2.4 in corrected form: along any `xₙ → x`, every limit of
`yⱼ ∈ T_{φ j}(x_{φ j})` along a subsequence lies in `T'(x)`. -/
def GraphOuterCond (T : ℕ → α → Set β) (T' : α → Set β) (x : α) : Prop :=
  ∀ xs : ℕ → α, Tendsto xs atTop (𝓝 x) → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ys : ℕ → β,
    (∀ j, ys j ∈ T (φ j) (xs (φ j))) → ∀ y, Tendsto ys atTop (𝓝 y) → y ∈ T' x

/-- Condition (b) of Proposition 2.4: every `y ∈ T'(x)` is a limit of `yₙ ∈ Tₙ(xₙ)` (for large
`n`) with `xₙ → x`. -/
def GraphInnerCond (T : ℕ → α → Set β) (T' : α → Set β) (x : α) : Prop :=
  ∀ y ∈ T' x, ∃ xs : ℕ → α, ∃ ys : ℕ → β, Tendsto xs atTop (𝓝 x) ∧
    (∀ᶠ n in atTop, ys n ∈ T n (xs n)) ∧ Tendsto ys atTop (𝓝 y)

theorem graphOuterCond_iff (T : ℕ → α → Set β) (T' : α → Set β) :
    (∀ x, GraphOuterCond T T' x) ↔ outerLimit (fun n => setGraph (T n)) ⊆ setGraph T' := by
  classical
  constructor
  · rintro h ⟨x, y⟩ ⟨φ, hφ, p, hp, hlim⟩
    -- extend the subsequence of first coordinates to a full sequence converging to `x`
    let xs : ℕ → α := fun n => if hn : ∃ j, φ j = n then (p hn.choose).1 else x
    have hxs : ∀ j, xs (φ j) = (p j).1 := by
      intro j
      have hex : ∃ j', φ j' = φ j := ⟨j, rfl⟩
      simp only [xs, hex, ↓reduceDIte, hφ.injective hex.choose_spec]
    have hfst : Tendsto (fun j => (p j).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
    have hxs_lim : Tendsto xs atTop (𝓝 x) := by
      intro V hV
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hfst hV)
      refine eventually_atTop.2 ⟨φ J, fun n hn => ?_⟩
      by_cases hex : ∃ j, φ j = n
      · have hj := hex.choose_spec
        have hJn : φ J ≤ φ hex.choose := by rw [hj]; exact hn
        have hJj : J ≤ hex.choose := hφ.le_iff_le.1 hJn
        simp only [xs, hex, ↓reduceDIte]
        exact hJ _ hJj
      · simp only [xs, hex, ↓reduceDIte]
        exact mem_of_mem_nhds hV
    exact h x xs hxs_lim φ hφ (fun j => (p j).2) (fun j => by rw [hxs]; exact hp j) y
      ((continuous_snd.tendsto _).comp hlim)
  · intro h x xs hxs φ hφ ys hys y hy
    exact h (show (x, y) ∈ outerLimit (fun n => setGraph (T n)) from
      ⟨φ, hφ, fun j => (xs (φ j), ys j), hys, (hxs.comp hφ.tendsto_atTop).prodMk_nhds hy⟩)

theorem graphInnerCond_iff (T : ℕ → α → Set β) (T' : α → Set β) :
    (∀ x, GraphInnerCond T T' x) ↔ setGraph T' ⊆ innerLimit (fun n => setGraph (T n)) := by
  constructor
  · rintro h ⟨x, y⟩ hxy
    obtain ⟨xs, ys, hxs, hmem, hys⟩ := h x y hxy
    exact ⟨fun n => (xs n, ys n), hmem, hxs.prodMk_nhds hys⟩
  · intro h x y hy
    obtain ⟨p, hp, hlim⟩ := h (show (x, y) ∈ setGraph T' from hy)
    exact ⟨fun n => (p n).1, fun n => (p n).2, (continuous_fst.tendsto _).comp hlim, hp,
      (continuous_snd.tendsto _).comp hlim⟩

/-- **Proposition 2.4** (p. 933; Rockafellar and Wets (1998), Proposition 5.33), corrected form:
`Tₙ` converges graphically to `T'` iff for every `x`, (a) every limit of `yⱼ ∈ T_{φ j}(x_{φ j})`
along a subsequence, with `xₙ → x`, lies in `T'(x)`, and (b) every `y ∈ T'(x)` is a limit of
`yₙ ∈ Tₙ(xₙ)` (for large `n`) with `xₙ → x`. Arbitrary topological spaces. The paper's
condition (a) requires `yₙ ∈ Tₙ(xₙ)` for all large `n`; with that reading the "if" direction is
false (`exists_eventualGraphOuterCond_not_graphConverges`). -/
theorem graphConverges_iff (T : ℕ → α → Set β) (T' : α → Set β) :
    GraphConverges T T' ↔ ∀ x, GraphOuterCond T T' x ∧ GraphInnerCond T T' x := by
  rw [forall_and, graphOuterCond_iff, graphInnerCond_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.subset, h2.symm.subset⟩
  · rintro ⟨h1, h2⟩
    have h3 := innerLimit_subset_outerLimit (fun n => setGraph (T n))
    exact ⟨h1.antisymm (h2.trans h3), (h3.trans h1).antisymm h2⟩

/-- The paper's literal condition (a) of Proposition 2.4: membership `yₙ ∈ Tₙ(xₙ)` for all
large `n`. -/
def EventualGraphOuterCond (T : ℕ → α → Set β) (T' : α → Set β) (x : α) : Prop :=
  ∀ xs : ℕ → α, Tendsto xs atTop (𝓝 x) → ∀ ys : ℕ → β, (∀ᶠ n in atTop, ys n ∈ T n (xs n)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y, Tendsto (ys ∘ φ) atTop (𝓝 y) → y ∈ T' x

/-- **Proposition 2.4 as printed is false** (p. 933): for `Tₙ(0) = {0}` when `n` is even and all
other values empty, the literal conditions (a) and (b) hold with `T' = ∅`, yet `Tₙ` converges
graphically to no `T'` at all (the outer limit of the graphs contains `(0, 0)`, the inner limit
is empty). -/
theorem exists_eventualGraphOuterCond_not_graphConverges :
    ∃ T : ℕ → ℝ → Set ℝ, (∀ x, EventualGraphOuterCond T (fun _ => ∅) x ∧
      GraphInnerCond T (fun _ => ∅) x) ∧ ∀ T' : ℝ → Set ℝ, ¬ GraphConverges T T' := by
  classical
  let T : ℕ → ℝ → Set ℝ := fun n x => if Even n ∧ x = 0 then {0} else ∅
  refine ⟨T, fun x => ⟨?_, fun y hy => hy.elim⟩, fun T' hT' => ?_⟩
  · intro xs _ ys hys φ _ y _
    obtain ⟨N, hN⟩ := eventually_atTop.1 hys
    have h := hN (2 * N + 1) (by omega)
    have hodd : ¬ Even (2 * N + 1) := by simp
    simp [T, hodd] at h
  · have hout : ((0 : ℝ), (0 : ℝ)) ∈ outerLimit (fun n => setGraph (T n)) :=
      ⟨fun j => 2 * j, fun a b h => by simp only; omega, fun _ => (0, 0),
        fun j => by simp [T], tendsto_const_nhds⟩
    have hin : ((0 : ℝ), (0 : ℝ)) ∈ innerLimit (fun n => setGraph (T n)) := by
      rw [hT'.2, ← hT'.1]
      exact hout
    obtain ⟨p, hp, _⟩ := hin
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp
    have h := hN (2 * N + 1) (by omega)
    have hodd : ¬ Even (2 * N + 1) := by simp
    simp [T, hodd] at h

end Graphical

/-! ### Theorem 2.5: sequential compactness -/

section Compactness

variable [TopologicalSpace α] [SecondCountableTopology α]

/-- **Theorem 2.5 (a)** (p. 933; Rockafellar and Wets (1998), Theorem 4.18), in any
second-countable space: every sequence of sets has a subsequence converging in the
Painlevé–Kuratowski sense (to its outer limit, possibly empty). -/
theorem exists_strictMono_isPKLimit (C : ℕ → Set α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsPKLimit (C ∘ φ) (outerLimit (C ∘ φ)) := by
  classical
  let B := TopologicalSpace.countableBasis α
  have : Countable B := (TopologicalSpace.countable_countableBasis α).to_subtype
  let s : ℕ → B → Bool := fun n U => decide ((C n ∩ (U : Set α)).Nonempty)
  obtain ⟨σ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  have hev : ∀ U : B, ∀ᶠ j in atTop, s (φ j) U = σ U := fun U =>
    (tendsto_pi_nhds.1 hlim U) ((isOpen_discrete {σ U}).mem_nhds (mem_singleton _))
  refine ⟨φ, hφ, (isPKLimit_outerLimit_iff _).2 fun x hx => ?_⟩
  rw [mem_innerLimit_iff]
  intro V hV
  obtain ⟨U, hUB, hxU, hUV⟩ :=
    (TopologicalSpace.isBasis_countableBasis α).mem_nhds_iff.1 hV
  have hfreq := frequently_inter_nonempty_of_mem_outerLimit hx
    ((TopologicalSpace.isBasis_countableBasis α).mem_nhds hUB hxU)
  have hσ : σ ⟨U, hUB⟩ = true := by
    obtain ⟨j, hj1, hj2⟩ := (hfreq.and_eventually (hev ⟨U, hUB⟩)).exists
    rw [← hj2]
    simpa [s] using hj1
  filter_upwards [hev ⟨U, hUB⟩] with j hj
  rw [hσ] at hj
  have : (C (φ j) ∩ U).Nonempty := by simpa [s] using hj
  exact this.mono (inter_subset_inter_right _ hUV)

/-- **Theorem 2.5 (a)** with a nonempty limit: if infinitely many `C n` meet a fixed compact set
`K`, some subsequence converges in the Painlevé–Kuratowski sense to a set meeting `K`. -/
theorem exists_strictMono_isPKLimit_nonempty {C : ℕ → Set α} {K : Set α} (hK : IsCompact K)
    (hfreq : ∃ᶠ n in atTop, (C n ∩ K).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsPKLimit (C ∘ φ) (outerLimit (C ∘ φ)) ∧
      (outerLimit (C ∘ φ) ∩ K).Nonempty := by
  obtain ⟨ψ, hψ, hψK⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ, hφ, hPK⟩ := exists_strictMono_isPKLimit (C ∘ ψ)
  choose c hc using fun j => hψK (φ j)
  obtain ⟨a, haK, χ, hχ, hca⟩ := hK.tendsto_subseq fun j => (hc j).2
  refine ⟨ψ ∘ φ, hψ.comp hφ, hPK, a, ⟨χ, hχ, c ∘ χ, fun j => (hc (χ j)).1, hca⟩, haK⟩

/-- **Theorem 2.5 (a)** in the paper's form, in a proper metric space such as `ℝᵈ`: if
infinitely many `C n` meet a fixed bounded set (in the paper, a ball `B(0, ρ)`), some
subsequence converges in the Painlevé–Kuratowski sense to a nonempty set. -/
theorem exists_strictMono_isPKLimit_nonempty_of_isBounded {γ : Type*} [PseudoMetricSpace γ]
    [ProperSpace γ] {C : ℕ → Set γ} {S : Set γ} (hS : Bornology.IsBounded S)
    (hfreq : ∃ᶠ n in atTop, (C n ∩ S).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Set γ, L.Nonempty ∧ IsPKLimit (C ∘ φ) L := by
  obtain ⟨φ, hφ, hPK, hne⟩ := exists_strictMono_isPKLimit_nonempty hS.isCompact_closure
    (hfreq.mono fun n h => h.mono (inter_subset_inter_right _ subset_closure))
  exact ⟨φ, hφ, _, hne.mono inter_subset_left, hPK⟩

/-- **Theorem 2.5 (b)** (p. 933; Rockafellar and Wets (1998), Theorem 5.36), in
second-countable spaces: every sequence of multivalued maps has a graphically convergent
subsequence. -/
theorem exists_strictMono_graphConverges [TopologicalSpace β] [SecondCountableTopology β]
    (T : ℕ → α → Set β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T' : α → Set β, GraphConverges (T ∘ φ) T' := by
  obtain ⟨φ, hφ, hPK⟩ := exists_strictMono_isPKLimit (fun n => setGraph (T n))
  exact ⟨φ, hφ, fun x => {y | (x, y) ∈ outerLimit ((fun n => setGraph (T n)) ∘ φ)}, hPK⟩

/-- **Theorem 2.5 (b)** in the paper's form, in proper metric spaces such as `ℝᵈ`: if for
bounded `C`, `D` and infinitely many `n` some `xₙ ∈ C` has `Tₙ(xₙ) ∩ D ≠ ∅`, a subsequence
converges graphically to a multivalued map with nonempty domain. -/
theorem exists_strictMono_graphConverges_nonempty_dom {γ δ : Type*} [PseudoMetricSpace γ]
    [ProperSpace γ] [PseudoMetricSpace δ] [ProperSpace δ] {T : ℕ → γ → Set δ}
    {C : Set γ} {D : Set δ} (hC : Bornology.IsBounded C) (hD : Bornology.IsBounded D)
    (hfreq : ∃ᶠ n in atTop, ∃ x ∈ C, (T n x ∩ D).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T' : γ → Set δ, (∃ x, (T' x).Nonempty) ∧
      GraphConverges (T ∘ φ) T' := by
  obtain ⟨φ, hφ, L, hLne, hPK⟩ := exists_strictMono_isPKLimit_nonempty_of_isBounded
    (C := fun n => setGraph (T n)) (hC.prod hD) (hfreq.mono fun n ⟨x, hx, y, hy, hyD⟩ =>
      ⟨(x, y), hy, hx, hyD⟩)
  obtain ⟨⟨x, y⟩, hxy⟩ := hLne
  exact ⟨φ, hφ, fun x => {y | (x, y) ∈ L}, ⟨x, y, hxy⟩, hPK⟩

end Compactness

/-! ### Theorem 2.6: limits of cyclically monotone maps -/

section Monotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- A multivalued map `T` on a real inner product space is *cyclically monotone* (p. 934) if
`∑ᵢ ⟪tᵢ, x_{i+1} − xᵢ⟫ ≤ 0` for every cycle `x₀, …, x_m, x_{m+1} = x₀` and `tᵢ ∈ T(xᵢ)`. -/
def IsCyclicallyMonotone (T : E → Set E) : Prop :=
  ∀ (m : ℕ) (x t : Fin (m + 1) → E), (∀ i, t i ∈ T (x i)) →
    ∑ i, ⟪t i, x (i + 1) - x i⟫ ≤ 0

/-- A multivalued map `T` is *monotone* (p. 934) if `⟪t₁ − t₀, x₁ − x₀⟫ ≥ 0` whenever
`tᵢ ∈ T(xᵢ)`. -/
def IsMonotoneOperator (T : E → Set E) : Prop :=
  ∀ x₀ x₁ t₀ t₁, t₀ ∈ T x₀ → t₁ ∈ T x₁ → 0 ≤ ⟪t₁ - t₀, x₁ - x₀⟫

/-- Cyclically monotone maps are monotone (p. 934, "it is easy to see"). -/
theorem IsCyclicallyMonotone.isMonotoneOperator {T : E → Set E} (h : IsCyclicallyMonotone T) :
    IsMonotoneOperator T := by
  intro x₀ x₁ t₀ t₁ h₀ h₁
  have h2 : ∑ i : Fin 2, ⟪(![t₀, t₁] : Fin 2 → E) i,
      (![x₀, x₁] : Fin 2 → E) (i + 1) - (![x₀, x₁] : Fin 2 → E) i⟫ ≤ 0 :=
    h 1 ![x₀, x₁] ![t₀, t₁] (fun i => by fin_cases i <;> simpa)
  have e : ∑ i : Fin 2, ⟪(![t₀, t₁] : Fin 2 → E) i,
      (![x₀, x₁] : Fin 2 → E) (i + 1) - (![x₀, x₁] : Fin 2 → E) i⟫ =
      ⟪t₀, x₁ - x₀⟫ + ⟪t₁, x₀ - x₁⟫ := by
    rw [Fin.sum_univ_two]
    rfl
  rw [e] at h2
  have h3 : ⟪t₁ - t₀, x₁ - x₀⟫ = -(⟪t₀, x₁ - x₀⟫ + ⟪t₁, x₀ - x₁⟫) := by
    rw [inner_sub_left, ← neg_sub x₁ x₀, inner_neg_right]
    ring
  rw [h3]
  linarith

/-- **Theorem 2.6**, first assertion (p. 934), in the form used by the proof: if every `Tₙ` is
cyclically monotone and `gph T' ⊆ lim inf gph Tₙ`, then `T'` is cyclically monotone. -/
theorem IsCyclicallyMonotone.of_subset_innerLimit {T : ℕ → E → Set E} {T' : E → Set E}
    (hT : ∀ n, IsCyclicallyMonotone (T n))
    (hsub : setGraph T' ⊆ innerLimit (fun n => setGraph (T n))) :
    IsCyclicallyMonotone T' := by
  intro m x t hxt
  have hmem : ∀ i, (x i, t i) ∈ innerLimit (fun n => setGraph (T n)) := fun i =>
    hsub (hxt i)
  choose p hp hlim using hmem
  have hev : ∀ᶠ n in atTop, ∀ i, p i n ∈ setGraph (T n) := eventually_all.2 hp
  have hS : Tendsto (fun n => ∑ i, ⟪(p i n).2, (p (i + 1) n).1 - (p i n).1⟫) atTop
      (𝓝 (∑ i, ⟪t i, x (i + 1) - x i⟫)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Tendsto (fun n => (p i n).1) atTop (𝓝 (x i)) :=
      (continuous_fst.tendsto _).comp (hlim i)
    have h2 : Tendsto (fun n => (p i n).2) atTop (𝓝 (t i)) :=
      (continuous_snd.tendsto _).comp (hlim i)
    have h3 : Tendsto (fun n => (p (i + 1) n).1) atTop (𝓝 (x (i + 1))) :=
      (continuous_fst.tendsto _).comp (hlim (i + 1))
    exact h2.inner (h3.sub h1)
  refine le_of_tendsto hS ?_
  filter_upwards [hev] with n hn
  exact hT n m (fun i => (p i n).1) (fun i => (p i n).2) fun i => hn i

/-- **Theorem 2.6**, first assertion (p. 934): a graphical limit of cyclically monotone maps is
cyclically monotone. -/
theorem GraphConverges.isCyclicallyMonotone {T : ℕ → E → Set E} {T' : E → Set E}
    (h : GraphConverges T T') (hT : ∀ n, IsCyclicallyMonotone (T n)) :
    IsCyclicallyMonotone T' :=
  IsCyclicallyMonotone.of_subset_innerLimit hT h.2.symm.subset

/-- The monotone analogue: a graphical limit of monotone maps is monotone. -/
theorem GraphConverges.isMonotoneOperator {T : ℕ → E → Set E} {T' : E → Set E}
    (h : GraphConverges T T') (hT : ∀ n, IsMonotoneOperator (T n)) :
    IsMonotoneOperator T' := by
  intro x₀ x₁ t₀ t₁ h₀ h₁
  obtain ⟨p, hp, hlim⟩ := h.2.symm.subset (show (x₀, t₀) ∈ setGraph T' from h₀)
  obtain ⟨q, hq, hlimq⟩ := h.2.symm.subset (show (x₁, t₁) ∈ setGraph T' from h₁)
  have hS : Tendsto (fun n => ⟪(q n).2 - (p n).2, (q n).1 - (p n).1⟫) atTop
      (𝓝 ⟪t₁ - t₀, x₁ - x₀⟫) :=
    (((continuous_snd.tendsto _).comp hlimq).sub ((continuous_snd.tendsto _).comp hlim)).inner
      (((continuous_fst.tendsto _).comp hlimq).sub ((continuous_fst.tendsto _).comp hlim))
  refine ge_of_tendsto hS ?_
  filter_upwards [hp, hq] with n hpn hqn
  exact hT n _ _ _ _ hpn hqn

/-- The identity map `x ↦ {x}` (the subdifferential of `‖x‖²/2`) is cyclically monotone. -/
theorem isCyclicallyMonotone_singleton : IsCyclicallyMonotone (fun x : E => ({x} : Set E)) := by
  intro m x t ht
  have ht' : ∀ i, t i = x i := fun i => ht i
  simp only [ht']
  have hterm : ∀ i, ⟪x i, x (i + 1) - x i⟫ =
      (‖x (i + 1)‖ ^ 2 - ‖x i‖ ^ 2 - ‖x (i + 1) - x i‖ ^ 2) / 2 := by
    intro i
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [real_inner_comm (x i) (x (i + 1))]
  simp only [hterm]
  have hshift : ∑ i : Fin (m + 1), ‖x (i + 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift]
  have : 0 ≤ ∑ i : Fin (m + 1), ‖x (i + 1) - x i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

omit [InnerProductSpace ℝ E] in
/-- Non-vacuity of Theorem 2.6: the constant sequence `Tₙ(x) = {x}` of cyclically monotone maps
converges graphically to `x ↦ {x}`, which is cyclically monotone. -/
theorem graphConverges_singleton :
    GraphConverges (fun _ => fun x : E => ({x} : Set E)) (fun x => {x}) :=
  isPKLimit_const (isClosed_eq continuous_snd continuous_fst)

end Monotone

end EmpiricalProcess.EmpiricalTransport
