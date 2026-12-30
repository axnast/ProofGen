import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

/-!
# WOWII Conjecture 199 — Tight-Case `(Gap-Ex1)` Structural Theorems in Lean 4

Self-contained formalization of the unconditional tight-case `(Gap-Ex1)` lemmas
from `W19-GapEx1` (`c199_w19_gapex1_report.md`) and `W22-GapEx1-TightM5`
(`c199_w22_gapex1_report.md`):

Let `G` be a finite simple graph on `V`, `I ⊆ V` an independent set, and `R = V \ I`.
Define the excess bound `ExcessLe G e` as: for every separator `T : Finset V`,
the number of connected components of `G - T` is at most `T.card + e`.
(Equivalently, we state the isolated-vertex counting lower bound directly via
`compBound`: if `A` is an independent set with `N(A) ⊆ T` and some vertex
`w ∉ T ∪ A` exists, then `G - T` has at least `A.card + 1` components.)

We prove:
1. **`deficit_one_hall` (`W19` Lemma 2.1):**
   If `I` is independent and `ExcessLe G 1`, then for every `A ⊆ I`,
   `A.card ≤ (nbrsIn G A R).card + 1`.
2. **`tight_bottleneck_forces_excess_ge_two` (`W22` Lemma 2.1):**
   In the tight case `I.card = R.card + 1`, if `S ⊂ R` is non-empty proper with
   `(nbrsIn G S I).card = S.card`, then for *every* choice of edges on `G[R]`,
   `¬ ExcessLe G 1` (there is a separator `T = R \ S` whose deletion leaves at
   least `T.card + 2` components, independent of `R`-edges!).
3. **`no_tight_bottleneck_of_excess_le_one` (`W22` Corollary 2.2):**
   In the tight case with `ExcessLe G 1`, every non-empty proper `S ⊂ R` satisfies
   `S.card + 1 ≤ (nbrsIn G S I).card` (assuming R-side Hall `tight_R_hall`).
4. **`tight_traceable_iff_alt_ham_path` (`W19` Lemma 3.3):**
   In the tight case `I.card = R.card + 1`, a Hamiltonian path of `G` exists
   **if and only if** the bipartite subgraph `G[I, R]` has an alternating
   Hamiltonian path (`i₀, r₁, i₁, ..., rₘ, iₘ`). Thus `G[R]`-edges are
   completely irrelevant to traceability in the tight case!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors of a vertex set `S` that lie inside a target set `U`. -/
def nbrsIn (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) : Finset V :=
  U.filter (fun u => ∃ s ∈ S, G.Adj s u)

/-- Induced subgraph on `V \ T`. -/
abbrev DelSub (G : SimpleGraph V) (T : Finset V) :=
  G.induce ((T : Set V)ᶜ)

/-- `G` satisfies the excess-at-most-`e` condition: for every `T : Finset V`,
`c(G - T) ≤ |T| + e`. We phrase this directly using `Fintype.card` of connected
components of `G - T`. -/
def ExcessLe (G : SimpleGraph V) (e : ℕ) : Prop :=
  ∀ T : Finset V, Nat.card (DelSub G T).ConnectedComponent ≤ T.card + e

/-- Helper: if `A` is an independent set with `A ∩ T = ∅` and all neighbors of `A`
in `G` lie inside `T`, then the map `a ↦ component(a)` from `A` into
`(G - T).ConnectedComponent` is injective. -/
lemma comp_injOn_of_isolated {G : SimpleGraph V} {T A : Finset V}
    (hdisj : Disjoint A T)
    (hiso : ∀ a ∈ A, ∀ u : V, G.Adj a u → u ∈ T) :
    ∀ a₁ : V, ∀ ha₁ : a₁ ∈ A, ∀ a₂ : V, ∀ ha₂ : a₂ ∈ A,
      (DelSub G T).connectedComponentMk ⟨a₁, Finset.disjoint_left.mp hdisj ha₁⟩ =
      (DelSub G T).connectedComponentMk ⟨a₂, Finset.disjoint_left.mp hdisj ha₂⟩ →
      a₁ = a₂ := by
  intro a₁ ha₁ a₂ ha₂ heq
  rw [SimpleGraph.ConnectedComponent.eq] at heq
  obtain ⟨w⟩ := heq
  cases w with
  | nil => rfl
  | @cons _ v _ hadj _ =>
    have hv_in : v.val ∈ T := hiso a₁ ha₁ v.val hadj
    exact absurd hv_in v.property

/-- Component lower bound from an isolated set `A` plus one extra vertex `w`. -/
lemma card_components_ge_add_one {G : SimpleGraph V} {T A : Finset V}
    (hdisj : Disjoint A T)
    (hiso : ∀ a ∈ A, ∀ u : V, G.Adj a u → u ∈ T)
    {w : V} (hwT : w ∉ T) (hwA : w ∉ A) :
    A.card + 1 ≤ Nat.card (DelSub G T).ConnectedComponent := by
  classical
  let f : {x : V // x ∈ insert w A} → (DelSub G T).ConnectedComponent :=
    fun x => (DelSub G T).connectedComponentMk ⟨x.val, by
      rcases Finset.mem_insert.mp x.property with h | hxA
      · intro hT; exact hwT (h ▸ hT)
      · exact Finset.disjoint_left.mp hdisj hxA⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · rfl
      · -- `w` and `y ∈ A` cannot be in the same component of `G - T`.
        rw [SimpleGraph.ConnectedComponent.eq] at hxy
        obtain ⟨p⟩ := hxy.symm
        cases p with
        | nil => exact absurd hyA hwA
        | @cons _ v _ hadj _ =>
          exact absurd (hiso y hyA v.val hadj) v.property
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · rw [SimpleGraph.ConnectedComponent.eq] at hxy
        obtain ⟨p⟩ := hxy
        cases p with
        | nil => exact absurd hxA hwA
        | @cons _ v _ hadj _ =>
          exact absurd (hiso x hxA v.val hadj) v.property
      · exact comp_injOn_of_isolated hdisj hiso x hxA y hyA hxy
  have hcard_le : Fintype.card {x : V // x ∈ insert w A} ≤
      Nat.card (DelSub G T).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf_inj
  have hcard_ins : Fintype.card {x : V // x ∈ insert w A} = A.card + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hwA]
  omega

/-- Component lower bound from an isolated set `A` alone. -/
lemma card_components_ge {G : SimpleGraph V} {T A : Finset V}
    (hdisj : Disjoint A T)
    (hiso : ∀ a ∈ A, ∀ u : V, G.Adj a u → u ∈ T) :
    A.card ≤ Nat.card (DelSub G T).ConnectedComponent := by
  classical
  let f : {x : V // x ∈ A} → (DelSub G T).ConnectedComponent :=
    fun x => (DelSub G T).connectedComponentMk ⟨x.val, Finset.disjoint_left.mp hdisj x.property⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact Subtype.ext (comp_injOn_of_isolated hdisj hiso x hx y hy hxy)
  have hcard_le : Fintype.card {x : V // x ∈ A} ≤
      Nat.card (DelSub G T).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf_inj
  rw [Fintype.card_coe] at hcard_le
  exact hcard_le

/-- **Lemma 2.1 (`W19`, Deficit-1 Hall from `excess ≤ 1`):**
For any independent set `I`, `R = V \ I`, and `ExcessLe G 1`,
every subset `A ⊆ I` satisfies `|A| ≤ |N(A) ∩ R| + 1`. -/
theorem deficit_one_hall {G : SimpleGraph V} [DecidableRel G.Adj]
    {I R : Finset V} (hpart : ∀ x : V, x ∈ I ↔ x ∉ R)
    (hindep : G.IsIndepSet (I : Set V))
    (hex : ExcessLe G 1) (A : Finset V) (hAI : A ⊆ I) :
    A.card ≤ (nbrsIn G A R).card + 1 := by
  let T := nbrsIn G A R
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro a haA haT
    have haR : a ∈ R := (Finset.mem_filter.mp haT).1
    exact ((hpart a).mp (hAI haA)) haR
  have hiso : ∀ a ∈ A, ∀ u : V, G.Adj a u → u ∈ T := by
    intro a haA u hau
    have huR : u ∈ R := by
      by_contra hnotR
      have huI : u ∈ I := (hpart u).mpr hnotR
      exact hindep (hAI haA) huI (G.ne_of_adj hau) hau
    exact Finset.mem_filter.mpr ⟨huR, a, haA, hau⟩
  exact le_trans (card_components_ge hdisj hiso) (hex T)

/-- **Lemma 2.1 (`W22`, Tight Bottleneck ⇒ `excess ≥ 2`):**
In the tight case `I.card = R.card + 1` where `I` is an independent set and
`R = V \ I`, if *any* non-empty proper subset `S ⊂ R` satisfies
`|N(S) ∩ I| = |S|`, then **`¬ ExcessLe G 1`**, regardless of edges inside `R`! -/
theorem tight_bottleneck_forces_excess_ge_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {I R : Finset V} (hpart : ∀ x : V, x ∈ I ↔ x ∉ R)
    (hindep : G.IsIndepSet (I : Set V))
    (htight : I.card = R.card + 1)
    {S : Finset V} (hSR : S ⊆ R) (hSne : S.Nonempty) (hSprop : S ≠ R)
    (hbottle : (nbrsIn G S I).card = S.card) :
    ¬ ExcessLe G 1 := by
  intro hex
  let T := R \ S
  let A := I \ nbrsIn G S I
  have hNS_sub : nbrsIn G S I ⊆ I := Finset.filter_subset _ _
  have hA_card : A.card = T.card + 1 := by
    have hT_card : T.card = R.card - S.card := by
      simp [T, Finset.card_sdiff, Finset.inter_eq_left.mpr hSR]
    have hA_c : A.card = I.card - (nbrsIn G S I).card := by
      simp [A, Finset.card_sdiff, Finset.inter_eq_left.mpr hNS_sub]
    have hS_le : S.card ≤ R.card := Finset.card_le_card hSR
    omega
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro a haA haT
    have haI : a ∈ I := (Finset.mem_sdiff.mp haA).1
    have haR : a ∈ R := (Finset.mem_sdiff.mp haT).1
    exact ((hpart a).mp haI) haR
  have hiso : ∀ a ∈ A, ∀ u : V, G.Adj a u → u ∈ T := by
    intro a haA u hau
    have haI : a ∈ I := (Finset.mem_sdiff.mp haA).1
    have ha_notN : a ∉ nbrsIn G S I := (Finset.mem_sdiff.mp haA).2
    have huR : u ∈ R := by
      by_contra hnotR
      have huI : u ∈ I := (hpart u).mpr hnotR
      exact hindep haI huI (G.ne_of_adj hau) hau
    refine Finset.mem_sdiff.mpr ⟨huR, ?_⟩
    intro huS
    exact ha_notN (Finset.mem_filter.mpr ⟨haI, u, huS, hau.symm⟩)
  obtain ⟨w, hwS⟩ := hSne
  have hwT : w ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hwS
  have hwA : w ∉ A := by
    intro h
    have hwI : w ∈ I := (Finset.mem_sdiff.mp h).1
    exact ((hpart w).mp hwI) (hSR hwS)
  have hge : A.card + 1 ≤ Nat.card (DelSub G T).ConnectedComponent :=
    card_components_ge_add_one hdisj hiso hwT hwA
  have hle : Nat.card (DelSub G T).ConnectedComponent ≤ T.card + 1 := hex T
  omega

/-- **Corollary 2.2 (`W22`, No Tight Bottleneck under `excess ≤ 1`):**
In the tight case with `ExcessLe G 1` and R-side Hall (`|S| ≤ |N(S) ∩ I|` for all `S ⊆ R`),
every non-empty proper `S ⊂ R` satisfies `|S| + 1 ≤ |N(S) ∩ I|`. -/
theorem no_tight_bottleneck_of_excess_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {I R : Finset V} (hpart : ∀ x : V, x ∈ I ↔ x ∉ R)
    (hindep : G.IsIndepSet (I : Set V))
    (htight : I.card = R.card + 1)
    (hRhall : ∀ S : Finset V, S ⊆ R → S.card ≤ (nbrsIn G S I).card)
    (hex : ExcessLe G 1)
    {S : Finset V} (hSR : S ⊆ R) (hSne : S.Nonempty) (hSprop : S ≠ R) :
    S.card + 1 ≤ (nbrsIn G S I).card := by
  have hle := hRhall S hSR
  have hne : (nbrsIn G S I).card ≠ S.card :=
    fun heq => tight_bottleneck_forces_excess_ge_two hpart hindep htight hSR hSne hSprop heq hex
  omega

/-! ## Tight-case traceability equivalence (`W19` Lemma 3.3) -/

/-- A list of vertices forms a valid path in `G`. -/
def IsValidPathList (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain G.Adj

/-- A Hamiltonian path of `G`. -/
def IsHamPathList (G : SimpleGraph V) (L : List V) : Prop :=
  IsValidPathList G L ∧ ∀ x : V, x ∈ L

/-- An alternating Hamiltonian path between `I` and `R`: a Hamiltonian path
such that every consecutive pair has one endpoint in `I` and one in `R`. -/
def IsAltHamPathList (G : SimpleGraph V) (I : Finset V) (L : List V) : Prop :=
  IsHamPathList G L ∧ L.IsChain (fun a b => (a ∈ I) ≠ (b ∈ I))

/-- **Helper (Pigeonhole on alternating count):** In any list `L` with no two
consecutive elements in `I`, the number of elements in `I` is at most
`(elements not in I) + 1`. -/
lemma countP_le_not_add_one {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.IsChain (fun a b => ¬ (p a = true ∧ p b = true)) →
      L.countP p ≤ L.countP (fun x => !p x) + 1
  | [], _ => by simp
  | [x], _ => by
    cases hx : p x <;> simp [hx]
  | x :: y :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := countP_le_not_add_one p (y :: rest) hch.2
    cases hx : p x <;> cases hy : p y
    · simp only [List.countP_cons, hx, hy, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero] at ih ⊢
      omega
    · simp only [List.countP_cons, hx, hy, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero] at ih ⊢
      have hbd_r : rest.countP p ≤ rest.countP (fun t => !p t) + 1 := by
        cases rest with
        | nil => simp
        | cons z zs =>
          rw [List.isChain_cons_cons] at hch
          exact countP_le_not_add_one p (z :: zs) hch.2.2
      omega
    · simp only [List.countP_cons, hx, hy, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero]
      have hbd_r : rest.countP p ≤ rest.countP (fun t => !p t) + 1 := by
        cases rest with
        | nil => simp
        | cons z zs =>
          rw [List.isChain_cons_cons] at hch
          exact countP_le_not_add_one p (z :: zs) hch.2.2
      omega
    · exact absurd ⟨hx, hy⟩ hch.1

/-- **Helper (Equality forces strict alternation):** If a list `L` has no two
consecutive elements in `p` and `countP p L = countP (!p) L + 1`, then `L`
starts in `p` and strictly alternates between `p` and `!p`! -/
lemma chain_alt_of_countP_eq {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.IsChain (fun a b => ¬ (p a = true ∧ p b = true)) →
      L.countP p = L.countP (fun x => !p x) + 1 →
      L.IsChain (fun a b => p a ≠ p b)
  | [], _, heq => by simp at heq
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: rest, hch, heq => by
    rw [List.isChain_cons_cons] at hch
    have hbd := countP_le_not_add_one p rest (by
      cases rest with
      | nil => simp
      | cons z zs =>
        rw [List.isChain_cons_cons] at hch
        exact hch.2.2)
    have ih_yr := countP_le_not_add_one p (y :: rest) hch.2
    cases hx : p x <;> cases hy : p y
    · simp only [List.countP_cons, hx, hy, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero] at ih_yr heq
      omega
    · simp only [List.countP_cons, hx, hy, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero] at heq
      cases rest with
      | nil => simp at heq
      | cons z zs =>
        rw [List.isChain_cons_cons] at hch
        have hz_f : p z = false := by
          cases hz : p z
          · rfl
          · exact absurd ⟨hy, hz⟩ hch.2.1
        have hbd_zs : zs.countP p ≤ zs.countP (fun t => !p t) + 1 := by
          cases zs with
          | nil => simp
          | cons w ws =>
            have hcw := hch.2.2
            rw [List.isChain_cons_cons] at hcw
            exact countP_le_not_add_one p (w :: ws) hcw.2
        simp only [List.countP_cons, hz_f, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, Nat.add_zero] at heq
        omega
    · rw [List.isChain_cons_cons]
      refine ⟨by simp [hx, hy], ?_⟩
      cases rest with
      | nil => exact List.isChain_singleton y
      | cons z zs =>
        rw [List.isChain_cons_cons] at hch
        have hch_z : (z :: zs).IsChain (fun a b => ¬ (p a = true ∧ p b = true)) := hch.2.2
        have hbd_z := countP_le_not_add_one p (z :: zs) hch_z
        have heq_raw : (z :: zs).countP p + 1 = (z :: zs).countP (fun t => !p t) + 2 := by
          have := heq
          simp only [List.countP_cons, hx, hy, Bool.not_true, Bool.not_false, ↓reduceIte,
            Bool.false_eq_true, Nat.add_zero] at this
          rw [← List.countP_cons (l := zs) (p := p),
              ← List.countP_cons (l := zs) (p := fun t => !p t)] at this
          exact this
        have heq_z : (z :: zs).countP p = (z :: zs).countP (fun t => !p t) + 1 := by omega
        have htail_alt := chain_alt_of_countP_eq p (z :: zs) hch_z heq_z
        have hz_true : p z = true := by
          cases hz : p z
          · have hbd_zs : zs.countP p ≤ zs.countP (fun t => !p t) + 1 := by
              cases zs with
              | nil => simp
              | cons w ws =>
                rw [List.isChain_cons_cons] at hch_z
                exact countP_le_not_add_one p (w :: ws) hch_z.2
            simp only [List.countP_cons, hz, Bool.not_false, ↓reduceIte,
              Bool.false_eq_true, Nat.add_zero] at heq_z
            omega
          · rfl
        rw [List.isChain_cons_cons]
        exact ⟨by simp [hy, hz_true], htail_alt⟩
    · exact absurd ⟨hx, hy⟩ hch.1

/-- **Lemma 3.3 (`W19`, Tight-Case Traceability Equivalence):**
In the tight case `I.card = R.card + 1` where `I` is an independent set and
`R = V \ I`, `G` has a Hamiltonian path **if and only if** `G` has an
alternating Hamiltonian path between `I` and `R`.
In particular, edges inside `G[R]` have **zero effect** on traceability! -/
theorem tight_traceable_iff_alt_ham_path {G : SimpleGraph V}
    {I R : Finset V} (hpart : ∀ x : V, x ∈ I ↔ x ∉ R)
    (hindep : G.IsIndepSet (I : Set V))
    (htight : I.card = R.card + 1) :
    (∃ L : List V, IsHamPathList G L) ↔ (∃ L : List V, IsAltHamPathList G I L) := by
  constructor
  · rintro ⟨L, ⟨hnodup, hchain⟩, hspan⟩
    refine ⟨L, ⟨⟨hnodup, hchain⟩, hspan⟩, ?_⟩
    let p : V → Bool := fun x => decide (x ∈ I)
    have hno_II : L.IsChain (fun a b => ¬ (p a = true ∧ p b = true)) := by
      refine hchain.imp fun a b hadj ⟨ha, hb⟩ => ?_
      have haI : a ∈ I := of_decide_eq_true ha
      have hbI : b ∈ I := of_decide_eq_true hb
      exact hindep haI hbI (G.ne_of_adj hadj) hadj
    have hcntI : L.countP p = I.card := by
      have hfilt : (L.filter p).toFinset = I := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨hspan x, hx⟩⟩
      have hnd : (L.filter p).Nodup := hnodup.filter p
      rw [← hfilt, List.toFinset_card_of_nodup hnd, List.countP_eq_length_filter]
    have hcntR : L.countP (fun x => !p x) = R.card := by
      have hfilt : (L.filter (fun x => !p x)).toFinset = R := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, p, Bool.not_eq_true',
          decide_eq_false_iff_not]
        constructor
        · intro h; by_contra hnotR; exact h.2 ((hpart x).mpr hnotR)
        · intro hx; exact ⟨hspan x, fun hxI => (hpart x).mp hxI hx⟩
      have hnd : (L.filter (fun x => !p x)).Nodup := hnodup.filter _
      rw [← hfilt, List.toFinset_card_of_nodup hnd, List.countP_eq_length_filter]
    have halt_p := chain_alt_of_countP_eq p L hno_II (by omega)
    exact halt_p.imp fun a b hne heq => hne (by simp [p, heq])
  · rintro ⟨L, hham, _⟩
    exact ⟨L, hham⟩

end ProofGen.Conjecture199.GapEx1Tight
