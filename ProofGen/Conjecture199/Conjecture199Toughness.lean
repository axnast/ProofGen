module

public import ProofGen.Conjecture199.Conjecture199
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.haveILetI false
set_option linter.style.header false

/-!
# WOWII Conjecture 199: Fin 5 Forbidden Trees and Traceability Toughness Bound

This scratch file develops, on top of `ProofGen.Conjecture199`:

1. a general parent-map model `finSuccTree` of a tree on `Fin (n+1)` and the
   induced-subtree lower bound `k_le_of_induced_tree_finK`;
2. the forbidden induced 5-trees for `largestInducedTreeSize G ≤ 4`:
   `P₅`, `K₁,₄`, `T₅` (the fork `P₄` + pendant) and the 5-vertex double star;
3. general star / double-star lower bounds for `largestInducedTreeSize`.

Nothing in this file is `sorry`/`admit`-based; no axioms are introduced.
-/

open SimpleGraph
open ProofGen.Conjecture84

@[expose] public section

namespace ProofGen.Conjecture199.Toughness

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## 1. A tree on `Fin (n+1)` from a parent map -/

/-- The tree on `Fin (n+1)` whose vertex `i.succ` has parent `p i`.
The condition `(p i).val ≤ i.val` (parent strictly earlier in the linear order)
makes the graph rooted at `0`, hence acyclic. -/
def finSuccTree (n : ℕ) (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val) :
    SimpleGraph (Fin (n+1)) where
  Adj x y := (∃ i : Fin n, x = i.succ ∧ y = p i) ∨ (∃ i : Fin n, y = i.succ ∧ x = p i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, rfl, hpi⟩ | ⟨i, rfl, hpi⟩
    · have := hp i
      have hval : i.succ.val = i.val + 1 := rfl
      omega
    · have := hp i
      have hval : i.succ.val = i.val + 1 := rfl
      omega⟩

lemma finSuccTree_reachable_zero (n : ℕ) (p : Fin n → Fin (n+1))
    (hp : ∀ i, (p i).val ≤ i.val) :
    ∀ x : Fin (n+1), (finSuccTree n p hp).Reachable x 0 := by
  intro x
  rcases x with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact Reachable.refl _
    | succ k =>
      have hk : k < n := by omega
      let i : Fin n := ⟨k, hk⟩
      have hi_succ : (⟨k + 1, hm⟩ : Fin (n+1)) = i.succ := rfl
      have hadj : (finSuccTree n p hp).Adj ⟨k + 1, hm⟩ (p i) := Or.inl ⟨i, hi_succ, rfl⟩
      have hplt : (p i).val < k + 1 := Nat.lt_succ_of_le (hp i)
      exact hadj.reachable.trans (ih (p i).val hplt (p i).isLt)

lemma finSuccTree_isTree (n : ℕ) (p : Fin n → Fin (n+1))
    (hp : ∀ i, (p i).val ≤ i.val) : (finSuccTree n p hp).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y =>
    (finSuccTree_reachable_zero n p hp x).trans (finSuccTree_reachable_zero n p hp y).symm⟩, ?_⟩
  have he : Fintype.card (finSuccTree n p hp).edgeSet = n := by
    let f : Fin n → (finSuccTree n p hp).edgeSet := fun i =>
      ⟨s(i.succ, p i), by rw [mem_edgeSet]; exact Or.inl ⟨i, rfl, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j hij
        have hsym := congrArg Subtype.val hij
        simp only [f, Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.succ_inj.mp h1
        · exfalso
          have hki := hp i
          have hkj := hp j
          have hv1 : i.succ.val = (p j).val := congrArg Fin.val h1
          have hv2 : (p i).val = j.succ.val := congrArg Fin.val h2
          simp at hv1 hv2
          omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he
          rcases he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
          · exact ⟨i, rfl⟩
          · exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
    rw [← Fintype.card_of_bijective hf, Fintype.card_fin]
  simp only [Nat.card_eq_fintype_card, he, Fintype.card_fin]

/-! ## 2. An induced copy of a tree on `Fin k` bounds `largestInducedTreeSize` -/

lemma k_le_of_induced_tree_finK {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph (Fin k))
    (hH : H.IsTree) (f : Fin k → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ H.Adj i j) :
    k ≤ largestInducedTreeSize G := by
  classical
  set S : Finset α := Finset.univ.image f with hSdef
  have hcard : S.card = k := by
    rw [hSdef, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hmem : ∀ i : Fin k, f i ∈ (S : Set α) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  let iso : H ≃g G.induce (S : Set α) :=
    { toFun := fun i => ⟨f i, hmem i⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
      left_inv := fun i => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp (hmem i)))
        exact hf hspec.2
      right_inv := fun x => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
        exact Subtype.ext hspec.2
      map_rel_iff' := fun {i j} => hadj i j }
  have hT : (G.induce (S : Set α)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hH_conn_card := SimpleGraph.isTree_iff_connected_and_card.mp hH
    refine ⟨iso.connected_iff.mp hH_conn_card.1, ?_⟩
    have he : Nat.card (G.induce (S : Set α)).edgeSet = Nat.card H.edgeSet := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.mapEdgeSet.symm
    have hv : Nat.card ↥(S : Set α) = Nat.card (Fin k) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.toEquiv.symm
    rw [he, hv]
    exact hH_conn_card.2
  have hle := le_largestInducedTreeSize G hT
  rwa [hcard] at hle

/-- Induced copies of trees on five vertices force `5 ≤ largestInducedTreeSize`. -/
lemma five_le_of_induced_tree_fin5 (G : SimpleGraph α) (H : SimpleGraph (Fin 5))
    (hH : H.IsTree) (f : Fin 5 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ H.Adj i j) :
    5 ≤ largestInducedTreeSize G :=
  k_le_of_induced_tree_finK G H hH f hf hadj

/-! ## 3. The four forbidden 5-trees

All adjacency characterisations are proved by finite case analysis (`decide`),
exactly as for the `Fin 4` trees in `ProofGen.Conjecture199`.
-/

/-! ### 3.1 The path `P₅` -/

private lemma fin5_p5_adj (hp : ∀ i : Fin 4, ((![0, 1, 2, 3] : Fin 4 → Fin 5) i).val ≤ i.val)
    (i j : Fin 5) : (finSuccTree 4 ![0, 1, 2, 3] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4)) := by
  fin_cases i <;> fin_cases j <;> simp only [finSuccTree] <;> decide

/-- `largestInducedTreeSize G ≤ 4` excludes an induced `P₅`. -/
lemma no_induced_p5_of_tree_le_four (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {a b c d e : α} (h5 : Function.Injective ![a, b, c, d, e])
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnae : ¬ G.Adj a e)
    (hnbd : ¬ G.Adj b d) (hnbe : ¬ G.Adj b e) (hnce : ¬ G.Adj c e) : False := by
  let p : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  have hp : ∀ i : Fin 4, (p i).val ≤ i.val := by decide
  have h5le : 5 ≤ largestInducedTreeSize G := by
    refine five_le_of_induced_tree_fin5 G (finSuccTree 4 p hp) (finSuccTree_isTree 4 p hp)
      ![a, b, c, d, e] h5 ?_
    intro i j
    rw [fin5_p5_adj hp i j]
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hnda : ¬ G.Adj d a := fun h => hnad h.symm
    have hnea : ¬ G.Adj e a := fun h => hnae h.symm
    have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
    have hneb : ¬ G.Adj e b := fun h => hnbe h.symm
    have hnec : ¬ G.Adj e c := fun h => hnce h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hde, hde.symm,
            hnac, hnca, hnad, hnda, hnae, hnea, hnbd, hndb, hnbe, hneb, hnce, hnec]
  omega

/-! ### 3.2 The claw `K₁,₄` -/

private lemma fin5_claw_adj (hp : ∀ i : Fin 4, ((![0, 0, 0, 0] : Fin 4 → Fin 5) i).val ≤ i.val)
    (i j : Fin 5) : (finSuccTree 4 ![0, 0, 0, 0] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
       (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 0 ∧ i = 3) ∨ (j = 0 ∧ i = 4)) := by
  fin_cases i <;> fin_cases j <;> simp only [finSuccTree] <;> decide

/-- `largestInducedTreeSize G ≤ 4` excludes an induced claw `K₁,₄`. -/
lemma no_induced_k14_of_tree_le_four (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {x a b c d : α} (h5 : Function.Injective ![x, a, b, c, d])
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c) (hxd : G.Adj x d)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d)
    (hnbc : ¬ G.Adj b c) (hnbd : ¬ G.Adj b d) (hncd : ¬ G.Adj c d) : False := by
  let p : Fin 4 → Fin 5 := ![0, 0, 0, 0]
  have hp : ∀ i : Fin 4, (p i).val ≤ i.val := by decide
  have h5le : 5 ≤ largestInducedTreeSize G := by
    refine five_le_of_induced_tree_fin5 G (finSuccTree 4 p hp) (finSuccTree_isTree 4 p hp)
      ![x, a, b, c, d] h5 ?_
    intro i j
    rw [fin5_claw_adj hp i j]
    have hnba : ¬ G.Adj b a := fun h => hnab h.symm
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hnda : ¬ G.Adj d a := fun h => hnad h.symm
    have hncb : ¬ G.Adj c b := fun h => hnbc h.symm
    have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
    have hndc : ¬ G.Adj d c := fun h => hncd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hxa, hxa.symm, hxb, hxb.symm, hxc, hxc.symm, hxd, hxd.symm,
            hnab, hnba, hnac, hnca, hnad, hnda, hnbc, hncb, hnbd, hndb, hncd, hndc]
  omega

/-! ### 3.3 The fork `T₅` = `P₄` with a pendant at vertex `1` -/

private lemma fin5_t5_adj (hp : ∀ i : Fin 4, ((![0, 1, 2, 1] : Fin 4 → Fin 5) i).val ≤ i.val)
    (i j : Fin 5) : (finSuccTree 4 ![0, 1, 2, 1] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 1 ∧ i = 4)) := by
  fin_cases i <;> fin_cases j <;> simp only [finSuccTree] <;> decide

/-- `largestInducedTreeSize G ≤ 4` excludes an induced fork `T₅`: a vertex of degree 3
whose neighbourhood contains an edge (a `P₄` with a pendant leaf at the second vertex). -/
lemma no_induced_t5_of_tree_le_four (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {s t u v w : α} (h5 : Function.Injective ![s, t, u, v, w])
    (hst : G.Adj s t) (htu : G.Adj t u) (huv : G.Adj u v) (htw : G.Adj t w)
    (hsu : ¬ G.Adj s u) (hsv : ¬ G.Adj s v) (hsw : ¬ G.Adj s w)
    (htv : ¬ G.Adj t v) (huw : ¬ G.Adj u w) (hvw : ¬ G.Adj v w) : False := by
  let p : Fin 4 → Fin 5 := ![0, 1, 2, 1]
  have hp : ∀ i : Fin 4, (p i).val ≤ i.val := by decide
  have h5le : 5 ≤ largestInducedTreeSize G := by
    refine five_le_of_induced_tree_fin5 G (finSuccTree 4 p hp) (finSuccTree_isTree 4 p hp)
      ![s, t, u, v, w] h5 ?_
    intro i j
    rw [fin5_t5_adj hp i j]
    have hts : G.Adj t s := hst.symm
    have hut : G.Adj u t := htu.symm
    have hvu : G.Adj v u := huv.symm
    have hwt : G.Adj w t := htw.symm
    have hus : ¬ G.Adj u s := fun h => hsu h.symm
    have hvs : ¬ G.Adj v s := fun h => hsv h.symm
    have hws : ¬ G.Adj w s := fun h => hsw h.symm
    have hvt : ¬ G.Adj v t := fun h => htv h.symm
    have hwu : ¬ G.Adj w u := fun h => huw h.symm
    have hwv : ¬ G.Adj w v := fun h => hvw h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hst, hts, htu, hut, huv, hvu, htw, hwt,
            hsu, hus, hsv, hvs, hsw, hws, htv, hvt, huw, hwu, hvw, hwv]
  omega

/-! ## 4. General star and double-star bounds -/

/-- The graph induced on a single vertex is a tree. -/
lemma induce_singleton_isTree (G : SimpleGraph α) (x : α) :
    (G.induce (({x} : Finset α) : Set α)).IsTree := by
  haveI : Nonempty ↥(({x} : Finset α) : Set α) := ⟨⟨x, by simp⟩⟩
  haveI : Subsingleton ↥(({x} : Finset α) : Set α) :=
    ⟨fun a b => by
      have ha : a.1 = x := by simpa using a.2
      have hb : b.1 = x := by simpa using b.2
      exact Subtype.ext (ha.trans hb.symm)⟩
  exact SimpleGraph.IsTree.of_subsingleton

/-- A star with leaf set `L` around `x` (leaves pairwise non-adjacent) is an induced tree:
`1 + |L| ≤ largestInducedTreeSize G`. -/
lemma star_le_largestInducedTreeSize (G : SimpleGraph α) {x : α} (L : Finset α)
    (hx : x ∉ L) (hadj : ∀ y ∈ L, G.Adj x y)
    (hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z) :
    1 + L.card ≤ largestInducedTreeSize G := by
  classical
  have key : ∀ L : Finset α, x ∉ L → (∀ y ∈ L, G.Adj x y) →
      (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z) →
      (G.induce ((({x} : Finset α) ∪ L : Finset α) : Set α)).IsTree := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _ _ _
      rw [Finset.union_empty]
      exact induce_singleton_isTree G x
    | insert y L hy ih =>
      intro hxL hadjL hindL
      have hxL' : x ∉ L := fun h => hxL (Finset.mem_insert_of_mem h)
      have hadjL' : ∀ z ∈ L, G.Adj x z := fun z hz => hadjL z (Finset.mem_insert_of_mem hz)
      have hindL' : ∀ z ∈ L, ∀ w ∈ L, z ≠ w → ¬ G.Adj z w :=
        fun z hz w hw hzw =>
          hindL z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw) hzw
      have hT := ih hxL' hadjL' hindL'
      have hyx : y ∉ ({x} : Finset α) ∪ L := by
        intro h
        rcases Finset.mem_union.mp h with h' | h'
        · rw [Finset.mem_singleton] at h'
          rw [h'] at hxL
          exact hxL (Finset.mem_insert_self x L)
        · exact hy h'
      have hset : ({x} : Finset α) ∪ insert y L = insert y ({x} ∪ L) :=
        Finset.union_insert y {x} L
      have hstep := isTree_insert_leaf G hT hyx (t := x) (by simp)
        (hadjL y (Finset.mem_insert_self y L)).symm ?_
      · rw [hset]
        exact hstep
      · intro w hw hyw
        rcases Finset.mem_union.mp hw with hw' | hw'
        · rw [Finset.mem_singleton] at hw'
          subst hw'
          rfl
        · exact absurd hyw
            (hindL y (Finset.mem_insert_self y L) w (Finset.mem_insert_of_mem hw')
              (fun h => hy (h ▸ hw')))
  have hT := key L hx hadj hind
  have hcard : (({x} : Finset α) ∪ L).card = 1 + L.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hx),
      Finset.card_singleton]
  have := le_largestInducedTreeSize G hT
  omega

/-- A double star: centres `u`, `v` joined by an edge, and leaves `L` each adjacent to
exactly one centre and pairwise non-adjacent. Then `2 + |L| ≤ largestInducedTreeSize G`. -/
lemma double_star_le_largestInducedTreeSize (G : SimpleGraph α) {u v : α} (huv : G.Adj u v)
    (L : Finset α) (hu : u ∉ L) (hv : v ∉ L)
    (hne : ∀ x ∈ L, (G.Adj x u ↔ ¬ G.Adj x v))
    (hsome : ∀ x ∈ L, G.Adj x u ∨ G.Adj x v)
    (hind : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ G.Adj x y) :
    2 + L.card ≤ largestInducedTreeSize G := by
  classical
  have key : ∀ L : Finset α, u ∉ L → v ∉ L →
      (∀ x ∈ L, (G.Adj x u ↔ ¬ G.Adj x v)) →
      (∀ x ∈ L, G.Adj x u ∨ G.Adj x v) →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ G.Adj x y) →
      (G.induce ((({u, v} : Finset α) ∪ L : Finset α) : Set α)).IsTree := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _ _ _ _ _
      rw [Finset.union_empty]
      have hcoe : (({u, v} : Finset α) : Set α) = ({u, v} : Set α) := by simp
      rw [hcoe]
      exact induced_pair_isTree G huv
    | insert y L hy ih =>
      intro huL hvL hneL hsomeL hindL
      have huL' : u ∉ L := fun h => huL (Finset.mem_insert_of_mem h)
      have hvL' : v ∉ L := fun h => hvL (Finset.mem_insert_of_mem h)
      have hneL' : ∀ x ∈ L, (G.Adj x u ↔ ¬ G.Adj x v) :=
        fun x hx => hneL x (Finset.mem_insert_of_mem hx)
      have hsomeL' : ∀ x ∈ L, G.Adj x u ∨ G.Adj x v :=
        fun x hx => hsomeL x (Finset.mem_insert_of_mem hx)
      have hindL' : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ G.Adj x y :=
        fun x hx y hy =>
          hindL x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hT := ih huL' hvL' hneL' hsomeL' hindL'
      have hyu : y ∉ ({u, v} : Finset α) ∪ L := by
        intro h
        rcases Finset.mem_union.mp h with h' | h'
        · rcases Finset.mem_insert.mp h' with h'' | h''
          · rw [h''] at huL
            exact huL (Finset.mem_insert_self u L)
          · rw [Finset.mem_singleton] at h''
            rw [h''] at hvL
            exact hvL (Finset.mem_insert_self v L)
        · exact hy h'
      have hymem : y ∈ insert y L := Finset.mem_insert_self y L
      have hset : ({u, v} : Finset α) ∪ insert y L = insert y ({u, v} ∪ L) :=
        Finset.union_insert y {u, v} L
      rcases hsomeL y hymem with hay | hby
      · have hstep := isTree_insert_leaf G hT hyu (t := u) (by simp) hay ?_
        · rw [hset]
          exact hstep
        · intro w hw hyw
          rcases Finset.mem_union.mp hw with hw' | hw'
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · rfl
            · rw [Finset.mem_singleton] at hw''
              subst hw''
              exact absurd hyw ((hneL y hymem).mp hay)
          · exact absurd hyw
              (hindL y hymem w (Finset.mem_insert_of_mem hw') (fun h => hy (h ▸ hw')))
      · have hstep := isTree_insert_leaf G hT hyu (t := v) (by simp) hby ?_
        · rw [hset]
          exact hstep
        · intro w hw hyw
          rcases Finset.mem_union.mp hw with hw' | hw'
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · exfalso
              exact ((hneL y hymem).mp hyw) hby
            · rw [Finset.mem_singleton] at hw''
              subst hw''
              rfl
          · exact absurd hyw
              (hindL y hymem w (Finset.mem_insert_of_mem hw') (fun h => hy (h ▸ hw')))
  have hT := key L hu hv hne hsome hind
  have hcard : (({u, v} : Finset α) ∪ L).card = 2 + L.card := by
    have hdisj : Disjoint ({u, v} : Finset α) L := by
      rw [Finset.disjoint_left]
      intro x hx hxL
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu hxL
      · rw [Finset.mem_singleton] at hx'
        exact hv (hx' ▸ hxL)
    have h2 : ({u, v} : Finset α).card = 2 := by
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact huv.ne),
        Finset.card_singleton]
    rw [Finset.card_union_of_disjoint hdisj, h2]
  have := le_largestInducedTreeSize G hT
  omega

/-! ### 4.1 The double star on five vertices -/

private lemma fin5_dstar_adj (hp : ∀ i : Fin 4, ((![0, 0, 1, 1] : Fin 4 → Fin 5) i).val ≤ i.val)
    (i j : Fin 5) : (finSuccTree 4 ![0, 0, 1, 1] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
       (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨ (j = 1 ∧ i = 4)) := by
  fin_cases i <;> fin_cases j <;> simp only [finSuccTree] <;> decide

/-- `largestInducedTreeSize G ≤ 4` excludes the double star on five vertices with one
leaf at `u` and two leaves at `v`. -/
lemma no_induced_double_star_five (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {u v x y z : α} (h5 : Function.Injective ![u, v, x, y, z])
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxv : ¬ G.Adj x v) (hyu : ¬ G.Adj y u) (hzu : ¬ G.Adj z u)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) : False := by
  let p : Fin 4 → Fin 5 := ![0, 0, 1, 1]
  have hp : ∀ i : Fin 4, (p i).val ≤ i.val := by decide
  have h5le : 5 ≤ largestInducedTreeSize G := by
    refine five_le_of_induced_tree_fin5 G (finSuccTree 4 p hp) (finSuccTree_isTree 4 p hp)
      ![u, v, x, y, z] h5 ?_
    intro i j
    rw [fin5_dstar_adj hp i j]
    have hvu : G.Adj v u := huv.symm
    have hxu : G.Adj x u := hux.symm
    have hyv : G.Adj y v := hvy.symm
    have hzv : G.Adj z v := hvz.symm
    have hvx : ¬ G.Adj v x := fun h => hxv h.symm
    have huy : ¬ G.Adj u y := fun h => hyu h.symm
    have huz : ¬ G.Adj u z := fun h => hzu h.symm
    have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    have hzx : ¬ G.Adj z x := fun h => hxz h.symm
    have hzy : ¬ G.Adj z y := fun h => hyz h.symm
    fin_cases i <;> fin_cases j <;>
      simp [huv, hvu, hux, hxu, hvy, hyv, hvz, hzv,
            hxv, hvx, hyu, huy, hzu, huz, hxy, hyx, hxz, hzx, hyz, hzy]
  omega

/-! ## 5. Two-connectivity consequences -/

section Kappa

variable {G : SimpleGraph α}

/-- A separator with nonempty complement has at least two vertices in a 2-connected graph. -/
lemma two_le_card_of_separator (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ vertexConnectivity G) {S : Finset α}
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected) : 2 ≤ S.card := by
  classical
  unfold vertexConnectivity at hκ
  rw [ite_eq_left hconn] at hκ
  have hmem : S.card ∈ {k : ℕ | ∃ T : Finset α, T.card = k ∧
      (¬ (G.induce (T : Set α)ᶜ).Connected ∨ T.card = Fintype.card α - 1)} :=
    ⟨S, rfl, Or.inl hsep⟩
  have := Nat.sInf_le hmem
  omega

/-- Usable form of `κ(G) ≥ 2`: deleting any single vertex keeps `G` connected. -/
lemma connected_induce_compl_singleton (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ vertexConnectivity G) (x : α) :
    (G.induce ({x}ᶜ : Set α)).Connected := by
  classical
  unfold vertexConnectivity at hκ
  rw [ite_eq_left hconn] at hκ
  by_contra h
  have hcoe : (({x} : Finset α) : Set α) = {x} := by simp
  have hmem : (1 : ℕ) ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} := by
    refine ⟨{x}, rfl, ?_⟩
    left
    rw [hcoe]
    exact h
  have := Nat.sInf_le hmem
  omega

/-- `κ(G) ≥ 2` forces at least three vertices. -/
lemma three_le_card_of_two_le_kappa {G : SimpleGraph α} (hκ : 2 ≤ vertexConnectivity G) :
    3 ≤ Fintype.card α := by
  classical
  by_contra hcard
  have hconn : G.Connected := by
    by_contra hc
    unfold vertexConnectivity at hκ
    rw [ite_eq_right hc] at hκ
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
    (n := Fintype.card α - 1) (by simp)
  unfold vertexConnectivity at hκ
  rw [ite_eq_left hconn] at hκ
  have hmem : S.card ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} :=
    ⟨S, rfl, Or.inr hS⟩
  have := Nat.sInf_le hmem
  omega

end Kappa

/-! ## 6. Components of `G - S` and attachments -/

section Components

variable {G : SimpleGraph α} {S : Finset α}

/-- The connected components of `G - S`. -/
abbrev SubComp (G : SimpleGraph α) (S : Finset α) : Type _ :=
  (G.induce ((S : Set α)ᶜ)).ConnectedComponent

/-- `s` has a neighbour in the component `C` of `G - S`. -/
def touch (G : SimpleGraph α) (S : Finset α) (s : α) (C : SubComp G S) : Prop :=
  ∃ x : ↥((S : Set α)ᶜ), x ∈ C ∧ G.Adj s (x : α)

/-- The number of components of `G - S` attached to `s`. -/
noncomputable def attachDeg (G : SimpleGraph α) (S : Finset α) (s : α) : ℕ := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  exact (Finset.univ.filter (fun C : SubComp G S => touch G S s C)).card

/-- Vertices in different components of `G - S` are not adjacent. -/
lemma not_adj_of_mem_ne {C C' : SubComp G S} (h : C ≠ C')
    {x y : ↥((S : Set α)ᶜ)} (hx : x ∈ C) (hy : y ∈ C') :
    ¬ G.Adj (x : α) (y : α) := by
  intro hadj
  have hadj' : (G.induce ((S : Set α)ᶜ)).Adj x y := hadj
  have hmk := ConnectedComponent.connectedComponentMk_eq_of_adj (G := G.induce ((S : Set α)ᶜ)) hadj'
  have hx' : (G.induce ((S : Set α)ᶜ)).connectedComponentMk x = C :=
    (ConnectedComponent.mem_supp_iff C x).mp hx
  have hy' : (G.induce ((S : Set α)ᶜ)).connectedComponentMk y = C' :=
    (ConnectedComponent.mem_supp_iff C' y).mp hy
  exact h (hx'.symm.trans (hmk.trans hy'))

/-- An injective 5-tuple from 10 pairwise inequalities. -/
lemma injective_five {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Four distinct components attached to one vertex force an induced `K₁,₄`. -/
lemma false_of_four_touch (G : SimpleGraph α) (S : Finset α) {s : α} (hs : s ∈ S)
    (ht : largestInducedTreeSize G ≤ 4) {C1 C2 C3 C4 : SubComp G S}
    (h12 : C1 ≠ C2) (h13 : C1 ≠ C3) (h14 : C1 ≠ C4)
    (h23 : C2 ≠ C3) (h24 : C2 ≠ C4) (h34 : C3 ≠ C4)
    (h1 : touch G S s C1) (h2 : touch G S s C2) (h3 : touch G S s C3) (h4 : touch G S s C4) :
    False := by
  obtain ⟨x1, hx1, hax1⟩ := h1
  obtain ⟨x2, hx2, hax2⟩ := h2
  obtain ⟨x3, hx3, hax3⟩ := h3
  obtain ⟨x4, hx4, hax4⟩ := h4
  have hmk1 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk x1 = C1 :=
    (ConnectedComponent.mem_supp_iff C1 x1).mp hx1
  have hmk2 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk x2 = C2 :=
    (ConnectedComponent.mem_supp_iff C2 x2).mp hx2
  have hmk3 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk x3 = C3 :=
    (ConnectedComponent.mem_supp_iff C3 x3).mp hx3
  have hmk4 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk x4 = C4 :=
    (ConnectedComponent.mem_supp_iff C4 x4).mp hx4
  have hsx : ∀ x : ↥((S : Set α)ᶜ), s ≠ (x : α) := fun x h => x.2 (h ▸ hs)
  have hx12 : (x1 : α) ≠ (x2 : α) := fun h => h12 (by
    rw [← hmk1, ← hmk2]
    exact congrArg _ (Subtype.ext h))
  have hx13 : (x1 : α) ≠ (x3 : α) := fun h => h13 (by
    rw [← hmk1, ← hmk3]
    exact congrArg _ (Subtype.ext h))
  have hx14 : (x1 : α) ≠ (x4 : α) := fun h => h14 (by
    rw [← hmk1, ← hmk4]
    exact congrArg _ (Subtype.ext h))
  have hx23 : (x2 : α) ≠ (x3 : α) := fun h => h23 (by
    rw [← hmk2, ← hmk3]
    exact congrArg _ (Subtype.ext h))
  have hx24 : (x2 : α) ≠ (x4 : α) := fun h => h24 (by
    rw [← hmk2, ← hmk4]
    exact congrArg _ (Subtype.ext h))
  have hx34 : (x3 : α) ≠ (x4 : α) := fun h => h34 (by
    rw [← hmk3, ← hmk4]
    exact congrArg _ (Subtype.ext h))
  exact no_induced_k14_of_tree_le_four G ht
    (injective_five (hsx x1) (hsx x2) (hsx x3) (hsx x4)
      hx12 hx13 hx14 hx23 hx24 hx34)
    hax1 hax2 hax3 hax4
    (not_adj_of_mem_ne h12 hx1 hx2) (not_adj_of_mem_ne h13 hx1 hx3)
    (not_adj_of_mem_ne h14 hx1 hx4) (not_adj_of_mem_ne h23 hx2 hx3)
    (not_adj_of_mem_ne h24 hx2 hx4) (not_adj_of_mem_ne h34 hx3 hx4)

/-- Each vertex of `S` has neighbours in at most three components of `G - S`. -/
lemma attachDeg_le_three (G : SimpleGraph α) (S : Finset α) {s : α} (hs : s ∈ S)
    (ht : largestInducedTreeSize G ≤ 4) : attachDeg G S s ≤ 3 := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  by_contra h
  have h4 : 4 ≤ (Finset.univ.filter (fun C : SubComp G S => touch G S s C)).card := by
    unfold attachDeg at h
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  rw [Finset.card_eq_four] at hTcard
  obtain ⟨C1, C2, C3, C4, h12, h13, h14, h23, h24, h34, rfl⟩ := hTcard
  have ht1 : touch G S s C1 := (Finset.mem_filter.mp (hTsub (by simp))).2
  have ht2 : touch G S s C2 := (Finset.mem_filter.mp (hTsub (by simp))).2
  have ht3 : touch G S s C3 := (Finset.mem_filter.mp (hTsub (by simp))).2
  have ht4 : touch G S s C4 := (Finset.mem_filter.mp (hTsub (by simp))).2
  exact false_of_four_touch G S hs ht h12 h13 h14 h23 h24 h34 ht1 ht2 ht3 ht4

end Components

/-! ## 7. Attach sets -/

section Attach

variable {G : SimpleGraph α} {S : Finset α}

/-- The finitely many components of `G - S` touched by `s`. -/
noncomputable def attachSet (G : SimpleGraph α) (S : Finset α) (s : α) : Finset (SubComp G S) := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  exact Finset.univ.filter (fun C => touch G S s C)

lemma attachDeg_eq_attachSet_card (G : SimpleGraph α) (S : Finset α) (s : α) :
    attachDeg G S s = (attachSet G S s).card := by
  classical
  unfold attachDeg attachSet
  rfl

lemma mem_attachSet {s : α} {C : SubComp G S} :
    C ∈ attachSet G S s ↔ touch G S s C := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  simp [attachSet]

lemma touch_of_adj_mem {s : α} {C : SubComp G S} {x : ↥((S : Set α)ᶜ)}
    (hx : x ∈ C) (h : G.Adj s (x : α)) : touch G S s C := ⟨x, hx, h⟩

/-- The vertices of `S` touching the component `C` of `G - S`. -/
noncomputable def touchSet (G : SimpleGraph α) (S : Finset α) (C : SubComp G S) : Finset α := by
  classical
  exact S.filter (fun s => touch G S s C)

lemma mem_touchSet {s : α} {C : SubComp G S} :
    s ∈ touchSet G S C ↔ s ∈ S ∧ touch G S s C := by
  classical
  simp [touchSet]

end Attach

/-! ## 8. Every component touches at least two vertices of `S` -/

section TwoTouch

variable {G : SimpleGraph α} {S : Finset α} {C : SubComp G S}

/-- A walk starting in the component `C` of `G - S` which avoids every vertex of `S`
touching `C` stays in `C`. -/
lemma comp_mem_of_walk_avoid {a b : α}
    (ha : a ∉ S) (hC : (⟨a, ha⟩ : ↥((S : Set α)ᶜ)) ∈ C) (w : G.Walk a b)
    (hbad : ∀ z ∈ S, z ∈ w.support → touch G S z C → False) (hb : b ∉ S) :
    (⟨b, hb⟩ : ↥((S : Set α)ᶜ)) ∈ C := by
  induction w with
  | nil => exact hC
  | @cons u v w h_ac w' ih =>
    have hc : v ∉ S := by
      intro hcS
      exact hbad v hcS (by rw [Walk.support_cons]; exact List.mem_cons_of_mem u (Walk.start_mem_support w'))
        ⟨⟨u, ha⟩, hC, h_ac.symm⟩
    have hcC : (⟨v, hc⟩ : ↥((S : Set α)ᶜ)) ∈ C :=
      ConnectedComponent.mem_supp_of_adj_mem_supp C hC h_ac
    exact ih hc hcC (fun z hzS hzw hzt =>
      hbad z hzS (by rw [Walk.support_cons]; exact List.mem_cons_of_mem u hzw) hzt) hb

/-- If `G - S` has at least two components, every component touches `S` in at least
two vertices (2-connectivity). -/
lemma two_le_card_filter_touch (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) {S : Finset α}
    (hc : 2 ≤ Nat.card (SubComp G S)) (C : SubComp G S) :
    2 ≤ (touchSet G S C).card := by
  classical
  rcases Nat.lt_or_ge ((touchSet G S C).card) 2 with hlt | hge
  · exfalso
    have hle1 : (touchSet G S C).card ≤ 1 := by omega
    have h2 : 1 < Nat.card (SubComp G S) := by omega
    letI := Fintype.ofFinite (SubComp G S)
    have h2' : 1 < Fintype.card (SubComp G S) := by rwa [Nat.card_eq_fintype_card] at h2
    obtain ⟨C', hC'⟩ := Fintype.exists_ne_of_one_lt_card h2' C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨y, hy⟩ := C'.nonempty_supp
    have hxS : (x : α) ∉ S := x.2
    have hyS : (y : α) ∉ S := y.2
    obtain ⟨w⟩ : Nonempty (G.Walk (x : α) (y : α)) := hconn.preconnected x.val y.val
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hfilter : touchSet G S C = ∅ := Finset.card_eq_zero.mp h0
      have hbad : ∀ z ∈ S, z ∈ w.support → touch G S z C → False := by
        intro z hzS _ hzt
        have hz : z ∈ touchSet G S C := (mem_touchSet).mpr ⟨hzS, hzt⟩
        rw [hfilter] at hz
        exact absurd hz (Finset.notMem_empty z)
      have hyC := comp_mem_of_walk_avoid hxS hx w hbad hyS
      have hy' : (⟨(y : α), hyS⟩ : ↥((S : Set α)ᶜ)) = y := Subtype.ext rfl
      rw [hy'] at hyC
      exact hC' (ConnectedComponent.eq_of_common_vertex hy hyC)
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
      have hs_mem : s ∈ touchSet G S C := by
        rw [hs]; exact Finset.mem_singleton_self s
      have hsS : s ∈ S := (mem_touchSet.mp hs_mem).1
      have huniq : ∀ t ∈ S, touch G S t C → t = s := by
        intro t htS htt
        have htm : t ∈ touchSet G S C := (mem_touchSet).mpr ⟨htS, htt⟩
        rw [hs] at htm
        simpa using htm
      have hconn' : (G.induce ({s}ᶜ : Set α)).Connected :=
        connected_induce_compl_singleton G hconn hκ s
      have hx's : (x : α) ≠ s := fun h => hxS (h ▸ hsS)
      have hy's : (y : α) ≠ s := fun h => hyS (h ▸ hsS)
      let x' : ↥({s}ᶜ : Set α) := ⟨x.val, by simpa [Set.mem_compl_iff] using hx's⟩
      let y' : ↥({s}ᶜ : Set α) := ⟨y.val, by simpa [Set.mem_compl_iff] using hy's⟩
      obtain ⟨w'⟩ : Nonempty ((G.induce ({s}ᶜ)).Walk x' y') := hconn'.preconnected x' y'
      let φ : G.induce ({s}ᶜ : Set α) →g G :=
        { toFun := Subtype.val
          map_rel' := fun {_ _} h => h }
      let w₂ : G.Walk (x : α) (y : α) := w'.map φ
      have hsupp : s ∉ w₂.support := by
        have hw₂ : w₂ = w'.map φ := rfl
        rw [hw₂, Walk.support_map]
        intro hmem
        obtain ⟨v, _, hvs⟩ := List.mem_map.mp hmem
        have hv : (v : α) ∈ ({s}ᶜ : Set α) := v.2
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
        exact hv hvs
      have hbad : ∀ z ∈ S, z ∈ w₂.support → touch G S z C → False := by
        intro z hzS hzw hzt
        have hzs : z = s := huniq z hzS hzt
        exact hsupp (hzs ▸ hzw)
      have hyC := comp_mem_of_walk_avoid hxS hx w₂ hbad hyS
      have hy' : (⟨(y : α), hyS⟩ : ↥((S : Set α)ᶜ)) = y := Subtype.ext rfl
      rw [hy'] at hyC
      exact hC' (ConnectedComponent.eq_of_common_vertex hy hyC)
  · exact hge

/-- The attachment double count: `2 * c(G - S) ≤ ∑_{s ∈ S} attachDeg s`. -/
lemma two_mul_card_le_sum_attachDeg (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) {S : Finset α}
    (hc : 2 ≤ Nat.card (SubComp G S)) :
    2 * Nat.card (SubComp G S) ≤ ∑ s ∈ S, attachDeg G S s := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  have htwo : ∀ C : SubComp G S, 2 ≤ (touchSet G S C).card :=
    fun C => two_le_card_filter_touch G hconn hκ hc C
  have h2c : (∑ _C : SubComp G S, 2) = 2 * Nat.card (SubComp G S) := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
  rw [← h2c]
  calc ∑ _C : SubComp G S, 2
      ≤ ∑ C : SubComp G S, (touchSet G S C).card :=
        Finset.sum_le_sum (fun C _ => htwo C)
    _ = ∑ C : SubComp G S, ∑ s ∈ S, (if touch G S s C then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro C _
        rw [touchSet, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ s ∈ S, ∑ C : SubComp G S, (if touch G S s C then 1 else 0) := Finset.sum_comm
    _ = ∑ s ∈ S, attachDeg G S s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [attachDeg_eq_attachSet_card, attachSet, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- If `S` violates the toughness bound (`|S| + 2 ≤ c(G - S)`), then `|S| ≥ 4`. -/
lemma four_le_card_of_bad (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) {S : Finset α}
    (hbad : S.card + 2 ≤ Nat.card (SubComp G S)) : 4 ≤ S.card := by
  classical
  have hc : 2 ≤ Nat.card (SubComp G S) := by omega
  have hsum := two_mul_card_le_sum_attachDeg G hconn hκ hc
  have hsum3 : ∑ s ∈ S, attachDeg G S s ≤ 3 * S.card := by
    have h3 : ∑ s ∈ S, attachDeg G S s ≤ ∑ _s ∈ S, 3 :=
      Finset.sum_le_sum (fun s hs => attachDeg_le_three G S hs ht)
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h3
  omega

end TwoTouch

/-! ## 9. Components attached to a vertex of degree three are cliques in its neighbourhood -/

section Clique

variable {G : SimpleGraph α} {S : Finset α}

/-- A vertex of `G - S` is never equal to a vertex of `S`. -/
lemma ne_coe_of_mem_comp_of_mem_S {s : α} (hs : s ∈ S) {x : ↥((S : Set α)ᶜ)}
    {C : SubComp G S} (_hx : x ∈ C) : (x : α) ≠ s :=
  fun h => x.2 (h.symm ▸ hs)

/-- Vertices of two different components of `G - S` are distinct. -/
lemma ne_coe_of_mem_of_mem_of_ne {C C' : SubComp G S} (h : C ≠ C')
    {x y : ↥((S : Set α)ᶜ)} (hx : x ∈ C) (hy : y ∈ C') : (x : α) ≠ (y : α) :=
  fun hxy => h (ConnectedComponent.eq_of_common_vertex hx (Subtype.ext hxy.symm ▸ hy))

/-- A component meeting a set of components and one missing it are different. -/
lemma comp_ne_of_mem_of_notMem {C C' : SubComp G S} {A : Finset (SubComp G S)}
    (hC' : C' ∈ A) (hC : C ∉ A) : C ≠ C' :=
  fun h => hC (h ▸ hC')

/-- Inside a component `C`, between a vertex adjacent to `s` and one that is not, there is
an edge `a - b` with `b` adjacent to `s` and `a` not adjacent to `s`. -/
lemma exists_adj_of_mem_not_adj {s : α} {C : SubComp G S} :
    ∀ {x b : ↥((S : Set α)ᶜ)}, x ∈ C → b ∈ C → G.Adj s (b : α) → ¬ G.Adj s (x : α) →
    ∃ a b' : ↥((S : Set α)ᶜ), a ∈ C ∧ b' ∈ C ∧ (G.induce ((S : Set α)ᶜ)).Adj a b' ∧
      G.Adj s (b' : α) ∧ ¬ G.Adj s (a : α) := by
  intro x b hx hb hsb hnsx
  have hreach : (G.induce ((S : Set α)ᶜ)).Reachable b x :=
    ConnectedComponent.reachable_of_mem_supp C hb hx
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  clear hreach hp
  induction p with
  | nil => exact absurd hsb hnsx
  | @cons b' v _ h_bv p' ih =>
    by_cases hsv : G.Adj s (v : α)
    · have hvC : v ∈ C := ConnectedComponent.mem_supp_of_adj_mem_supp C hb h_bv
      exact ih hx hvC hsv hnsx
    · exact ⟨v, b', ConnectedComponent.mem_supp_of_adj_mem_supp C hb h_bv, hb, h_bv.symm, hsb, hsv⟩

/-- If `s` touches exactly three components, then every vertex of every component touched
by `s` is adjacent to `s` (otherwise an induced `T₅` arises). -/
lemma clique_of_attachDeg_three (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 4) {S : Finset α} {s : α} (hs : s ∈ S)
    (h3 : attachDeg G S s = 3) {C : SubComp G S} (hC : C ∈ attachSet G S s)
    {x : ↥((S : Set α)ᶜ)} (hx : x ∈ C) : G.Adj s (x : α) := by
  classical
  by_contra hnsx
  obtain ⟨y, hy, hsy⟩ := mem_attachSet.mp hC
  obtain ⟨a, b, ha, hb, hab, hsb, hnsa⟩ := exists_adj_of_mem_not_adj hx hy hsy hnsx
  have hcard : (attachSet G S s).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3
  have herase : ((attachSet G S s).erase C).card = 2 := by
    rw [Finset.card_erase_of_mem hC, hcard]
  obtain ⟨C₂, C₃, h23, hC23⟩ := Finset.card_eq_two.mp herase
  have hC2' : C₂ ∈ (attachSet G S s).erase C := hC23.symm ▸ Finset.mem_insert_self C₂ {C₃}
  have hC3' : C₃ ∈ (attachSet G S s).erase C :=
    hC23.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₃)
  have hC2 : C₂ ∈ attachSet G S s := Finset.mem_of_mem_erase hC2'
  have hC3 : C₃ ∈ attachSet G S s := Finset.mem_of_mem_erase hC3'
  have hC2ne : C₂ ≠ C := (Finset.mem_erase.mp hC2').1
  have hC3ne : C₃ ≠ C := (Finset.mem_erase.mp hC3').1
  obtain ⟨z₂, hz₂, hsz₂⟩ := mem_attachSet.mp hC2
  obtain ⟨z₃, hz₃, hsz₃⟩ := mem_attachSet.mp hC3
  have h5 : Function.Injective ![(z₂ : α), s, b, a, z₃] :=
    injective_five
      (ne_coe_of_mem_comp_of_mem_S hs hz₂)
      (ne_coe_of_mem_of_mem_of_ne hC2ne hz₂ hb)
      (ne_coe_of_mem_of_mem_of_ne hC2ne hz₂ ha)
      (ne_coe_of_mem_of_mem_of_ne h23 hz₂ hz₃)
      (ne_coe_of_mem_comp_of_mem_S hs hb).symm
      (ne_coe_of_mem_comp_of_mem_S hs ha).symm
      (ne_coe_of_mem_comp_of_mem_S hs hz₃).symm
      (fun h => hnsa (h ▸ hsb))
      (ne_coe_of_mem_of_mem_of_ne hC3ne hz₃ hb).symm
      (ne_coe_of_mem_of_mem_of_ne hC3ne hz₃ ha).symm
  exact no_induced_t5_of_tree_le_four G ht h5 hsz₂.symm hsb hab.symm hsz₃
    (not_adj_of_mem_ne hC2ne hz₂ hb) (not_adj_of_mem_ne hC2ne hz₂ ha)
    (not_adj_of_mem_ne h23 hz₂ hz₃) hnsa (not_adj_of_mem_ne hC3ne.symm hb hz₃)
    (not_adj_of_mem_ne hC3ne.symm ha hz₃)

end Clique

/-! ## 10. The triple-intersection lemma -/

section TripleInter

variable {G : SimpleGraph α} {S : Finset α}

/-- `A s ∩ A t`, as a `Finset` of components. -/
noncomputable def attachInter (G : SimpleGraph α) (S : Finset α) (s t : α) :
    Finset (SubComp G S) := by
  classical
  exact attachSet G S s ∩ attachSet G S t

/-- `A s \ A t`, as a `Finset` of components. -/
noncomputable def attachDiff (G : SimpleGraph α) (S : Finset α) (s t : α) :
    Finset (SubComp G S) := by
  classical
  exact attachSet G S s \ attachSet G S t



/-- If `s` has three attached components, `t` shares `C₁` with `s` and has another
component `C₄` not attached to `s`, while `s` has two further components `C₂, C₃` not
attached to `t`, then `G` has an induced `P₅` or `T₅`. -/
lemma false_of_attach_inter (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {s t : α} (hs : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (h3 : attachDeg G S s = 3)
    {C1 C2 C3 C4 : SubComp G S}
    (hC1s : C1 ∈ attachSet G S s) (hC1t : C1 ∈ attachSet G S t)
    (hC4t : C4 ∈ attachSet G S t) (hC4s : C4 ∉ attachSet G S s)
    (hC2s : C2 ∈ attachSet G S s) (hC2t : C2 ∉ attachSet G S t)
    (hC3s : C3 ∈ attachSet G S s) (hC3t : C3 ∉ attachSet G S t)
    (h23 : C2 ≠ C3) : False := by
  classical
  obtain ⟨x1, hx1, htx1⟩ := mem_attachSet.mp hC1t
  have hsx1 : G.Adj s (x1 : α) := clique_of_attachDeg_three G ht hs h3 hC1s hx1
  obtain ⟨x4, hx4, htx4⟩ := mem_attachSet.mp hC4t
  obtain ⟨x2, hx2, hsx2⟩ := mem_attachSet.mp hC2s
  obtain ⟨x3, hx3, hsx3⟩ := mem_attachSet.mp hC3s
  have h12 : C1 ≠ C2 := fun h => hC2t (h ▸ hC1t)
  have h13 : C1 ≠ C3 := fun h => hC3t (h ▸ hC1t)
  have h14 : C1 ≠ C4 := fun h => hC4s (h ▸ hC1s)
  have h24 : C2 ≠ C4 := fun h => hC4s (h ▸ hC2s)
  have h34 : C3 ≠ C4 := fun h => hC4s (h ▸ hC3s)
  by_cases hstAdj : G.Adj s t
  · have h5 : Function.Injective ![(x2 : α), s, t, x4, x3] :=
      injective_five
        (ne_coe_of_mem_comp_of_mem_S hs hx2)
        (ne_coe_of_mem_comp_of_mem_S htS hx2)
        (ne_coe_of_mem_of_mem_of_ne h24 hx2 hx4)
        (ne_coe_of_mem_of_mem_of_ne h23 hx2 hx3)
        hst
        (ne_coe_of_mem_comp_of_mem_S hs hx4).symm
        (ne_coe_of_mem_comp_of_mem_S hs hx3).symm
        (ne_coe_of_mem_comp_of_mem_S htS hx4).symm
        (ne_coe_of_mem_comp_of_mem_S htS hx3).symm
        (ne_coe_of_mem_of_mem_of_ne h34.symm hx4 hx3)
    exact no_induced_t5_of_tree_le_four G ht h5 hsx2.symm hstAdj htx4 hsx3
      (fun h => hC2t (mem_attachSet.mpr (touch_of_adj_mem hx2 h.symm)))
      (not_adj_of_mem_ne h24 hx2 hx4)
      (not_adj_of_mem_ne h23 hx2 hx3)
      (fun h => hC4s (mem_attachSet.mpr (touch_of_adj_mem hx4 h)))
      (fun h => hC3t (mem_attachSet.mpr (touch_of_adj_mem hx3 h)))
      (not_adj_of_mem_ne h34.symm hx4 hx3)
  · have h5 : Function.Injective ![(x2 : α), s, x1, t, x4] :=
      injective_five
        (ne_coe_of_mem_comp_of_mem_S hs hx2)
        (ne_coe_of_mem_of_mem_of_ne h12.symm hx2 hx1)
        (ne_coe_of_mem_comp_of_mem_S htS hx2)
        (ne_coe_of_mem_of_mem_of_ne h24 hx2 hx4)
        (ne_coe_of_mem_comp_of_mem_S hs hx1).symm
        hst
        (ne_coe_of_mem_comp_of_mem_S hs hx4).symm
        (ne_coe_of_mem_comp_of_mem_S htS hx1)
        (ne_coe_of_mem_of_mem_of_ne h14 hx1 hx4)
        (ne_coe_of_mem_comp_of_mem_S htS hx4).symm
    exact no_induced_p5_of_tree_le_four G ht h5 hsx2.symm hsx1 htx1.symm htx4
      (not_adj_of_mem_ne h12.symm hx2 hx1)
      (fun h => hC2t (mem_attachSet.mpr (touch_of_adj_mem hx2 h.symm)))
      (not_adj_of_mem_ne h24 hx2 hx4) hstAdj
      (fun h => hC4s (mem_attachSet.mpr (touch_of_adj_mem hx4 h)))
      (not_adj_of_mem_ne h14 hx1 hx4)

/-- Key pair-intersection property: if `s` has three attached components and shares one
with `t`, then `A t ⊆ A s` or `A s \ A t` is a singleton. -/
lemma attach_subset_or_card_sdiff_le_one (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 4) {s t : α}
    (hs : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (h3 : attachDeg G S s = 3)
    (hinter : (attachInter G S s t).Nonempty) :
    attachSet G S t ⊆ attachSet G S s ∨ (attachDiff G S s t).card ≤ 1 := by
  classical
  change attachSet G S t ⊆ attachSet G S s ∨ (attachSet G S s \ attachSet G S t).card ≤ 1
  change (attachSet G S s ∩ attachSet G S t).Nonempty at hinter
  by_contra h
  push Not at h
  obtain ⟨hnotsub, hdiff⟩ := h
  have hC4ne : (attachSet G S t \ attachSet G S s).Nonempty := Finset.sdiff_nonempty.mpr hnotsub
  obtain ⟨C1, hC1⟩ := hinter
  have hC1s : C1 ∈ attachSet G S s := (Finset.mem_inter.mp hC1).1
  have hC1t : C1 ∈ attachSet G S t := (Finset.mem_inter.mp hC1).2
  obtain ⟨C4, hC4⟩ := hC4ne
  have hC4t : C4 ∈ attachSet G S t := (Finset.mem_sdiff.mp hC4).1
  have hC4s : C4 ∉ attachSet G S s := (Finset.mem_sdiff.mp hC4).2
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := attachSet G S s \ attachSet G S t) hdiff
  rw [Finset.card_eq_two] at hTcard
  obtain ⟨C2, C3, h23, hTeq⟩ := hTcard
  have hC2 : C2 ∈ attachSet G S s \ attachSet G S t :=
    hTsub (hTeq.symm ▸ Finset.mem_insert_self _ _)
  have hC3 : C3 ∈ attachSet G S s \ attachSet G S t :=
    hTsub (hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact false_of_attach_inter G ht hs htS hst h3 hC1s hC1t hC4t hC4s
    (Finset.mem_sdiff.mp hC2).1 (Finset.mem_sdiff.mp hC2).2
    (Finset.mem_sdiff.mp hC3).1 (Finset.mem_sdiff.mp hC3).2 h23

/-- Two degree-three vertices never share exactly one component. -/
lemma inter_card_ne_one_of_three (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 4) {s t : α}
    (hs : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (h3s : attachDeg G S s = 3) (h3t : attachDeg G S t = 3) :
    (attachInter G S s t).card ≠ 1 := by
  classical
  change (attachSet G S s ∩ attachSet G S t).card ≠ 1
  intro h1
  have hAs : (attachSet G S s).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3s
  have hAt : (attachSet G S t).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3t
  have hne : (attachSet G S s ∩ attachSet G S t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0] at h1
    simp at h1
  have hnotsub : ¬ attachSet G S t ⊆ attachSet G S s := by
    intro hsub
    have heq : attachSet G S s ∩ attachSet G S t = attachSet G S t :=
      Finset.inter_eq_right.mpr hsub
    rw [heq, hAt] at h1
    omega
  have hdiff : 2 ≤ (attachSet G S s \ attachSet G S t).card := by
    rw [Finset.card_sdiff, Finset.inter_comm (attachSet G S t) (attachSet G S s), h1, hAs]
  rcases attach_subset_or_card_sdiff_le_one G ht hs htS hst h3s hne with h | h
  · exact hnotsub h
  · change (attachSet G S s \ attachSet G S t).card ≤ 1 at h
    omega

/-- A degree-three vertex with a shared component absorbs any vertex of attachment
degree at most two. -/
lemma attach_subset_of_inter_of_le_two (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 4) {s t : α}
    (hs : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (h3s : attachDeg G S s = 3) (h2t : attachDeg G S t ≤ 2)
    (hinter : (attachInter G S s t).Nonempty) :
    attachSet G S t ⊆ attachSet G S s := by
  classical
  rcases attach_subset_or_card_sdiff_le_one G ht hs htS hst h3s hinter with h | h
  · exact h
  · change (attachSet G S s \ attachSet G S t).card ≤ 1 at h
    have hAs : (attachSet G S s).card = 3 := by
      rw [← attachDeg_eq_attachSet_card]; exact h3s
    have hAt : (attachSet G S t).card ≤ 2 := by
      rw [← attachDeg_eq_attachSet_card]; exact h2t
    have hInt : 2 ≤ (attachSet G S s ∩ attachSet G S t).card := by
      rw [Finset.card_sdiff, Finset.inter_comm (attachSet G S t) (attachSet G S s)] at h
      omega
    have heq : attachSet G S s ∩ attachSet G S t = attachSet G S t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact heq ▸ Finset.inter_subset_left

/-- Two degree-three vertices sharing two components are adjacent. -/
lemma adj_of_inter_card_two (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 4) {s t : α}
    (hs : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (h3s : attachDeg G S s = 3) (h3t : attachDeg G S t = 3)
    (h2 : (attachInter G S s t).card = 2) : G.Adj s t := by
  classical
  change (attachSet G S s ∩ attachSet G S t).card = 2 at h2
  by_contra h
  have hAs : (attachSet G S s).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3s
  have hAt : (attachSet G S t).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3t
  have hxs : (attachSet G S s \ attachSet G S t).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have heq : attachSet G S s ∩ attachSet G S t = attachSet G S s :=
      Finset.inter_eq_left.mpr hsub
    rw [heq, hAs] at h2
    omega
  have hzs : (attachSet G S t \ attachSet G S s).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have heq : attachSet G S s ∩ attachSet G S t = attachSet G S t :=
      Finset.inter_eq_right.mpr hsub
    rw [heq, hAt] at h2
    omega
  have hys : (attachSet G S s ∩ attachSet G S t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0] at h2
    simp at h2
  obtain ⟨x, hx⟩ := hxs
  obtain ⟨y, hy⟩ := hys
  obtain ⟨z, hz⟩ := hzs
  have hx1 : x ∈ attachSet G S s := (Finset.mem_sdiff.mp hx).1
  have hx2 : x ∉ attachSet G S t := (Finset.mem_sdiff.mp hx).2
  have hy1 : y ∈ attachSet G S s := (Finset.mem_inter.mp hy).1
  have hy2 : y ∈ attachSet G S t := (Finset.mem_inter.mp hy).2
  have hz1 : z ∈ attachSet G S t := (Finset.mem_sdiff.mp hz).1
  have hz2 : z ∉ attachSet G S s := (Finset.mem_sdiff.mp hz).2
  obtain ⟨xv, hxv, hsxv⟩ := mem_attachSet.mp hx1
  obtain ⟨yv, hyv, htyv⟩ := mem_attachSet.mp hy2
  have hsyv : G.Adj s (yv : α) := clique_of_attachDeg_three G ht hs h3s hy1 hyv
  obtain ⟨zv, hzv, htzv⟩ := mem_attachSet.mp hz1
  have h5 : Function.Injective ![(xv : α), s, yv, t, zv] :=
    injective_five
      (ne_coe_of_mem_comp_of_mem_S hs hxv)
      (ne_coe_of_mem_of_mem_of_ne (comp_ne_of_mem_of_notMem hy2 hx2) hxv hyv)
      (ne_coe_of_mem_comp_of_mem_S htS hxv)
      (ne_coe_of_mem_of_mem_of_ne (comp_ne_of_mem_of_notMem hz1 hx2) hxv hzv)
      (ne_coe_of_mem_comp_of_mem_S hs hyv).symm
      hst
      (ne_coe_of_mem_comp_of_mem_S hs hzv).symm
      (ne_coe_of_mem_comp_of_mem_S htS hyv)
      (ne_coe_of_mem_of_mem_of_ne (comp_ne_of_mem_of_notMem hy1 hz2).symm hyv hzv)
      (ne_coe_of_mem_comp_of_mem_S htS hzv).symm
  exact no_induced_p5_of_tree_le_four G ht h5 hsxv.symm hsyv htyv.symm htzv
    (not_adj_of_mem_ne (comp_ne_of_mem_of_notMem hy2 hx2) hxv hyv)
    (fun h => hx2 (mem_attachSet.mpr (touch_of_adj_mem hxv h.symm)))
    (not_adj_of_mem_ne (comp_ne_of_mem_of_notMem hz1 hx2) hxv hzv)
    h
    (fun h => hz2 (mem_attachSet.mpr (touch_of_adj_mem hzv h)))
    (not_adj_of_mem_ne (comp_ne_of_mem_of_notMem hy1 hz2).symm hyv hzv)

end TripleInter

/-! ## 11. Removing a vertex from a minimal separator -/

section Erase

variable {G : SimpleGraph α} {S : Finset α}

/-- Vertex inclusion `G - S ↪ G - (S.erase s)`. -/
def eraseHom (G : SimpleGraph α) (S : Finset α) (s : α) :
    G.induce ((S : Set α)ᶜ) →g G.induce (((S.erase s) : Finset α) : Set α)ᶜ :=
  { toFun := fun x => ⟨x.val, fun h => x.2 (Finset.mem_of_mem_erase h)⟩
    map_rel' := fun h => h }

/-- A walk from a component of `G - S` to a vertex of `s ∈ S`, avoiding `S.erase s`,
touches `s`. -/
lemma touch_of_walk_to_mem_S {C : SubComp G S} {s : α} (hs : s ∈ S) {x : ↥((S : Set α)ᶜ)}
    (hx : x ∈ C) {b : α} (w : G.Walk (x : α) b) (hb : b ∈ S)
    (havoid : ∀ z ∈ w.support, z ∈ S.erase s → False) : touch G S s C := by
  have key : ∀ n, ∀ {a b : α} (w : G.Walk a b), w.length = n → (ha : a ∉ S) →
      (⟨a, ha⟩ : ↥((S : Set α)ᶜ)) ∈ C → b ∈ S →
      (∀ z ∈ w.support, z ∈ S.erase s → False) → touch G S s C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b w hn ha hC hb havoid
      match w with
      | Walk.nil => exact absurd hb ha
      | @Walk.cons _ _ _ y _ h_ay w' =>
        by_cases hyS : y ∈ S
        · have hys : y = s := by
            by_contra hne
            exact havoid y
              (by rw [Walk.support_cons]; exact List.mem_cons_of_mem a (Walk.start_mem_support w'))
              (by rw [Finset.mem_erase]; exact ⟨hne, hyS⟩)
          subst hys
          exact ⟨⟨a, ha⟩, hC, h_ay.symm⟩
        · have hyC : (⟨y, hyS⟩ : ↥((S : Set α)ᶜ)) ∈ C :=
            ConnectedComponent.mem_supp_of_adj_mem_supp C hC h_ay
          exact ih (w'.length) (by rw [← hn, Walk.length_cons]; omega) w' rfl hyS hyC hb
            (fun z hz hzT => havoid z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem a hz) hzT)
  exact key w.length w rfl x.2 hx hb havoid

/-- Deleting a vertex from the separator can only merge components:
`c(G - S) + 1 ≤ c(G - (S.erase s)) + attachDeg(s)`. -/
lemma card_add_one_le_card_erase_add_attachDeg (G : SimpleGraph α) (S : Finset α)
    {s : α} (hs : s ∈ S) :
    Nat.card (SubComp G S) + 1 ≤ Nat.card (SubComp G (S.erase s)) + attachDeg G S s := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  letI := Fintype.ofFinite (SubComp G (S.erase s))
  set T : Finset α := S.erase s with hT
  have hTsub : T ⊆ S := Finset.erase_subset s S
  let φ : G.induce ((S : Set α)ᶜ) →g G.induce ((T : Set α)ᶜ) := eraseHom G S s
  let g : SubComp G S → SubComp G T := fun C => ConnectedComponent.map φ C
  let rep : SubComp G S → ↥((S : Set α)ᶜ) := fun C => Classical.choose C.nonempty_supp
  have hrep : ∀ C, rep C ∈ C := fun C => Classical.choose_spec C.nonempty_supp
  let N : Finset (SubComp G S) := Finset.univ.filter (fun C => ¬ touch G S s C)
  have hgC : ∀ C : SubComp G S,
      g C = (G.induce ((T : Set α)ᶜ)).connectedComponentMk ⟨rep C, fun h => (rep C).2 (hTsub h)⟩ := by
    intro C
    have hC : C = (G.induce ((S : Set α)ᶜ)).connectedComponentMk (rep C) :=
      ((ConnectedComponent.mem_supp_iff C (rep C)).mp (hrep C)).symm
    show ConnectedComponent.map φ C = _
    nth_rewrite 1 [hC]
    rw [ConnectedComponent.map_mk]
    rfl
  have hmap : ∀ {u : ↥((S : Set α)ᶜ)} {x' : ↥((T : Set α)ᶜ)}
      (w' : (G.induce ((T : Set α)ᶜ)).Walk ⟨u.val, fun h => u.2 (hTsub h)⟩ x'),
      ∃ w : G.Walk (u : α) (x' : α), ∀ z ∈ w.support, z ∈ T → False := by
    intro u x' w'
    let ψ : G.induce ((T : Set α)ᶜ) →g G := { toFun := Subtype.val, map_rel' := fun h => h }
    refine ⟨w'.map ψ, ?_⟩
    rw [Walk.support_map]
    intro z hz hzT
    obtain ⟨⟨v, hv⟩, _, hvz⟩ := List.mem_map.mp hz
    have hvz' : (v : α) = z := hvz
    exact hv (hvz'.symm ▸ hzT)
  have hinj : Set.InjOn g ↑N := by
    intro C hC C' hC' heq
    have hC'' : ¬ touch G S s C := (Finset.mem_filter.mp hC).2
    have hreach : (G.induce ((T : Set α)ᶜ)).Reachable
        ⟨rep C, fun h => (rep C).2 (hTsub h)⟩ ⟨rep C', fun h => (rep C').2 (hTsub h)⟩ := by
      rw [← ConnectedComponent.eq, ← hgC C, ← hgC C', heq]
    obtain ⟨w'⟩ := hreach
    obtain ⟨w, havoid⟩ := hmap w'
    have hbad : ∀ z ∈ S, z ∈ w.support → touch G S z C → False := by
      intro z hzS hzw hzt
      by_cases hzs : z = s
      · exact hC'' (hzs ▸ hzt)
      · exact havoid z hzw (by rw [hT, Finset.mem_erase]; exact ⟨hzs, hzS⟩)
    have hbC : (⟨rep C', (rep C').2⟩ : ↥((S : Set α)ᶜ)) ∈ C :=
      comp_mem_of_walk_avoid (rep C).2 (hrep C) w hbad (rep C').2
    exact ConnectedComponent.eq_of_common_vertex hbC (hrep C')
  let Cs : SubComp G T := (G.induce ((T : Set α)ᶜ)).connectedComponentMk ⟨s, by
    rw [hT]; exact Finset.notMem_erase s S⟩
  have hCs : Cs ∉ N.image g := by
    intro hmem
    obtain ⟨C, hCN, hCg⟩ := Finset.mem_image.mp hmem
    have hC'' : ¬ touch G S s C := (Finset.mem_filter.mp hCN).2
    have hreach : (G.induce ((T : Set α)ᶜ)).Reachable
        ⟨rep C, fun h => (rep C).2 (hTsub h)⟩ ⟨s, by rw [hT]; exact Finset.notMem_erase s S⟩ := by
      rw [← ConnectedComponent.eq, ← hgC C]
      exact hCg
    obtain ⟨w'⟩ := hreach
    obtain ⟨w, havoid⟩ := hmap w'
    exact hC'' (touch_of_walk_to_mem_S hs (hrep C) w hs havoid)
  have himg : (N.image g ∪ {Cs}).card = N.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hCs),
      Finset.card_image_of_injOn hinj, Finset.card_singleton]
  have hle : (N.image g ∪ {Cs}).card ≤ Nat.card (SubComp G T) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hNcard : N.card + attachDeg G S s = Nat.card (SubComp G S) := by
    have hunion : (Finset.univ : Finset (SubComp G S)) = N ∪ attachSet G S s := by
      ext C
      rw [Finset.mem_union]
      constructor
      · intro _
        by_cases h : touch G S s C
        · exact Or.inr ((mem_attachSet).mpr h)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h⟩)
      · intro _
        exact Finset.mem_univ C
    have hdisj : Disjoint N (attachSet G S s) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      rw [hab] at ha
      exact (Finset.mem_filter.mp ha).2 (mem_attachSet.mp hb)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← attachDeg_eq_attachSet_card,
      ← Nat.card_eq_fintype_card] at hcard
    exact hcard.symm
  omega

end Erase

/-! ## 12. The main structural contradiction -/

section Main

variable {G : SimpleGraph α}

/-- Two subsets of a `3`-element set, each of size at least two, meet. -/
lemma inter_nonempty_of_subset_of_three {β : Type*} [DecidableEq β] {P A B : Finset β}
    (hP : P.card = 3) (hA : A ⊆ P) (hB : B ⊆ P) (h2A : 2 ≤ A.card) (h2B : 2 ≤ B.card) :
    (A ∩ B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact hemp
  have hsub : A ∪ B ⊆ P := Finset.union_subset hA hB
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- Rewriting a sum over a finset as a sum over the whole (finite) type. -/
lemma sum_finset_eq_sum_univ {β : Type*} [Fintype β] [DecidableEq β] (A : Finset β)
    (f : β → ℕ) : (∑ C ∈ A, f C) = ∑ C, (if C ∈ A then f C else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext C
  simp

/-- Cardinality of a set difference as a sum of indicators. -/
lemma card_sdiff_eq_sum {β : Type*} [DecidableEq β] (A P : Finset β) :
    (A \ P).card = ∑ C ∈ A, (if C ∈ P then 0 else 1) := by
  rw [show A \ P = A.filter (fun x => x ∉ P) from by ext x; simp,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ P <;> simp [h]

/-- If two `3`-element sets are distinct and meet in at least two elements, their
difference is a single element. -/
lemma card_sdiff_of_three {β : Type*} [DecidableEq β] {A B : Finset β}
    (hA : A.card = 3) (hB : B.card = 3) (hne : A ≠ B) (h2 : 2 ≤ (A ∩ B).card) :
    (A \ B).card = 1 := by
  rw [Finset.card_sdiff]
  have hle : (A ∩ B).card ≤ 3 := by
    calc _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := hA
  have hne3 : (A ∩ B).card ≠ 3 := by
    intro h3
    apply hne
    have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2' : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [← h1, h2']
  rw [Finset.inter_comm B A]
  omega

/-- Two degree-three vertices with disjoint attach sets cannot be adjacent
(the double star contains an induced `T₅`). -/
lemma false_of_adj_of_disjoint (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 4)
    {S : Finset α} {s t : α} (hs : s ∈ S) (htS : t ∈ S)
    (h3s : attachDeg G S s = 3) (h1t : 1 ≤ attachDeg G S t)
    (hdisj : attachInter G S s t = ∅) (hadj : G.Adj s t) : False := by
  classical
  change attachSet G S s ∩ attachSet G S t = ∅ at hdisj
  have hAs : (attachSet G S s).card = 3 := by rw [← attachDeg_eq_attachSet_card]; exact h3s
  have hAt : 0 < (attachSet G S t).card := by rw [← attachDeg_eq_attachSet_card]; exact h1t
  obtain ⟨D, hD⟩ := Finset.card_pos.mp hAt
  obtain ⟨T', hT'sub, hT'card⟩ :=
    Finset.exists_subset_card_eq (s := attachSet G S s) (by omega : 2 ≤ _)
  rw [Finset.card_eq_two] at hT'card
  obtain ⟨C₁, C₂, h12, hTeq⟩ := hT'card
  have hC1 : C₁ ∈ attachSet G S s := hT'sub (hTeq.symm ▸ Finset.mem_insert_self _ _)
  have hC2 : C₂ ∈ attachSet G S s :=
    hT'sub (hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x1, hx1, hsx1⟩ := mem_attachSet.mp hC1
  obtain ⟨x2, hx2, hsx2⟩ := mem_attachSet.mp hC2
  obtain ⟨y, hy, hty⟩ := mem_attachSet.mp hD
  have hC1t : C₁ ∉ attachSet G S t := by
    intro h
    have hm : C₁ ∈ attachSet G S s ∩ attachSet G S t := Finset.mem_inter.mpr ⟨hC1, h⟩
    rw [hdisj] at hm
    exact absurd hm (Finset.notMem_empty C₁)
  have hC2t : C₂ ∉ attachSet G S t := by
    intro h
    have hm : C₂ ∈ attachSet G S s ∩ attachSet G S t := Finset.mem_inter.mpr ⟨hC2, h⟩
    rw [hdisj] at hm
    exact absurd hm (Finset.notMem_empty C₂)
  have hD1 : D ≠ C₁ := fun h => hC1t (h ▸ hD)
  have hD2 : D ≠ C₂ := fun h => hC2t (h ▸ hD)
  have h5 : Function.Injective ![(x1 : α), s, t, y, x2] :=
    injective_five
      (ne_coe_of_mem_comp_of_mem_S hs hx1)
      (ne_coe_of_mem_comp_of_mem_S htS hx1)
      (ne_coe_of_mem_of_mem_of_ne hD1.symm hx1 hy)
      (ne_coe_of_mem_of_mem_of_ne h12 hx1 hx2)
      hadj.ne
      (ne_coe_of_mem_comp_of_mem_S hs hy).symm
      (ne_coe_of_mem_comp_of_mem_S hs hx2).symm
      (ne_coe_of_mem_comp_of_mem_S htS hy).symm
      (ne_coe_of_mem_comp_of_mem_S htS hx2).symm
      (ne_coe_of_mem_of_mem_of_ne hD2 hy hx2)
  have hDt : ¬ (D ∈ attachSet G S s) := by
    intro h
    have hm : D ∈ attachSet G S s ∩ attachSet G S t := Finset.mem_inter.mpr ⟨h, hD⟩
    rw [hdisj] at hm
    exact absurd hm (Finset.notMem_empty D)
  refine no_induced_t5_of_tree_le_four G ht h5 hsx1.symm hadj hty hsx2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h => hC1t (mem_attachSet.mpr (touch_of_adj_mem hx1 h.symm))
  · exact not_adj_of_mem_ne hD1.symm hx1 hy
  · exact not_adj_of_mem_ne h12 hx1 hx2
  · exact fun h => hDt (mem_attachSet.mpr (touch_of_adj_mem hy h))
  · exact fun h => hC2t (mem_attachSet.mpr (touch_of_adj_mem hx2 h))
  · exact not_adj_of_mem_ne hD2 hy hx2

/-- The structural contradiction for a minimal violating separator whose vertices all
have attachment degree three. -/
lemma false_of_bad_separator (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) {S : Finset α}
    (hbad : S.card + 2 ≤ Nat.card (SubComp G S))
    (h3 : ∀ s ∈ S, attachDeg G S s = 3) : False := by
  classical
  letI := Fintype.ofFinite (SubComp G S)
  have hAcard : ∀ t ∈ S, (attachSet G S t).card = 3 := fun t ht' => by
    rw [← attachDeg_eq_attachSet_card]; exact h3 t ht'
  have hS4 : 4 ≤ S.card := four_le_card_of_bad G hconn hκ ht hbad
  have hc2 : 2 ≤ Nat.card (SubComp G S) := by omega
  have hc6 : 6 ≤ Nat.card (SubComp G S) := by omega
  have htwo : ∀ C : SubComp G S, 2 ≤ (touchSet G S C).card :=
    fun C => two_le_card_filter_touch G hconn hκ hc2 C
  have hThree : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (attachSet G S s ∩ attachSet G S t).card ≠ 1 :=
    fun s hs t ht' hst => inter_card_ne_one_of_three G ht hs ht' hst (h3 s hs) (h3 t ht')
  have hAdj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (attachSet G S s ∩ attachSet G S t).card = 2 → G.Adj s t :=
    fun s hs t ht' hst h2 => adj_of_inter_card_two G ht hs ht' hst (h3 s hs) (h3 t ht') h2
  have hInt2 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (attachInter G S s t).Nonempty →
      2 ≤ (attachSet G S s ∩ attachSet G S t).card := by
    intro s hs t ht' hst hne
    have h0 : 0 < (attachSet G S s ∩ attachSet G S t).card := Finset.card_pos.mpr hne
    have h1 : (attachSet G S s ∩ attachSet G S t).card ≠ 1 := hThree s hs t ht' hst
    omega
  have hSne : S.Nonempty := by
    have hc2' : 2 ≤ Fintype.card (SubComp G S) := by rwa [Nat.card_eq_fintype_card] at hc2
    obtain ⟨C⟩ : Nonempty (SubComp G S) := Fintype.card_pos_iff.mp (by omega)
    have h2 := htwo C
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (touchSet G S C).card)
    exact ⟨s, (mem_touchSet.mp hs).1⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  -- the block of `s₀`
  let blk : Finset α := S.filter (fun t => (attachInter G S s₀ t).Nonempty)
  have hblk : ∀ t, t ∈ blk ↔ t ∈ S ∧ (attachInter G S s₀ t).Nonempty := fun t => by
    dsimp only [blk]; exact Finset.mem_filter
  have hs₀blk : s₀ ∈ blk := by
    rw [hblk]
    refine ⟨hs₀, ?_⟩
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [hAcard s₀ hs₀]; norm_num)
    exact ⟨C, Finset.mem_inter.mpr ⟨hC, hC⟩⟩
  -- inside a block, meeting `A t` is the same as meeting `A s₀`
  have hinter3 : ∀ t ∈ blk, ∀ u ∈ S, (u ∈ blk ↔ (attachInter G S t u).Nonempty) := by
    intro t htblk u hu
    have htS : t ∈ S := ((hblk t).mp htblk).1
    have h2st : 2 ≤ (attachSet G S s₀ ∩ attachSet G S t).card := by
      by_cases hts : t = s₀
      · rw [hts, Finset.inter_self, hAcard s₀ hs₀]
        norm_num
      · exact hInt2 s₀ hs₀ t htS (fun h => hts h.symm) ((hblk t).mp htblk).2
    constructor
    · intro hub
      have h2su : 2 ≤ (attachSet G S s₀ ∩ attachSet G S u).card := by
        by_cases hus : u = s₀
        · rw [hus, Finset.inter_self, hAcard s₀ hs₀]
          norm_num
        · exact hInt2 s₀ hs₀ u hu (fun h => hus h.symm) ((hblk u).mp hub).2
      obtain ⟨x, hx⟩ := inter_nonempty_of_subset_of_three (hAcard s₀ hs₀)
        Finset.inter_subset_left Finset.inter_subset_left h2st h2su
      exact ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
         (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩
    · intro htu
      have h2tu : 2 ≤ (attachSet G S t ∩ attachSet G S u).card := by
        by_cases htu' : t = u
        · rw [← htu', Finset.inter_self, hAcard t htS]
          norm_num
        · exact hInt2 t htS u hu htu' htu
      obtain ⟨x, hx⟩ := inter_nonempty_of_subset_of_three (hAcard t htS)
        Finset.inter_subset_right Finset.inter_subset_left h2st h2tu
      exact (hblk u).mpr ⟨hu, ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
         (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩⟩
  -- the union of the block
  let U : Finset (SubComp G S) := blk.biUnion (fun t => attachSet G S t)
  have hU_mem : ∀ C, C ∈ U ↔ ∃ t ∈ blk, C ∈ attachSet G S t := fun C => by
    dsimp only [U]; exact Finset.mem_biUnion
  -- the vertex set of the block
  let V : Set α := {x | x ∈ S ∧ x ∈ blk} ∪
    {x | ∃ C : SubComp G S, C ∈ U ∧ ∃ (hx : x ∉ S), (⟨x, hx⟩ : ↥((S : Set α)ᶜ)) ∈ C}
  have hV_mem : ∀ x, x ∈ V ↔ (x ∈ S ∧ x ∈ blk) ∨
      ∃ C : SubComp G S, C ∈ U ∧ ∃ (hx : x ∉ S), (⟨x, hx⟩ : ↥((S : Set α)ᶜ)) ∈ C :=
    fun x => Iff.rfl
  have hs₀V : s₀ ∈ V := Or.inl ⟨hs₀, hs₀blk⟩
  have hV_closed : ∀ {x y : α}, x ∈ V → G.Adj x y → y ∈ V := by
    intro x y hx hxy
    rcases (hV_mem x).mp hx with ⟨hxS, hxblk⟩ | ⟨C, hCU, hxS, hxC⟩
    · by_cases hyS : y ∈ S
      · have hnempty : ¬ (attachInter G S x y = ∅) := by
          intro hemp
          exact false_of_adj_of_disjoint G ht hxS hyS (h3 x hxS)
            (by rw [h3 y hyS]; norm_num) hemp hxy
        have hne : (attachInter G S x y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hnempty
        exact Or.inl ⟨hyS, (hinter3 x hxblk y hyS).mpr hne⟩
      · refine Or.inr ⟨(G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨y, hyS⟩, ?_,
          hyS, ConnectedComponent.connectedComponentMk_mem⟩
        exact (hU_mem _).mpr ⟨x, hxblk, mem_attachSet.mpr
          ⟨⟨y, hyS⟩, ConnectedComponent.connectedComponentMk_mem, hxy⟩⟩
    · by_cases hyS : y ∈ S
      · obtain ⟨t, htblk, hCt⟩ := (hU_mem C).mp hCU
        have hCy : C ∈ attachSet G S y :=
          mem_attachSet.mpr ⟨⟨x, hxS⟩, hxC, hxy.symm⟩
        exact Or.inl ⟨hyS,
          (hinter3 t htblk y hyS).mpr ⟨_, Finset.mem_inter.mpr ⟨hCt, hCy⟩⟩⟩
      · refine Or.inr ⟨C, hCU, hyS, ?_⟩
        have hmkx : (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨x, hxS⟩ = C :=
          (ConnectedComponent.mem_supp_iff C _).mp hxC
        have hadj : (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
        exact (ConnectedComponent.mem_supp_iff C _).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hmkx)
  have hV_univ : ∀ z, z ∈ V := by
    intro z
    have hstep : ∀ {a b : α}, a ∈ V → G.Walk a b → b ∈ V := by
      intro a b ha w
      induction w with
      | nil => exact ha
      | cons h pq ih => exact ih (hV_closed ha h)
    exact hstep hs₀V (hconn.preconnected s₀ z).some
  have hblk_all : blk = S := by
    ext t
    constructor
    · intro h
      exact ((hblk t).mp h).1
    · intro htS
      rcases (hV_mem t).mp (hV_univ t) with ⟨_, hb⟩ | ⟨_, _, hnt, _⟩
      · exact hb
      · exact absurd htS hnt
  have hU_univ : U = Finset.univ := by
    ext C
    constructor
    · intro _
      exact Finset.mem_univ C
    · intro _
      obtain ⟨x, hxC⟩ := C.nonempty_supp
      rcases (hV_mem x).mp (hV_univ x) with ⟨hxS, _⟩ | ⟨C', hC'U, hxS, hxC'⟩
      · exact absurd hxS x.2
      · rwa [ConnectedComponent.eq_of_common_vertex hxC' hxC] at hC'U
  have hUcard : U.card = Nat.card (SubComp G S) := by
    rw [hU_univ, Finset.card_univ, Nat.card_eq_fintype_card]
  -- all attach sets pairwise meet
  have hpair_all : ∀ t ∈ S, ∀ u ∈ S, (attachInter G S t u).Nonempty := by
    intro t htS u huS
    have htblk : t ∈ blk := by rw [hblk_all]; exact htS
    have hubblk : u ∈ blk := by rw [hblk_all]; exact huS
    have h2t : 2 ≤ (attachSet G S s₀ ∩ attachSet G S t).card := by
      by_cases hts : t = s₀
      · rw [hts, Finset.inter_self, hAcard s₀ hs₀]
        norm_num
      · exact hInt2 s₀ hs₀ t htS (fun h => hts h.symm) ((hinter3 s₀ hs₀blk t htS).mp htblk)
    have h2u : 2 ≤ (attachSet G S s₀ ∩ attachSet G S u).card := by
      by_cases hus : u = s₀
      · rw [hus, Finset.inter_self, hAcard s₀ hs₀]
        norm_num
      · exact hInt2 s₀ hs₀ u huS (fun h => hus h.symm) ((hinter3 s₀ hs₀blk u huS).mp hubblk)
    obtain ⟨x, hx⟩ := inter_nonempty_of_subset_of_three (hAcard s₀ hs₀)
      Finset.inter_subset_left Finset.inter_subset_left h2t h2u
    exact ⟨x, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
       (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩
  -- extra element of a set differing from `A s₀`
  have hextra : ∀ t ∈ S, attachSet G S t ≠ attachSet G S s₀ →
      (attachSet G S t \ attachSet G S s₀).card = 1 := by
    intro t htS hne
    exact card_sdiff_of_three (hAcard t htS) (hAcard s₀ hs₀) hne (by
      change 2 ≤ (attachInter G S t s₀).card
      have hne' := hpair_all t htS s₀ hs₀
      have h0 : 0 < (attachInter G S t s₀).card := Finset.card_pos.mpr hne'
      have h1 : (attachInter G S t s₀).card ≠ 1 :=
        hThree t htS s₀ hs₀ (by rintro rfl; exact hne rfl)
      omega)
  -- common pair
  have hpair : ∃ p q, p ≠ q ∧ ∀ t ∈ S, p ∈ attachSet G S t ∧ q ∈ attachSet G S t := by
    by_cases hEq : ∀ t ∈ S, attachSet G S t = attachSet G S s₀
    · obtain ⟨T0, hT0sub, hT0card⟩ :=
        Finset.exists_subset_card_eq (s := attachSet G S s₀) (n := 2)
          (by rw [hAcard s₀ hs₀]; norm_num)
      rw [Finset.card_eq_two] at hT0card
      obtain ⟨p, q, hpq, hT0eq⟩ := hT0card
      have hp : p ∈ attachSet G S s₀ :=
        hT0sub (by rw [hT0eq]; exact Finset.mem_insert_self _ _)
      have hq : q ∈ attachSet G S s₀ :=
        hT0sub (by rw [hT0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact ⟨p, q, hpq, fun t htS => by rw [hEq t htS]; exact ⟨hp, hq⟩⟩
    · push Not at hEq
      obtain ⟨t₁, ht₁S, ht₁ne⟩ := hEq
      have hsd : (attachSet G S s₀ \ attachSet G S t₁).card = 1 :=
        card_sdiff_of_three (hAcard s₀ hs₀) (hAcard t₁ ht₁S) ht₁ne.symm (by
          change 2 ≤ (attachInter G S s₀ t₁).card
          have hne := hpair_all s₀ hs₀ t₁ ht₁S
          have h0 : 0 < (attachInter G S s₀ t₁).card := Finset.card_pos.mpr hne
          have h1 : (attachInter G S s₀ t₁).card ≠ 1 :=
            hThree s₀ hs₀ t₁ ht₁S (by rintro rfl; exact ht₁ne rfl)
          omega)
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hsd
      have hm₀ : m ∈ attachSet G S s₀ := by
        have h1 : m ∈ attachSet G S s₀ \ attachSet G S t₁ :=
          hm.symm ▸ Finset.mem_singleton_self m
        exact (Finset.mem_sdiff.mp h1).1
      have hmt₁ : m ∉ attachSet G S t₁ := by
        intro h
        have h1 : m ∈ attachSet G S s₀ \ attachSet G S t₁ :=
          hm.symm ▸ Finset.mem_singleton_self m
        exact (Finset.mem_sdiff.mp h1).2 h
      by_cases hAll : ∀ t ∈ S, attachSet G S t = attachSet G S s₀ ∨ m ∉ attachSet G S t
      · have hcard2 : (attachSet G S s₀ \ {m}).card = 2 := by
          rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hm₀, Finset.card_singleton,
            hAcard s₀ hs₀]
        obtain ⟨p, q, hpq, hpqeq⟩ := Finset.card_eq_two.mp hcard2
        have hp : p ∈ attachSet G S s₀ \ {m} := by rw [hpqeq]; exact Finset.mem_insert_self _ _
        have hq : q ∈ attachSet G S s₀ \ {m} := by
          rw [hpqeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        refine ⟨p, q, hpq, fun t htS => ?_⟩
        have hsub : attachSet G S s₀ \ {m} ⊆ attachSet G S t := by
          rcases hAll t htS with h | h
          · rw [h]
            exact Finset.sdiff_subset
          · have hcard_t : 2 ≤ (attachSet G S t ∩ attachSet G S s₀).card := by
              change 2 ≤ (attachInter G S t s₀).card
              have hne := hpair_all t htS s₀ hs₀
              have h0 : 0 < (attachInter G S t s₀).card := Finset.card_pos.mpr hne
              have h1 : (attachInter G S t s₀).card ≠ 1 :=
                hThree t htS s₀ hs₀ (by rintro rfl; exact h hm₀)
              omega
            have hsub2 : attachSet G S t ∩ attachSet G S s₀ ⊆ attachSet G S s₀ \ {m} := by
              intro x hx
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,
                fun hxm => h (Finset.mem_singleton.mp hxm ▸ (Finset.mem_inter.mp hx).1)⟩
            have heq : attachSet G S t ∩ attachSet G S s₀ = attachSet G S s₀ \ {m} :=
              Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard2]; exact hcard_t)
            rw [← heq]
            exact Finset.inter_subset_left
        exact ⟨hsub hp, hsub hq⟩
      · push Not at hAll
        obtain ⟨v, hvS, hvne, hvm⟩ := hAll
        -- the extra element of `v`
        have hzv : (attachSet G S v \ attachSet G S s₀).card = 1 := hextra v hvS hvne
        obtain ⟨xv, hxv⟩ := Finset.card_eq_one.mp hzv
        have hxv1 : xv ∈ attachSet G S v := by
          have h1 : xv ∈ attachSet G S v \ attachSet G S s₀ :=
            hxv.symm ▸ Finset.mem_singleton_self xv
          exact (Finset.mem_sdiff.mp h1).1
        have hxv0 : xv ∉ attachSet G S s₀ := by
          intro h
          have h1 : xv ∈ attachSet G S v \ attachSet G S s₀ :=
            hxv.symm ▸ Finset.mem_singleton_self xv
          exact (Finset.mem_sdiff.mp h1).2 h
        -- the extra element of `t₁`
        have hzt : (attachSet G S t₁ \ attachSet G S s₀).card = 1 := hextra t₁ ht₁S ht₁ne
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hzt
        have hz1 : z ∈ attachSet G S t₁ := by
          have h1 : z ∈ attachSet G S t₁ \ attachSet G S s₀ :=
            hz.symm ▸ Finset.mem_singleton_self z
          exact (Finset.mem_sdiff.mp h1).1
        have hz0 : z ∉ attachSet G S s₀ := by
          intro h
          have h1 : z ∈ attachSet G S t₁ \ attachSet G S s₀ :=
            hz.symm ▸ Finset.mem_singleton_self z
          exact (Finset.mem_sdiff.mp h1).2 h
        -- containment: a set with a missing element `md` and an extra element `xd`
        have hcont : ∀ {D : α}, D ∈ S → ∀ {md xd : SubComp G S},
            md ∉ attachSet G S D → xd ∈ attachSet G S D → xd ∉ attachSet G S s₀ →
            attachSet G S D ⊆ (attachSet G S s₀ \ {md}) ∪ {xd} := by
          intro D hDS md xd hmdD hxdD hxd0 y hy
          by_cases hy0 : y ∈ attachSet G S s₀
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hy0, fun h => hmdD (Finset.mem_singleton.mp h ▸ hy)⟩)
          · have hDs : D ≠ s₀ := by rintro rfl; exact hxd0 hxdD
            have h2 : 2 ≤ (attachSet G S D ∩ attachSet G S s₀).card := by
              change 2 ≤ (attachInter G S D s₀).card
              have hne := hpair_all D hDS s₀ hs₀
              have h0 : 0 < (attachInter G S D s₀).card := Finset.card_pos.mpr hne
              have h1 : (attachInter G S D s₀).card ≠ 1 := hThree D hDS s₀ hs₀ hDs
              omega
            have hc : (attachSet G S D \ attachSet G S s₀).card ≤ 1 := by
              rw [Finset.card_sdiff, Finset.inter_comm (attachSet G S s₀)]
              have h3D := hAcard D hDS
              omega
            have hyx : y = xd :=
              Finset.card_le_one.mp hc y (Finset.mem_sdiff.mpr ⟨hy, hy0⟩) xd
                (Finset.mem_sdiff.mpr ⟨hxdD, hxd0⟩)
            exact Finset.mem_union_right _ (hyx ▸ Finset.mem_singleton_self _)
        -- if two sets miss different elements, their extra elements coincide
        have hsame : ∀ {D E : α}, D ∈ S → E ∈ S →
            ∀ {md me xd xe : SubComp G S},
            md ∈ attachSet G S s₀ → md ∉ attachSet G S D →
            xd ∈ attachSet G S D → xd ∉ attachSet G S s₀ →
            me ∈ attachSet G S s₀ → me ∉ attachSet G S E →
            xe ∈ attachSet G S E → xe ∉ attachSet G S s₀ →
            md ≠ me → xd = xe := by
          intro D E hDS hES md me xd xe hmd0 hmdD hxdD hxd0 hme0 hmeE hxeE hxe0 hmdme
          by_contra hx
          have hcard : (attachSet G S s₀ \ {md, me}).card = 1 := by
            rw [show attachSet G S s₀ \ {md, me} = (attachSet G S s₀ \ {md}) \ {me} from by
                ext y; simp [and_assoc],
              Finset.card_sdiff]
            have h2 : (attachSet G S s₀ \ {md}).card = 2 := by
              rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmd0,
                Finset.card_singleton, hAcard s₀ hs₀]
            have hme : me ∈ attachSet G S s₀ \ {md} :=
              Finset.mem_sdiff.mpr ⟨hme0, fun h => hmdme (Finset.mem_singleton.mp h).symm⟩
            rw [h2, Finset.singleton_inter_of_mem hme, Finset.card_singleton]
          have hsub : attachSet G S D ∩ attachSet G S E ⊆
              (attachSet G S s₀ \ {md, me}) ∪ ({xd} ∩ {xe}) := by
            intro y hy
            obtain ⟨hyD, hyE⟩ := Finset.mem_inter.mp hy
            have h1 := hcont hDS hmdD hxdD hxd0 hyD
            have h2 := hcont hES hmeE hxeE hxe0 hyE
            by_cases hy0 : y ∈ attachSet G S s₀
            · have h1' : y ≠ md := by
                rcases Finset.mem_union.mp h1 with h | h
                · intro h'
                  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr h')
                · rw [Finset.mem_singleton] at h
                  exact absurd (h ▸ hy0) hxd0
              have h2' : y ≠ me := by
                rcases Finset.mem_union.mp h2 with h | h
                · intro h'
                  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr h')
                · rw [Finset.mem_singleton] at h
                  exact absurd (h ▸ hy0) hxe0
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy0, by
                rw [Finset.mem_insert, Finset.mem_singleton]
                exact fun h => h.elim h1' h2'⟩)
            · have h1' : y = xd := by
                rcases Finset.mem_union.mp h1 with h | h
                · exact absurd (Finset.mem_sdiff.mp h).1 hy0
                · simpa using h
              have h2' : y = xe := by
                rcases Finset.mem_union.mp h2 with h | h
                · exact absurd (Finset.mem_sdiff.mp h).1 hy0
                · simpa using h
              exact Finset.mem_union_right _ (by
                rw [← h1', ← h2']
                simp)
          have hDE : D ≠ E := by
            rintro rfl
            have hc : (attachSet G S s₀ \ attachSet G S D).card ≤ 1 := by
              rw [Finset.card_sdiff]
              have h2 : 2 ≤ (attachSet G S D ∩ attachSet G S s₀).card := by
                change 2 ≤ (attachInter G S D s₀).card
                have hne := hpair_all D hDS s₀ hs₀
                have h0 : 0 < (attachInter G S D s₀).card := Finset.card_pos.mpr hne
                have h1 : (attachInter G S D s₀).card ≠ 1 :=
                  hThree D hDS s₀ hs₀ (by rintro rfl; exact hxd0 hxdD)
                omega
              have h3₀ := hAcard s₀ hs₀
              omega
            exact hmdme (Finset.card_le_one.mp hc md (Finset.mem_sdiff.mpr ⟨hmd0, hmdD⟩)
              me (Finset.mem_sdiff.mpr ⟨hme0, hmeE⟩))
          have h2 : 2 ≤ (attachSet G S D ∩ attachSet G S E).card := by
            change 2 ≤ (attachInter G S D E).card
            have hne := hpair_all D hDS E hES
            have h0 : 0 < (attachInter G S D E).card := Finset.card_pos.mpr hne
            have h1 : (attachInter G S D E).card ≠ 1 := hThree D hDS E hES hDE
            omega
          have hle1 : (attachSet G S D ∩ attachSet G S E).card ≤ 1 := by
            calc _ ≤ ((attachSet G S s₀ \ {md, me}) ∪ ({xd} ∩ {xe})).card :=
                  Finset.card_le_card hsub
              _ ≤ (attachSet G S s₀ \ {md, me}).card +
                    (({xd} : Finset (SubComp G S)) ∩ {xe}).card :=
                  Finset.card_union_le _ _
              _ ≤ 1 + 0 := by
                  have h0 : (({xd} : Finset (SubComp G S)) ∩ {xe}).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                    intro y hy
                    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
                    rw [Finset.mem_singleton] at h1 h2
                    exact hx (by rw [← h1, h2])
                  omega
          omega
        -- every extra element equals `z`
        have hzall : ∀ u ∈ S, ∀ x ∈ attachSet G S u, x ∉ attachSet G S s₀ → x = z := by
          intro u huS x hxu hx₀
          have hueq_or : attachSet G S u = attachSet G S s₀ ∨
              ∃ mu ∈ attachSet G S s₀, mu ∉ attachSet G S u := by
            by_cases h : attachSet G S u = attachSet G S s₀
            · exact Or.inl h
            · right
              have hpos : 0 < (attachSet G S s₀ \ attachSet G S u).card := by
                rw [Finset.card_pos, Finset.sdiff_nonempty]
                intro hsub
                exact h (Finset.eq_of_subset_of_card_le hsub (by rw [hAcard u huS, hAcard s₀ hs₀])).symm
              obtain ⟨mu, hmu⟩ := Finset.card_pos.mp hpos
              exact ⟨mu, (Finset.mem_sdiff.mp hmu).1, (Finset.mem_sdiff.mp hmu).2⟩
          rcases hueq_or with heq | ⟨mu, hmu0, hmuu⟩
          · exact absurd hxu (by rw [heq]; exact hx₀)
          · -- the missing element `mv` of `v`
            have hsvd : (attachSet G S s₀ \ attachSet G S v).card = 1 :=
              card_sdiff_of_three (hAcard s₀ hs₀) (hAcard v hvS) hvne.symm (by
                change 2 ≤ (attachInter G S s₀ v).card
                have hne := hpair_all s₀ hs₀ v hvS
                have h0 : 0 < (attachInter G S s₀ v).card := Finset.card_pos.mpr hne
                have h1 : (attachInter G S s₀ v).card ≠ 1 :=
                  hThree s₀ hs₀ v hvS (by rintro rfl; exact hvne rfl)
                omega)
            obtain ⟨mv, hmv⟩ := Finset.card_eq_one.mp hsvd
            have hmv0 : mv ∈ attachSet G S s₀ := by
              have h1 : mv ∈ attachSet G S s₀ \ attachSet G S v :=
                hmv.symm ▸ Finset.mem_singleton_self mv
              exact (Finset.mem_sdiff.mp h1).1
            have hmvv : mv ∉ attachSet G S v := by
              intro h
              have h1 : mv ∈ attachSet G S s₀ \ attachSet G S v :=
                hmv.symm ▸ Finset.mem_singleton_self mv
              exact (Finset.mem_sdiff.mp h1).2 h
            have hmvne : mv ≠ m := fun h => hmvv (h ▸ hvm)
            by_cases hmum : mu = m
            · have hxeq : x = xv := by
                refine hsame huS hvS hmu0 hmuu hxu hx₀ hmv0 hmvv hxv1 hxv0 ?_
                rw [hmum]
                exact hmvne.symm
              have hxvz : xv = z :=
                hsame hvS ht₁S hmv0 hmvv hxv1 hxv0 hm₀ hmt₁ hz1 hz0 hmvne
              rw [hxeq, hxvz]
            · exact hsame huS ht₁S hmu0 hmuu hxu hx₀ hm₀ hmt₁ hz1 hz0 hmum
        -- hence U is contained in `A s₀ ∪ {z}`
        have hsub4 : U ⊆ attachSet G S s₀ ∪ {z} := by
          intro C hC
          obtain ⟨u, hu, hCu⟩ := (hU_mem C).mp hC
          by_cases hC0 : C ∈ attachSet G S s₀
          · exact Finset.mem_union_left _ hC0
          · exact Finset.mem_union_right _ (by
              rw [Finset.mem_singleton]
              exact hzall u (hblk_all ▸ hu) C hCu hC0)
        have hcard4 : U.card ≤ 4 := by
          calc U.card ≤ (attachSet G S s₀ ∪ {z}).card := Finset.card_le_card hsub4
            _ ≤ (attachSet G S s₀).card + ({z} : Finset (SubComp G S)).card := Finset.card_union_le _ _
            _ = 4 := by rw [hAcard s₀ hs₀, Finset.card_singleton]
        omega
  obtain ⟨p, q, hpq, hcommon⟩ := hpair
  -- final double count
  have hPcard : ({p, q} : Finset (SubComp G S)).card = 2 := Finset.card_pair_eq_two_iff.mpr hpq
  have hPsub : ∀ t ∈ S, ({p, q} : Finset (SubComp G S)) ⊆ attachSet G S t := by
    intro t htS x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hcommon t htS).1
    · exact (hcommon t htS).2
  have hsum1 : ∑ t ∈ S, (attachSet G S t \ {p, q}).card = S.card := by
    have h1 : ∀ t ∈ S, (attachSet G S t \ {p, q}).card = 1 := by
      intro t htS
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hPsub t htS), hPcard, hAcard t htS]
    calc ∑ t ∈ S, (attachSet G S t \ {p, q}).card = ∑ t ∈ S, 1 := Finset.sum_congr rfl h1
      _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsum2 : 2 * (Nat.card (SubComp G S) - 2) ≤ ∑ t ∈ S, (attachSet G S t \ {p, q}).card := by
    have hexp : ∑ t ∈ S, (attachSet G S t \ {p, q}).card
        = ∑ C : SubComp G S,
          (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else (touchSet G S C).card) := by
      calc ∑ t ∈ S, (attachSet G S t \ {p, q}).card
          = ∑ t ∈ S, ∑ C : SubComp G S,
              (if C ∈ attachSet G S t then (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 1) else 0) := by
              apply Finset.sum_congr rfl
              intro t htS
              rw [card_sdiff_eq_sum, sum_finset_eq_sum_univ]
          _ = ∑ C : SubComp G S, ∑ t ∈ S,
              (if C ∈ attachSet G S t then (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 1) else 0) :=
              Finset.sum_comm
          _ = ∑ C : SubComp G S,
              (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else (touchSet G S C).card) := by
              apply Finset.sum_congr rfl
              intro C _
              by_cases hC : C ∈ ({p, q} : Finset (SubComp G S))
              · have h0 : ∀ t ∈ S,
                    (if C ∈ attachSet G S t then (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 1) else 0) = 0 := by
                  intro t htS
                  rw [ite_eq_left ((hPsub t htS) hC), ite_eq_left hC]
                rw [Finset.sum_eq_zero h0, ite_eq_left hC]
              · have h1 : ∀ t ∈ S,
                    (if C ∈ attachSet G S t then (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 1) else 0)
                    = (if touch G S t C then 1 else 0) := by
                  intro t htS
                  by_cases h : touch G S t C
                  · rw [ite_eq_left (mem_attachSet.mpr h), ite_eq_left h, ite_eq_right hC]
                  · rw [ite_eq_right (fun h' => h (mem_attachSet.mp h')), ite_eq_right h]
                rw [Finset.sum_congr rfl h1, ite_eq_right hC]
                dsimp only [touchSet]
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hexp]
    have hlb : (∑ C : SubComp G S, (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 2))
        ≤ ∑ C : SubComp G S,
          (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else (touchSet G S C).card) := by
      apply Finset.sum_le_sum
      intro C _
      by_cases hC : C ∈ ({p, q} : Finset (SubComp G S))
      · rw [ite_eq_left hC, ite_eq_left hC]
      · rw [ite_eq_right hC, ite_eq_right hC]
        exact htwo C
    refine le_trans ?_ hlb
    have hcard2 : ((Finset.univ \ {p, q}) : Finset (SubComp G S)).card
        = Nat.card (SubComp G S) - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Nat.card_eq_fintype_card, hPcard]
    have hcalc : (∑ C : SubComp G S, (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 2))
        = 2 * (Nat.card (SubComp G S) - 2) := by
      have step : (∑ C : SubComp G S, (if C ∈ ({p, q} : Finset (SubComp G S)) then 0 else 2))
          = ∑ C ∈ (Finset.univ \ {p, q}), 2 := by
        have hs : (Finset.univ \ {p, q} : Finset (SubComp G S))
            = Finset.univ.filter (fun C => C ∉ ({p, q} : Finset (SubComp G S))) := by
          ext x; simp
        rw [hs, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro C _
        by_cases h : C ∈ ({p, q} : Finset (SubComp G S)) <;> simp [h]
      rw [step, Finset.sum_const, smul_eq_mul, hcard2, mul_comm]
    rw [hcalc]
  omega

/-- **Toughness bound for `2`-connected graphs with `tree(G) ≤ 4`:**
for every vertex set `S`, `G - S` has at most `|S| + 1` components. -/
theorem traceability_tough_of_tree_le_four_of_two_connected
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) (S : Finset α) :
    Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 := by
  classical
  rw [Fintype.card_eq_nat_card]
  change Nat.card (SubComp G S) ≤ S.card + 1
  by_contra hle
  push Not at hle
  let p : ℕ → Prop := fun n => ∃ T : Finset α, T.card = n ∧ n + 2 ≤ Nat.card (SubComp G T)
  have hex : ∃ n, p n := ⟨S.card, S, rfl, by omega⟩
  obtain ⟨T, hTcard, hTbad⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ p m := fun m hm => Nat.find_min hex hm
  have hTbadT : T.card + 2 ≤ Nat.card (SubComp G T) := by rw [hTcard]; exact hTbad
  have hattach : ∀ s ∈ T, attachDeg G T s = 3 := by
    intro s hs
    have hle3 : attachDeg G T s ≤ 3 := attachDeg_le_three G T hs ht
    by_contra hne
    have hle2 : attachDeg G T s ≤ 2 := by omega
    have hcard := card_add_one_le_card_erase_add_attachDeg G T hs
    have hTm : (T.erase s).card = T.card - 1 := Finset.card_erase_of_mem hs
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨s, hs⟩
    have hp' : p (T.card - 1) := by
      refine ⟨T.erase s, hTm, ?_⟩
      omega
    have hlt : T.card - 1 < Nat.find hex := by rw [← hTcard]; omega
    exact hmin _ hlt hp'
  exact false_of_bad_separator G hconn hκ ht hTbadT hattach

end Main

end ProofGen.Conjecture199.Toughness
