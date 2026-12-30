module

public import ProofGen.Conjecture199.Conjecture199
public import ProofGen.Conjecture199.Conjecture199ChvatalErdos
public import ProofGen.Conjecture199.Conjecture199Toughness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic

/-!
# Conjecture 199: minimum cuts, induced stars, and split graphs

Minimum-cut non-toughness and split-graph theorems for WOWII Conjecture 199. We prove:

1. `minCut_adj_every_component`: in a connected graph, every connected component of
   `G - S` (for a minimum vertex cut `S` with `|S| < n - 1`) has a neighbour of every `s ∈ S`.
2. `minCut_star_le_tree`: `1 + c(G - S) ≤ tree(G)`.
3. `conjecture199_of_minCut_non_tough`: if `c(G - S) ≥ κ(G) + 2` then `tree(G) ≥ κ(G) + 3`,
   so `Conjecture199Statement G` holds.
4. `conjecture199_of_split_non_tough`: for connected split graphs with `|I| ≥ |K| + 2`,
   `tree(G) ≥ κ(G) + 3`, so `Conjecture199Statement G` holds.
5. `conjecture199_of_minCut_non_traceable_ge_kappa_add_one` and
   `conjecture199Statement_of_minCut_ge_kappa_add_one`: the sharpened minimum-cut bound
   `c(G - S) ≥ κ(G) + 1` (no Hamiltonian path gives `tree(G) ≥ κ(G) + 3`), via the
   complete-case stitching `w3_complete`.
6. `conjecture199Statement_of_universal_of_tree_le_four`: a universal vertex with
   `tree(G) ≤ 4` and `κ(G) ≥ 2` gives `Conjecture199Statement G`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false

@[expose] public section

namespace ProofGen.Conjecture199

open SimpleGraph ProofGen.Conjecture84
open scoped symmDiff

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The defining set of `vertexConnectivity` -/

/-- The set of cut sizes used in the definition of `vertexConnectivity`. -/
private def cutSizes (G : SimpleGraph α) : Set ℕ :=
  {k : ℕ | ∃ S : Finset α, S.card = k ∧
    (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)}

private lemma vertexConnectivity_le_of_mem_cutSizes {G : SimpleGraph α} {k : ℕ}
    (hk : k ∈ cutSizes G) : vertexConnectivity G ≤ k := by
  classical
  unfold vertexConnectivity
  by_cases hconn : G.Connected
  · rw [ite_eq_left hconn]
    exact Nat.sInf_le hk
  · rw [ite_eq_right hconn]
    exact Nat.zero_le _

private lemma not_mem_cutSizes_of_lt {G : SimpleGraph α} {k : ℕ}
    (hk : k < vertexConnectivity G) : k ∉ cutSizes G := by
  intro h
  have := vertexConnectivity_le_of_mem_cutSizes h
  omega

/-! ## First entry into a connected component -/

namespace SimpleGraph.Walk

/-- A walk that starts in a set `C` and ends outside it has an edge leaving `C`. -/
private lemma exists_adj_exit {V : Type*} {H : SimpleGraph V} {C : Set V} :
    ∀ {x y : V} (p : H.Walk x y), x ∈ C → y ∉ C → ∃ a b, a ∈ C ∧ b ∉ C ∧ H.Adj a b
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, .cons (v := z) h p, hx, hy => by
      by_cases hz : z ∈ C
      · exact exists_adj_exit p hz hy
      · exact ⟨_, _, hx, hz, h⟩

end SimpleGraph.Walk

/-! ## Target 1: a minimum cut meets every component -/

/-- If `S` is a minimum vertex cut of a connected graph with `|S| < n - 1`, then every
`s ∈ S` is adjacent to a vertex of every connected component of `G - S`. -/
theorem minCut_adj_every_component (G : SimpleGraph α) (hconn : G.Connected)
    (S : Finset α) (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hmin : S.card = vertexConnectivity G) (hlt : S.card < Fintype.card α - 1)
    (s : α) (hs : s ∈ S) (C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    ∃ v : ↥((S : Set α)ᶜ), v ∈ C ∧ G.Adj s v := by
  classical
  -- `S.erase s` is not a cut set, so `G - (S.erase s)` is connected.
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
  have herase_card : (S.erase s).card = S.card - 1 := Finset.card_erase_of_mem hs
  have hlt' : (S.erase s).card < vertexConnectivity G := by omega
  have hnot := not_mem_cutSizes_of_lt hlt'
  have hconnH : (G.induce (((S.erase s : Finset α)) : Set α)ᶜ).Connected := by
    by_contra h
    exact hnot ⟨S.erase s, rfl, Or.inl h⟩
  -- ambient set `A`, component set `B`
  let B : Set α := (S : Set α)ᶜ
  let A : Set α := (((S.erase s : Finset α)) : Set α)ᶜ
  have hBA : B ⊆ A := by
    intro x hx
    exact fun h => hx (Finset.mem_of_mem_erase h)
  have hsA : s ∈ A := by
    simp [A]
  obtain ⟨v0, hv0⟩ := C.nonempty_supp
  have hv0A : v0.1 ∈ A := hBA v0.2
  -- the component as a set of vertices of `G`
  let cset : Set α := {a | ∃ h : a ∈ B, (⟨a, h⟩ : ↥B) ∈ C}
  have hCsub : cset ⊆ B := fun a h => h.1
  have hv0c : v0.1 ∈ cset := ⟨v0.2, hv0⟩
  have hsc : s ∉ cset := fun h => h.1 hs
  -- closure: a neighbour in `B` of a vertex of `cset` lies in `cset`
  have hclosed : ∀ a ∈ cset, ∀ b ∈ B, G.Adj a b → b ∈ cset := by
    rintro a ⟨haB, haC⟩ b hbB hab
    have hadj : (G.induce B).Adj ⟨a, haB⟩ ⟨b, hbB⟩ := hab
    have haC' : (G.induce B).connectedComponentMk ⟨a, haB⟩ = C := haC
    have hsame : (G.induce B).connectedComponentMk ⟨b, hbB⟩ = C := by
      rw [← haC']
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm
    exact ⟨hbB, hsame⟩
  -- a walk from `s` to `v0` in `G - (S.erase s)`
  obtain ⟨p, -⟩ := hconnH.exists_isPath ⟨s, hsA⟩ ⟨v0.1, hv0A⟩
  -- apply the exit lemma to the reversed walk, starting in the component
  obtain ⟨a, b, haC, hbC, hab⟩ :=
    SimpleGraph.Walk.exists_adj_exit (C := Subtype.val ⁻¹' cset) p.reverse hv0c hsc
  -- `b ∉ cset` and `b` a vertex of `G - (S.erase s)` force `b = s`
  have hbs : b.1 = s := by
    by_contra hne
    have hbB : b.1 ∈ B := by
      by_contra hbS
      have hbS' : b.1 ∈ S := by
        by_contra h
        exact hbS (by simpa [B] using h)
      exact b.2 (Finset.mem_erase.mpr ⟨hne, hbS'⟩)
    exact hbC (hclosed a.1 haC b.1 hbB hab)
  obtain ⟨haB, haC'⟩ := haC
  refine ⟨⟨a.1, haB⟩, haC', ?_⟩
  have hab' : G.Adj a.1 b.1 := hab
  rw [hbs] at hab'
  exact hab'.symm

/-! ## Target 2: a minimum cut yields a large induced star -/

/-- Bridge between the `Fintype.card` of a connected-component type (which may use the
generic `SetLike` instance) and `Nat.card`.  Stated outside `classical` so that instance
synthesis picks the same instance as in the surrounding theorem statements. -/
private lemma fintype_card_connectedComponent_eq_natCard (G : SimpleGraph α) (S : Finset α) :
    Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent =
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  rw [Nat.card_eq_fintype_card]

/-- A minimum cut `S` (with `|S| < n - 1`) yields an induced star with one vertex per
component of `G - S`, so `1 + c(G - S) ≤ tree(G)`. -/
theorem minCut_star_le_tree (G : SimpleGraph α) (hconn : G.Connected)
    (S : Finset α) (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hmin : S.card = vertexConnectivity G) (hlt : S.card < Fintype.card α - 1) :
    1 + Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      largestInducedTreeSize G := by
  classical
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exfalso
      apply hsep
      have h' : ((∅ : Finset α) : Set α)ᶜ = (Set.univ : Set α) := by simp
      rw [h, h']
      have hiso : G.induce (Set.univ : Set α) ≃g G :=
        ⟨Equiv.Set.univ α, by intro a b; rfl⟩
      exact hiso.connected_iff.mpr hconn
    · exact h
  obtain ⟨s, hs⟩ := hSne
  -- one vertex per component, adjacent to `s`
  choose f hfmem hfadj using minCut_adj_every_component G hconn S hsep hmin hlt s hs
  have hf_inj : Function.Injective f := by
    intro C D hCD
    exact ConnectedComponent.eq_of_common_vertex (hfmem C) (hCD ▸ hfmem D)
  let g : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun C => (f C).1
  have hg_inj : Function.Injective g := fun C D h => hf_inj (Subtype.ext h)
  have hs_notmem : s ∉ (Finset.univ.image g) := by
    intro h
    obtain ⟨C, -, hC⟩ := Finset.mem_image.mp h
    have hC' : (f C).1 = s := hC
    exact (f C).2 (hC' ▸ hs)
  -- the star is a tree, by adding leaves one component at a time
  have key : ∀ U : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
      (G.induce ((insert s (U.image g) : Finset α) : Set α)).IsTree := by
    intro U
    induction U using Finset.induction with
    | empty =>
        have hsingle : ((insert s ((∅ : Finset _).image g) : Finset α) : Set α) = {s} := by
          simp
        rw [hsingle]
        exact IsTree.of_subsingleton
    | insert C U hCU ih =>
        have hgC_not : g C ∉ insert s (U.image g) := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · have h' : (f C).1 = s := h
            exact (f C).2 (h' ▸ hs)
          · obtain ⟨C', hC'U, hC'⟩ := Finset.mem_image.mp h
            exact hCU (hg_inj hC' ▸ hC'U)
        have hrewrite : ((insert s ((insert C U).image g) : Finset α)) =
            insert (g C) (insert s (U.image g)) := by
          rw [Finset.image_insert, Finset.insert_comm]
        rw [hrewrite]
        refine isTree_insert_leaf G ih hgC_not (Finset.mem_insert_self _ _)
          (hfadj C).symm ?_
        intro w hw hadj
        rcases Finset.mem_insert.mp hw with hw | hw
        · exact hw
        · exfalso
          obtain ⟨C', hC'U, rfl⟩ := Finset.mem_image.mp hw
          have e1 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk (f C) = C :=
            (ConnectedComponent.mem_supp_iff C (f C)).mp (hfmem C)
          have e2 : (G.induce ((S : Set α)ᶜ)).connectedComponentMk (f C') = C' :=
            (ConnectedComponent.mem_supp_iff C' (f C')).mp (hfmem C')
          have hadj' : (G.induce ((S : Set α)ᶜ)).Adj (f C) (f C') := hadj
          have : C = C' := by
            rw [← e1, ← e2, ConnectedComponent.connectedComponentMk_eq_of_adj hadj']
          exact hCU (this ▸ hC'U)
  have htree : (G.induce ((insert s (Finset.univ.image g) : Finset α) : Set α)).IsTree :=
    key Finset.univ
  have hle := le_largestInducedTreeSize G htree
  have hcard : (insert s (Finset.univ.image g) : Finset α).card =
      1 + Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
    rw [Finset.card_insert_of_notMem hs_notmem,
      Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.add_comm _ _
  rw [fintype_card_connectedComponent_eq_natCard]
  omega

/-! ## Target 3: non-tough minimum cuts give large induced trees -/

/-- A minimum separator `S` which is not the complement of a single vertex satisfies
`|S| < n - 1`. -/
theorem minCut_card_lt (G : SimpleGraph α) (hconn : G.Connected) (S : Finset α)
    (hmin : S.card = vertexConnectivity G) (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected) :
    S.card < Fintype.card α - 1 := by
  obtain ⟨x⟩ := hconn.nonempty
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hκ : vertexConnectivity G ≤ Fintype.card α - 1 := by
    apply vertexConnectivity_le_of_mem_cutSizes
    refine ⟨Finset.univ.erase x, ?_, Or.inr ?_⟩ <;>
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hne : S.card ≠ Fintype.card α - 1 := by
    intro h
    apply hsep
    have hcard : (Sᶜ).card = 1 := by
      rw [Finset.card_compl, h]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hset : ((S : Set α)ᶜ) = ({x} : Set α) := by
      rw [← Finset.coe_compl, hx]
      simp
    rw [hset]
    exact IsTree.of_subsingleton.connected
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  omega

/-- **Minimum-cut non-toughness**: if a minimum separator of a connected graph leaves at
least `κ + 2` components, then `tree(G) ≥ κ + 3`. -/
theorem conjecture199_of_minCut_non_tough (G : SimpleGraph α) (hconn : G.Connected)
    (S : Finset α) (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hnt : vertexConnectivity G + 2 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  have hlt := minCut_card_lt G hconn S hmin hsep
  have h2 := minCut_star_le_tree G hconn S hsep hmin hlt
  omega

/-- The same hypotheses prove `Conjecture199Statement G` (the conjecture's hypothesis is
then impossible). -/
theorem conjecture199Statement_of_minCut_non_tough (G : SimpleGraph α) (hconn : G.Connected)
    (S : Finset α) (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hnt : vertexConnectivity G + 2 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    Conjecture199Statement G := by
  intro _ hhyp
  exfalso
  have h := conjecture199_of_minCut_non_tough G hconn S hmin hsep hnt
  omega

/-! ## Target 4: split graphs

We work with two finite sets `A`, `B` and a relation `R` (in the application, `A = K`,
`B = I` and `R x i` is adjacency).  The star and double-star bounds say
`1 + d x ≤ tree` and `2 + |D x ∆ D y| ≤ tree`, where `D x = B.filter (R x)`.
The counting argument below shows that together with `|A| + 2 ≤ |B|`,
`κ ≤ |A|` and `κ ≤ r i` this forces `κ + 3 ≤ tree`. -/

section Counting

open scoped symmDiff

variable {β : Type*} [DecidableEq β]

/-- Double counting of the incidence sum: `Σ_x |D x| = Σ_i r i`. -/
private lemma sum_degrees_eq (A B : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ x ∈ A, (B.filter (R x)).card = ∑ i ∈ B, (A.filter (fun x => R x i)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A difference of two `R`-neighbourhoods as a filter. -/
private lemma sdiff_filter (B : Finset β) (R : β → β → Prop) [DecidableRel R] (x y : β) :
    B.filter (R x) \ B.filter (R y) = B.filter (fun i => R x i ∧ ¬ R y i) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- Double counting: `Σ_{x,y} |D x \ D y| = Σ_i r i * (m - r i)`. -/
private lemma sum_sdiff_card (A B : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) \ (B.filter (R y))).card
      = ∑ i ∈ B, (A.filter (fun x => R x i)).card *
          (A.card - (A.filter (fun x => R x i)).card) := by
  have h1 : ∀ x y, ((B.filter (R x)) \ (B.filter (R y))).card
      = ∑ i ∈ B, (if R x i then 1 else 0) * (if R y i then 0 else 1) := by
    intro x y
    rw [sdiff_filter, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : R x i <;> by_cases hy : R y i <;> simp [hx, hy]
  simp_rw [h1]
  -- move the `i`-sum to the outside
  have hinner : ∀ x, ∑ y ∈ A, ∑ i ∈ B, (if R x i then 1 else 0) * (if R y i then 0 else 1)
      = ∑ i ∈ B, ∑ y ∈ A, (if R x i then 1 else 0) * (if R y i then 0 else 1) :=
    fun x => Finset.sum_comm
  simp only [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [← Finset.card_filter]
  · have hsecond : ∑ y ∈ A, (if R y i then 0 else 1) =
        (A.filter (fun y => ¬ R y i)).card := by
      have h : ∀ y, (if R y i then 0 else 1) = (if ¬ R y i then 1 else 0) := by
        intro y
        by_cases h : R y i <;> simp [h]
      simp only [h]
      exact (Finset.card_filter (s := A) (p := fun y => ¬ R y i)).symm
    rw [hsecond]
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun y => R y i)
    omega

/-- Splitting a symmetric difference into two disjoint differences. -/
private lemma symmDiff_card (s t : Finset β) :
    (s ∆ t).card = (s \ t).card + (t \ s).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

/-- The counting core: star and double-star bounds force `κ + 3 ≤ tree`. -/
private lemma split_counting (A B : Finset β) (R : β → β → Prop) [DecidableRel R]
    {κ tree : ℕ} (hm2 : A.card + 2 ≤ B.card) (hκA : κ ≤ A.card)
    (hκB : ∀ i ∈ B, κ ≤ (A.filter (fun x => R x i)).card)
    (hstar : ∀ x ∈ A, 1 + (B.filter (R x)).card ≤ tree)
    (hdouble : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      2 + ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ tree)
    (hκpos : 0 < κ) : κ + 3 ≤ tree := by
  classical
  set m := A.card with hm
  set c := B.card with hc
  set r : β → ℕ := fun i => (A.filter (fun x => R x i)).card with hr
  have hsum : ∑ x ∈ A, (B.filter (R x)).card = ∑ i ∈ B, r i := sum_degrees_eq A B R
  by_contra hcon
  push Not at hcon
  -- bounds from the star and double-star hypotheses
  have hd : ∀ x ∈ A, (B.filter (R x)).card ≤ κ + 1 := by
    intro x hx
    have := hstar x hx
    omega
  have hp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ κ := by
    intro x hx y hy hxy
    have := hdouble x hx y hy hxy
    omega
  -- the incidence sum is between `(m+2)κ` and `m(κ+1)`
  have hTge : (m + 2) * κ ≤ ∑ x ∈ A, (B.filter (R x)).card := by
    rw [hsum]
    calc (m + 2) * κ ≤ c * κ := by rw [hm, hc]; exact Nat.mul_le_mul_right _ hm2
      _ = ∑ _i ∈ B, κ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ B, r i := Finset.sum_le_sum fun i hi => hκB i hi
  have hTle : ∑ x ∈ A, (B.filter (R x)).card ≤ m * (κ + 1) := by
    calc ∑ x ∈ A, (B.filter (R x)).card ≤ ∑ _x ∈ A, (κ + 1) := Finset.sum_le_sum hd
      _ = m * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul, ← hm]
  have hmκ : 2 * κ ≤ m := by
    have h := hTge.trans hTle
    rw [Nat.add_mul, Nat.mul_succ] at h
    omega
  have hmpos : 0 < m := by omega
  -- the pair-sum identity
  have hpairsum : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
      = 2 * ∑ i ∈ B, r i * (m - r i) := by
    have hsymm : ∀ x y, ((B.filter (R x)) ∆ (B.filter (R y))).card
        = ((B.filter (R x)) \ (B.filter (R y))).card
          + ((B.filter (R y)) \ (B.filter (R x))).card := fun x y => symmDiff_card _ _
    simp_rw [hsymm, Finset.sum_add_distrib]
    have hswap : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R y)) \ (B.filter (R x))).card
        = ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) \ (B.filter (R y))).card := by
      rw [Finset.sum_comm]
    rw [hswap, ← two_mul]
    congr 1
    simpa [hr, hm] using sum_sdiff_card A B R
  -- upper bound on the pair sum
  have hpairle : ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
      ≤ m * (m - 1) * κ := by
    have hstep : ∀ x ∈ A,
        ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card ≤ (m - 1) * κ := by
      intro x hx
      rw [← Finset.sum_erase_add (s := A) (a := x)
        (f := fun y => ((B.filter (R x)) ∆ (B.filter (R y))).card) hx]
      have hdiag : ((B.filter (R x)) ∆ (B.filter (R x))).card = 0 := by simp
      rw [hdiag, Nat.add_zero]
      have h1 : ∑ y ∈ A.erase x, ((B.filter (R x)) ∆ (B.filter (R y))).card
          ≤ ∑ _y ∈ A.erase x, κ := by
        apply Finset.sum_le_sum
        intro y hy
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        exact hp x hx y (Finset.mem_of_mem_erase hy) hyx.symm
      have h2 : ∑ _y ∈ A.erase x, κ = (m - 1) * κ := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, ← hm, Nat.mul_comm]
      exact h1.trans (le_of_eq h2)
    calc ∑ x ∈ A, ∑ y ∈ A, ((B.filter (R x)) ∆ (B.filter (R y))).card
        ≤ ∑ _x ∈ A, (m - 1) * κ := Finset.sum_le_sum hstep
      _ = m * (m - 1) * κ := by
          rw [Finset.sum_const, smul_eq_mul, ← hm]
          ring
  -- lower bound on the pair sum
  have hA : κ * ∑ i ∈ B, (m - r i) ≤ ∑ i ∈ B, r i * (m - r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_right _ (hκB i hi)
  have hB : ∑ i ∈ B, (m - r i) = c * m - ∑ i ∈ B, r i := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => by
      have h : (A.filter (fun x => R x i)).card ≤ A.card := Finset.card_filter_le _ _
      rwa [hr, hm]), Finset.sum_const, smul_eq_mul, hc]
  have hC : ∑ i ∈ B, r i ≤ m * (κ + 1) := hsum ▸ hTle
  have hD : m * (m + 1 - κ) ≤ c * m - ∑ i ∈ B, r i := by
    have h1 : c * m - m * (κ + 1) ≤ c * m - ∑ i ∈ B, r i :=
      Nat.sub_le_sub_left hC _
    have h2 : m * (m + 1 - κ) ≤ c * m - m * (κ + 1) := by
      have hcm : c * m - m * (κ + 1) = m * (c - (κ + 1)) := by
        rw [Nat.mul_comm c m, ← Nat.mul_sub_left_distrib]
      rw [hcm]
      apply Nat.mul_le_mul_left
      omega
    exact h2.trans h1
  have hE : m * (m - 1) * κ < 2 * (κ * (m * (m + 1 - κ))) := by
    have ht : (m + 1 - κ) + κ = m + 1 := Nat.sub_add_cancel (by omega)
    have hm1 : (m - 1) + 1 = m := Nat.succ_pred_eq_of_pos hmpos
    have h2t : m - 1 < 2 * (m + 1 - κ) := by omega
    have hpos : 0 < m * κ := Nat.mul_pos hmpos hκpos
    calc m * (m - 1) * κ = (m * κ) * (m - 1) := by ring
      _ < (m * κ) * (2 * (m + 1 - κ)) := (Nat.mul_lt_mul_left hpos).mpr h2t
      _ = 2 * (κ * (m * (m + 1 - κ))) := by ring
  have h1 : 2 * (κ * (m * (m + 1 - κ))) ≤ 2 * ∑ i ∈ B, r i * (m - r i) := by
    have hD' : κ * (m * (m + 1 - κ)) ≤ κ * (c * m - ∑ i ∈ B, r i) :=
      Nat.mul_le_mul_left κ hD
    have hA' : κ * (c * m - ∑ i ∈ B, r i) ≤ ∑ i ∈ B, r i * (m - r i) := by
      rw [← hB]
      exact hA
    exact Nat.mul_le_mul_left 2 (hD'.trans hA')
  have hpairle' : 2 * ∑ i ∈ B, r i * (m - r i) ≤ m * (m - 1) * κ := hpairsum ▸ hpairle
  omega

end Counting

/-! ## Target 4: split graphs (graph side) -/

/-- For a connected nontrivial graph, `κ(G) > 0`. -/
theorem vertexConnectivity_pos_of_connected {G : SimpleGraph α} [Nontrivial α]
    (hconn : G.Connected) : 0 < vertexConnectivity G := by
  classical
  obtain ⟨x⟩ := hconn.nonempty
  have hcardx : (Finset.univ.erase x).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hne : (cutSizes G).Nonempty :=
    ⟨Fintype.card α - 1, ⟨Finset.univ.erase x, hcardx, Or.inr hcardx⟩⟩
  have hmem : vertexConnectivity G ∈ cutSizes G := by
    unfold vertexConnectivity
    rw [ite_eq_left hconn]
    exact Nat.sInf_mem hne
  by_contra h
  have hκ0 : vertexConnectivity G = 0 := by omega
  obtain ⟨S, hS, hsep | hcard⟩ := hκ0 ▸ hmem
  · have hS' : S = ∅ := Finset.card_eq_zero.mp hS
    subst hS'
    apply hsep
    have hset : ((↑(∅ : Finset α)) : Set α)ᶜ = (Set.univ : Set α) := by simp
    rw [hset]
    have hiso : G.induce (Set.univ : Set α) ≃g G :=
      ⟨Equiv.Set.univ α, by intro a b; rfl⟩
    exact hiso.connected_iff.mpr hconn
  · have hcard2 : S.card = Fintype.card α - 1 := hcard
    have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
    omega

/-- In a split graph with an independent set of at least two vertices, `κ(G) ≤ |K|`. -/
private lemma vertexConnectivity_le_card_of_split (G : SimpleGraph α)
    (K I : Finset α) (hdisj : Disjoint K I) (hunion : K ∪ I = Finset.univ)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j) (h2 : 2 ≤ I.card) :
    vertexConnectivity G ≤ K.card := by
  classical
  apply vertexConnectivity_le_of_mem_cutSizes
  refine ⟨K, rfl, Or.inl ?_⟩
  have hset : ((K : Set α)ᶜ) = (I : Set α) := by
    ext x
    rw [Set.mem_compl_iff, Finset.mem_coe]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with h | h
      · exact absurd h hx
      · exact h
    · intro hx hK
      exact Finset.disjoint_left.mp hdisj hK hx
  rw [hset]
  intro hconnI
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hnoedge : ∀ u v : ↥(I : Set α), ¬ (G.induce (I : Set α)).Adj u v := by
    intro u v huv
    exact hIindep u.1 u.2 v.1 v.2 (fun h => huv.ne (Subtype.ext h)) huv
  have heq : ∀ u v : ↥(I : Set α), (G.induce (I : Set α)).Reachable u v → u = v := by
    intro u v hR
    obtain ⟨p⟩ := hR
    induction p with
    | nil => rfl
    | cons hh _ _ => exact absurd hh (hnoedge _ _)
  exact hij (congrArg Subtype.val (heq ⟨i, hi⟩ ⟨j, hj⟩ (hconnI _ _)))

/-- In a split graph, `κ(G)` is at most the degree of every vertex of the independent set. -/
private lemma vertexConnectivity_le_degree_of_split (G : SimpleGraph α) [DecidableRel G.Adj]
    (K I : Finset α) (hdisj : Disjoint K I) (hunion : K ∪ I = Finset.univ)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j) :
    ∀ i ∈ I, vertexConnectivity G ≤ (K.filter (fun x => G.Adj x i)).card := by
  classical
  have hIK' : ∀ x, x ∈ I → x ∉ K := fun x hx => Finset.disjoint_right.mp hdisj hx
  intro i hi
  set N := K.filter (fun x => G.Adj x i) with hN
  have hiN : i ∉ N := by
    simp only [hN, Finset.mem_filter]
    rintro ⟨hK, -⟩
    exact hIK' i hi hK
  apply vertexConnectivity_le_of_mem_cutSizes
  by_cases h : (Nᶜ : Finset α) = {i}
  · refine ⟨N, rfl, Or.inr ?_⟩
    have hcard : (Nᶜ : Finset α).card = 1 := by rw [h]; simp
    rw [Finset.card_compl] at hcard
    omega
  · refine ⟨N, rfl, Or.inl ?_⟩
    have hiNc : i ∈ (Nᶜ : Finset α) := Finset.mem_compl.mpr hiN
    have hex : ∃ j ∈ (Nᶜ : Finset α), j ≠ i := by
      by_contra h'
      push Not at h'
      exact h (Finset.eq_singleton_iff_unique_mem.mpr ⟨hiNc, fun j hj => h' j hj⟩)
    obtain ⟨j, hj, hji⟩ := hex
    intro hconnH
    let vi : ↥((N : Set α)ᶜ) := ⟨i, by simpa using hiNc⟩
    let vj : ↥((N : Set α)ᶜ) := ⟨j, by simpa using hj⟩
    -- `i` is isolated in `G - N`
    have hiIsolated : ∀ w : ↥((N : Set α)ᶜ), ¬ (G.induce ((N : Set α)ᶜ)).Adj vi w := by
      intro w hw
      have hadj : G.Adj i w.1 := hw
      have hwN : w.1 ∈ N := by
        by_contra hw'
        rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ w.1) with hK | hI
        · exact hw' (by simp only [hN, Finset.mem_filter]; exact ⟨hK, hadj.symm⟩)
        · exact hIindep i hi w.1 hI (fun hiu => hadj.ne hiu) hadj
      have hwNc : w.1 ∉ N := w.2
      exact hwNc hwN
    -- a walk starting at an isolated vertex never moves
    have hwalk_eq : ∀ {a b : ↥((N : Set α)ᶜ)},
        (∀ w, ¬ (G.induce ((N : Set α)ᶜ)).Adj a w) →
        (G.induce ((N : Set α)ᶜ)).Walk a b → a = b := by
      intro a b ha q
      induction q with
      | nil => rfl
      | cons hh _ _ => exact absurd hh (ha _)
    obtain ⟨q⟩ := hconnH vi vj
    have heqj : vi = vj := hwalk_eq hiIsolated q
    exact hji (congrArg Subtype.val heqj).symm

/-- The star with centre `x ∈ K` and leaves `D x` is an induced tree. -/
private lemma split_star_le_tree (G : SimpleGraph α) [DecidableRel G.Adj]
    (K I : Finset α) (hdisj : Disjoint K I)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j)
    {x : α} (hx : x ∈ K) :
    1 + (I.filter (fun i => G.Adj x i)).card ≤ largestInducedTreeSize G := by
  classical
  have hKx : x ∉ I := Finset.disjoint_left.mp hdisj hx
  have key : ∀ U : Finset α, U ⊆ I.filter (fun i => G.Adj x i) →
      (G.induce ((insert x U : Finset α) : Set α)).IsTree := by
    intro U hU
    induction U using Finset.induction with
    | empty =>
        have hsingle : (((insert x ∅ : Finset α)) : Set α) = {x} := by simp
        rw [hsingle]
        exact IsTree.of_subsingleton
    | insert i U hiU ih =>
        have hU' : U ⊆ I.filter (fun i => G.Adj x i) :=
          fun a ha => hU (Finset.mem_insert_of_mem ha)
        have hiD : i ∈ I.filter (fun i => G.Adj x i) := hU (Finset.mem_insert_self i U)
        have hiI : i ∈ I := (Finset.mem_filter.mp hiD).1
        have hxi : G.Adj x i := (Finset.mem_filter.mp hiD).2
        have hnotmem : i ∉ insert x U := by
          simp only [Finset.mem_insert]
          rintro (h | h)
          · exact hKx (h ▸ hiI)
          · exact hiU h
        rw [Finset.insert_comm]
        refine isTree_insert_leaf G (ih hU') hnotmem (Finset.mem_insert_self x U)
          hxi.symm ?_
        intro w hw hadj
        rcases Finset.mem_insert.mp hw with hw | hw
        · exact hw
        · exfalso
          have hwI : w ∈ I := (Finset.mem_filter.mp (hU (Finset.mem_insert_of_mem hw))).1
          exact hIindep i hiI w hwI (fun h => hiU (h ▸ hw)) hadj
  have hcard : (insert x (I.filter (fun i => G.Adj x i)) : Finset α).card
      = 1 + (I.filter (fun i => G.Adj x i)).card := by
    rw [Finset.card_insert_of_notMem, Nat.add_comm]
    intro h
    exact hKx (Finset.mem_filter.mp h).1
  have := le_largestInducedTreeSize G (key _ (Finset.Subset.refl _))
  omega

/-- The double star with centres `x, y ∈ K` and leaves `D x ∆ D y` is an induced tree. -/
private lemma split_double_le_tree (G : SimpleGraph α) [DecidableRel G.Adj]
    (K I : Finset α) (hdisj : Disjoint K I)
    (hKclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j)
    {x y : α} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    2 + ((I.filter (fun i => G.Adj x i)) ∆ (I.filter (fun i => G.Adj y i))).card
      ≤ largestInducedTreeSize G := by
  classical
  have hKx : x ∉ I := Finset.disjoint_left.mp hdisj hx
  have hKy : y ∉ I := Finset.disjoint_left.mp hdisj hy
  set Dx : Finset α := I.filter (fun i => G.Adj x i) with hDx
  set Dy : Finset α := I.filter (fun i => G.Adj y i) with hDy
  have hbase : (G.induce ({x, y} : Set α)).IsTree :=
    induced_pair_isTree G (hKclique x hx y hy hxy)
  have key : ∀ U : Finset α, U ⊆ Dx ∆ Dy →
      (G.induce ((insert x (insert y U) : Finset α) : Set α)).IsTree := by
    intro U hU
    induction U using Finset.induction with
    | empty =>
        have hset : (((insert x (insert y ∅) : Finset α)) : Set α) = {x, y} := by simp
        rw [hset]
        exact hbase
    | insert i U hiU ih =>
        have hU' : U ⊆ Dx ∆ Dy := fun a ha => hU (Finset.mem_insert_of_mem ha)
        have hiD : i ∈ Dx ∆ Dy := hU (Finset.mem_insert_self i U)
        have hiI : i ∈ I := by
          rcases Finset.mem_symmDiff.mp hiD with ⟨h, -⟩ | ⟨h, -⟩
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        have hnotmem : i ∉ insert x (insert y U) := by
          simp only [Finset.mem_insert]
          rintro (h | h | h)
          · exact hKx (h ▸ hiI)
          · exact hKy (h ▸ hiI)
          · exact hiU h
        -- exactly one of `x`, `y` is adjacent to `i`
        have hxor : (G.Adj x i ∧ ¬ G.Adj y i) ∨ (G.Adj y i ∧ ¬ G.Adj x i) := by
          rcases Finset.mem_symmDiff.mp hiD with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Or.inl ⟨(Finset.mem_filter.mp h1).2, fun hc => h2 ?_⟩
            exact Finset.mem_filter.mpr ⟨hiI, hc⟩
          · refine Or.inr ⟨(Finset.mem_filter.mp h1).2, fun hc => h2 ?_⟩
            exact Finset.mem_filter.mpr ⟨hiI, hc⟩
        -- the attachment: `x` if `i` is adjacent to `x`, otherwise `y`
        have hxory : G.Adj x i ∨ G.Adj y i := hxor.elim (fun hc => Or.inl hc.1) (fun hc => Or.inr hc.1)
        have ht_mem : (if G.Adj x i then x else y) ∈ insert x (insert y U) := by
          by_cases h : G.Adj x i
          · simp [h]
          · simp [h]
        have ht_adj : G.Adj i (if G.Adj x i then x else y) := by
          by_cases h : G.Adj x i
          · simp [h, h.symm]
          · have hyi : G.Adj y i := hxory.resolve_left h
            simp [h, hyi.symm]
        rw [Finset.insert_comm y i U, Finset.insert_comm x i (insert y U)]
        refine isTree_insert_leaf G (ih hU') hnotmem ht_mem ht_adj ?_
        intro w hw hadj
        rcases Finset.mem_insert.mp hw with hw | hw
        · -- `w = x`
          have hwx : w = x := hw
          rw [hwx] at hadj ⊢
          by_cases h : G.Adj x i
          · simp [h]
          · exact absurd hadj.symm h
        rcases Finset.mem_insert.mp hw with hw | hw
        · -- `w = y`
          have hwy : w = y := hw
          rw [hwy] at hadj ⊢
          by_cases h : G.Adj x i
          · exact absurd hadj.symm (hxor.resolve_right (fun hc => hc.2 h)).2
          · simp [h]
        · exfalso
          have hwI : w ∈ I := by
            rcases Finset.mem_symmDiff.mp (hU (Finset.mem_insert_of_mem hw)) with h1 | h1
            · exact (Finset.mem_filter.mp h1.1).1
            · exact (Finset.mem_filter.mp h1.1).1
          exact hIindep i hiI w hwI (fun h => hiU (h ▸ hw)) hadj
  have hcard : (insert x (insert y (Dx ∆ Dy)) : Finset α).card = 2 + (Dx ∆ Dy).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · omega
    · -- y ∉ Dx ∆ Dy
      intro h
      exact hKy (by
        rcases Finset.mem_symmDiff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1)
    · -- x ∉ insert y (Dx ∆ Dy)
      simp only [Finset.mem_insert]
      rintro (h | h)
      · exact hxy h
      · rcases Finset.mem_symmDiff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hKx (Finset.mem_filter.mp h1).1
        · exact hKx (Finset.mem_filter.mp h1).1
  have := le_largestInducedTreeSize G (key _ (Finset.Subset.refl _))
  omega

/-- **Target 4**: in a connected split graph with `|I| ≥ |K| + 2`, the largest induced
tree has at least `κ(G) + 3` vertices. -/
theorem conjecture199_of_split_non_tough (G : SimpleGraph α) [Nontrivial α]
    [DecidableRel G.Adj] (K I : Finset α) (hdisj : Disjoint K I)
    (hunion : K ∪ I = Finset.univ)
    (hKclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j)
    (hconn : G.Connected) (hc : K.card + 2 ≤ I.card) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  have h2I : 2 ≤ I.card := by omega
  exact split_counting K I G.Adj hc
    (vertexConnectivity_le_card_of_split G K I hdisj hunion hIindep h2I)
    (vertexConnectivity_le_degree_of_split G K I hdisj hunion hIindep)
    (fun x hx => split_star_le_tree G K I hdisj hIindep hx)
    (fun x hx y hy hxy => split_double_le_tree G K I hdisj hKclique hIindep hx hy hxy)
    (vertexConnectivity_pos_of_connected hconn)

/-- Split graphs with `|I| ≥ |K| + 2` satisfy `Conjecture199Statement`. -/
theorem conjecture199Statement_of_split_non_tough (G : SimpleGraph α) [Nontrivial α]
    [DecidableRel G.Adj] (K I : Finset α) (hdisj : Disjoint K I)
    (hunion : K ∪ I = Finset.univ)
    (hKclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hIindep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj i j)
    (hconn : G.Connected) (hc : K.card + 2 ≤ I.card) :
    Conjecture199Statement G := by
  intro _ hhyp
  exfalso
  have h := conjecture199_of_split_non_tough G K I hdisj hunion hKclique hIindep hconn hc
  omega

open ProofGen.Conjecture199.Toughness

set_option linter.style.haveILetI false

/-! ## A walk from a list whose consecutive entries are adjacent -/

/-- If consecutive vertices of `a :: L` are adjacent, there is a walk from `a` whose support
is exactly `a :: L`. -/
private lemma w3c_exists_walk_of_isChain {G : SimpleGraph α} :
    ∀ (L : List α) (a : α), (a :: L).IsChain G.Adj → ∃ b, ∃ p : G.Walk a b, p.support = a :: L
  | [], a, _ => ⟨a, Walk.nil, rfl⟩
  | b :: L, a, h => by
      rw [List.isChain_cons] at h
      obtain ⟨hhead, htail⟩ := h
      have hab : G.Adj a b := hhead b rfl
      obtain ⟨c, p, hp⟩ := w3c_exists_walk_of_isChain L b htail
      exact ⟨c, Walk.cons hab p, by rw [Walk.support_cons, hp]⟩

/-! ## Hamiltonian paths through cliques -/

/-- In a clique `K`, for `u w ∈ K` with `u ≠ w` (or `K` a singleton) there is a path from `u`
to `w` whose vertex set is exactly `K`. -/
private lemma w3c_exists_isPath_of_isClique {G : SimpleGraph α} {K : Finset α} {u w : α}
    (hclique : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (hu : u ∈ K) (hw : w ∈ K) (hne : u ≠ w ∨ K.card = 1) :
    ∃ p : G.Walk u w, p.IsPath ∧ p.support.toFinset = K := by
  classical
  have key : ∀ n, ∀ (K : Finset α) (u w : α), K.card = n → u ∈ K → w ∈ K → u ≠ w →
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) →
      ∃ p : G.Walk u w, p.IsPath ∧ p.support.toFinset = K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K u w hK hu hw huw hcl
      have h2 : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨u, hu, w, hw, huw⟩
      rcases Nat.lt_or_eq_of_le h2 with h2lt | h2eq
      · -- at least three vertices: remove `w`, attach it at the end
        have h2' : 2 ≤ (K.erase w).card := by rw [Finset.card_erase_of_mem hw, hK]; omega
        have hzex : ∃ z ∈ K.erase w, z ≠ u := by
          by_contra h
          push Not at h
          have hsub : K.erase w ⊆ {u} := fun z hz => by
            rw [Finset.mem_singleton]; exact h z hz
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hcard
          omega
        obtain ⟨z, hz, hzu⟩ := hzex
        have hzK : z ∈ K := Finset.mem_of_mem_erase hz
        have hzw : z ≠ w := Finset.ne_of_mem_erase hz
        have hu' : u ∈ K.erase w := Finset.mem_erase.mpr ⟨huw, hu⟩
        have hlt : (K.erase w).card < n := by
          rw [Finset.card_erase_of_mem hw, hK]; omega
        obtain ⟨p, hp, hpsupp⟩ := ih (K.erase w).card hlt (K.erase w) u z rfl hu' hz hzu.symm
          (fun a ha b hb hab => hcl a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
        have hzw' : G.Adj z w := hcl z hzK w hw hzw
        have hw' : w ∉ p.support := by
          intro h
          have h' : w ∈ p.support.toFinset := List.mem_toFinset.mpr h
          rw [hpsupp] at h'
          exact Finset.notMem_erase w K h'
        refine ⟨p.concat hzw', hp.concat hw' hzw', ?_⟩
        rw [Walk.support_concat, List.toFinset_append, hpsupp]
        have hsingle : ([w] : List α).toFinset = {w} := by simp
        rw [hsingle, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hw]
      · -- exactly two vertices: `K = {u, w}`
        have hsub : ({u, w} : Finset α) ⊆ K := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hu
          · rw [Finset.mem_singleton] at ht'
            exact ht' ▸ hw
        have hcard2 : ({u, w} : Finset α).card = 2 := by
          rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact huw),
            Finset.card_singleton]
        have hKuw : ({u, w} : Finset α) = K :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← hKuw]
        have huv : G.Adj u w := hcl u hu w hw huw
        exact ⟨huv.toWalk, huv.isPath_toWalk, by simp⟩
  rcases hne with huw | h1
  · exact key K.card K u w rfl hu hw huw hclique
  · -- `K` is a singleton
    have hK1 : K = {u} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      rw [hz] at hu ⊢
      rw [Finset.mem_singleton] at hu
      rw [hu]
    have hwu : w = u := by
      rw [hK1, Finset.mem_singleton] at hw
      exact hw
    subst hwu
    rw [hK1]
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp⟩

/-! ## Step A: entry/exit vertices in a block -/

private lemma w3c_endpoints {G : SimpleGraph α} {S : Finset α} {κ : ℕ}
    (C : Fin (κ + 1) → SubComp G S) (hCinj : Function.Injective C)
    (s : Fin κ → ↥(S : Set α))
    (K : Fin (κ + 1) → Finset α)
    (hK_mem : ∀ (i : Fin (κ+1)) (v : α),
      v ∈ K i ↔ ∃ h : v ∈ (S : Set α)ᶜ, (⟨v, h⟩ : ↥((S : Set α)ᶜ)) ∈ C i)
    (hK_clique : ∀ (i : Fin (κ+1)) {a b : α}, a ∈ K i → b ∈ K i → a ≠ b → G.Adj a b)
    (hK_not_adj : ∀ ⦃i j : Fin (κ+1)⦄, i ≠ j → ∀ ⦃a b : α⦄,
      a ∈ K i → b ∈ K j → ¬ G.Adj a b)
    (z : Fin κ → Fin (κ + 1) → ↥((S : Set α)ᶜ))
    (hzK : ∀ (j : Fin κ) (i : Fin (κ+1)), (z j i : α) ∈ K i)
    (hz_inj : ∀ (j : Fin κ), Function.Injective (fun i : Fin (κ+1) => (z j i : α)))
    (hz_not_mem_K : ∀ ⦃j : Fin κ⦄ ⦃i k : Fin (κ+1)⦄, k ≠ i → (z j i : α) ∉ K k)
    (hzAdj : ∀ (j : Fin κ) (i : Fin (κ+1)), G.Adj (s j) (z j i))
    (htree : largestInducedTreeSize G ≤ κ + 2)
    (i : Fin (κ + 1)) :
    ∃ u w : α, u ∈ K i ∧ w ∈ K i ∧
      (∀ (j : Fin κ), i.val = j.val + 1 → G.Adj (s j) u) ∧
      (∀ (j : Fin κ), i.val = j.val → G.Adj (s j) w) ∧
      (u ≠ w ∨ (K i).card = 1) := by
  classical
  have hKne : ∀ i : Fin (κ+1), (K i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := (C i).nonempty_supp
    exact ⟨x, (hK_mem i x).mpr ⟨x.2, hx⟩⟩
  have hKsub : ∀ (i : Fin (κ+1)) {x : α}, x ∈ K i → x ∈ (S : Set α)ᶜ := by
    intro i x hx
    exact ((hK_mem i x).mp hx).choose
  have hKdisj : ∀ ⦃i j : Fin (κ+1)⦄, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hi, hci⟩ := (hK_mem i x).mp hxi
    obtain ⟨hj, hcj⟩ := (hK_mem j x).mp hxj
    have hsub : (⟨x, hi⟩ : ↥((S : Set α)ᶜ)) = ⟨x, hj⟩ := Subtype.ext rfl
    rw [← hsub] at hcj
    exact hij (hCinj (ConnectedComponent.eq_of_common_vertex hci hcj))
  have hsK : ∀ (j : Fin κ) (i : Fin (κ+1)), (s j : α) ∉ K i := by
    intro j i h
    obtain ⟨h', -⟩ := (hK_mem i _).mp h
    exact h' (s j).2
  let Nin : Finset α := (K i).filter (fun v => ∀ j : Fin κ, i.val = j.val + 1 → G.Adj (s j) v)
  let Nout : Finset α := (K i).filter (fun v => ∀ j : Fin κ, i.val = j.val → G.Adj (s j) v)
  have hNin_ne : Nin.Nonempty := by
    by_cases h0 : i.val = 0
    · obtain ⟨x, hx⟩ := hKne i
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, fun j hj => by omega⟩⟩
    · let j : Fin κ := ⟨i.val - 1, by have := i.isLt; omega⟩
      refine ⟨z j i, Finset.mem_filter.mpr ⟨hzK j i, fun j' hj' => ?_⟩⟩
      have hjeq : j' = j := Fin.ext (by simp [j]; omega)
      rw [hjeq]
      exact hzAdj j i
  have hNout_ne : Nout.Nonempty := by
    by_cases hκ : i.val = κ
    · obtain ⟨x, hx⟩ := hKne i
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, fun j hj => by have := j.isLt; omega⟩⟩
    · have hlt : i.val < κ := by have := i.isLt; omega
      let j : Fin κ := ⟨i.val, hlt⟩
      refine ⟨z j i, Finset.mem_filter.mpr ⟨hzK j i, fun j' hj' => ?_⟩⟩
      have hjeq : j' = j := Fin.ext (by simp [j]; omega)
      rw [hjeq]
      exact hzAdj j i
  by_cases hpair : ∃ a ∈ Nin, ∃ b ∈ Nout, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hpair
    exact ⟨a, b, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1,
      fun j hj => (Finset.mem_filter.mp ha).2 j hj,
      fun j hj => (Finset.mem_filter.mp hb).2 j hj, Or.inl hab⟩
  · push Not at hpair
    obtain ⟨a0, ha0⟩ := hNin_ne
    have ha0' : a0 ∈ Nout := by
      obtain ⟨b, hb⟩ := hNout_ne
      rw [hpair a0 ha0 b hb]
      exact hb
    have hNin_eq : Nin = {a0} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_singleton]
        obtain ⟨b, hb⟩ := hNout_ne
        exact (hpair x hx b hb).trans (hpair a0 ha0 b hb).symm
      · intro hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact ha0
    have hNout_eq : Nout = {a0} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_singleton]
        exact (hpair a0 ha0 x hx).symm
      · intro hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact ha0'
    by_cases hcard1 : (K i).card = 1
    · exact ⟨a0, a0, (Finset.mem_filter.mp ha0).1, (Finset.mem_filter.mp ha0).1,
        fun j hj => (Finset.mem_filter.mp ha0).2 j hj,
        fun j hj => (Finset.mem_filter.mp ha0').2 j hj, Or.inr hcard1⟩
    · exfalso
      have h2 : 2 ≤ (K i).card := by
        have := Finset.card_pos.mpr (hKne i)
        omega
      have hi0 : i.val ≠ 0 := by
        intro h0
        have hNinK : Nin = K i := by
          apply Finset.filter_true_of_mem
          intro x hx j hj
          omega
        have hc1 : (K i).card = 1 := by
          rw [← hNinK, hNin_eq]
          exact Finset.card_singleton a0
        exact hcard1 hc1
      have hiκ : i.val ≠ κ := by
        intro hκ
        have hNoutK : Nout = K i := by
          apply Finset.filter_true_of_mem
          intro x hx j hj
          have := j.isLt
          omega
        have hc1 : (K i).card = 1 := by
          rw [← hNoutK, hNout_eq]
          exact Finset.card_singleton a0
        exact hcard1 hc1
      have hlt : i.val < κ := by have := i.isLt; omega
      let i' : Fin κ := ⟨i.val, hlt⟩
      have ha0K : a0 ∈ K i := (Finset.mem_filter.mp ha0).1
      have hsa0 : G.Adj (s i') a0 := (Finset.mem_filter.mp ha0').2 i' rfl
      have hyex : ∃ y ∈ K i, y ≠ a0 := by
        by_contra h
        push Not at h
        have hsub : K i ⊆ {a0} := fun y hy => by
          rw [Finset.mem_singleton]
          exact h y hy
        have hcle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hcle
        omega
      obtain ⟨y, hyK, hya⟩ := hyex
      let L : Finset α := (Finset.univ.erase i).image (fun k : Fin (κ+1) => (z i' k : α)) ∪ {y}
      have hzimg : ∀ x ∈ (Finset.univ.erase i).image (fun k : Fin (κ+1) => (z i' k : α)),
          ∃ k : Fin (κ+1), k ≠ i ∧ x = (z i' k : α) := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨k, Finset.ne_of_mem_erase hk, rfl⟩
      have hyimg : y ∉ (Finset.univ.erase i).image (fun k : Fin (κ+1) => (z i' k : α)) := by
        intro h
        obtain ⟨k, hki, hky⟩ := hzimg y h
        have hyk : y ∈ K k := by rw [hky]; exact hzK i' k
        exact Finset.disjoint_left.mp (hKdisj (Ne.symm hki)) hyK hyk
      have hLcard : L.card = κ + 1 := by
        have himg : ((Finset.univ.erase i).image (fun k : Fin (κ+1) => (z i' k : α))).card = κ := by
          rw [Finset.card_image_of_injective _ (hz_inj i'),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        dsimp only [L]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hyimg),
          himg, Finset.card_singleton]
      have hsL : (s i' : α) ∉ L := by
        dsimp only [L]
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
          have : (s i' : α) ∈ K k := by rw [← hk]; exact hzK i' k
          exact hsK i' k this
        · rw [Finset.mem_singleton] at h
          have h2 : y ∈ (S : Set α)ᶜ := hKsub i hyK
          rw [← h] at h2
          exact h2 (s i').2
      have ha0L : a0 ∉ L := by
        dsimp only [L]
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨k, hki, hk⟩ := hzimg a0 h
          have ha0k : a0 ∈ K k := by rw [hk]; exact hzK i' k
          exact Finset.disjoint_left.mp (hKdisj (Ne.symm hki)) ha0K ha0k
        · rw [Finset.mem_singleton] at h
          exact hya h.symm
      have hne : ∀ x ∈ L, (G.Adj x (s i') ↔ ¬ G.Adj x a0) := by
        intro x hx
        dsimp only [L] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨k, hki, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨fun _ => hK_not_adj (Finset.ne_of_mem_erase hki) (hzK i' k) ha0K,
            fun _ => (hzAdj i' k).symm⟩
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          have hyN : y ∉ Nout := by rw [hNout_eq]; simp [hya]
          have hys : ¬ G.Adj y (s i') := fun h => hyN (Finset.mem_filter.mpr ⟨hyK, fun j hj => by
            have hjeq : j = i' := Fin.ext (by simp [i']; omega)
            rw [hjeq]
            exact h.symm⟩)
          constructor
          · intro h
            exact (hys h).elim
          · intro h
            exact (h (hK_clique i hyK ha0K hya)).elim
      have hsome : ∀ x ∈ L, G.Adj x (s i') ∨ G.Adj x a0 := by
        intro x hx
        dsimp only [L] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
          exact Or.inl (hzAdj i' k).symm
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact Or.inr (hK_clique i hyK ha0K hya)
      have hind : ∀ x ∈ L, ∀ x' ∈ L, x ≠ x' → ¬ G.Adj x x' := by
        intro x hx x' hx' hxx'
        dsimp only [L] at hx hx'
        rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hx' with hx' | hx'
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hx'
          exact hK_not_adj (fun h => hxx' (by rw [h])) (hzK i' k) (hzK i' k')
        · obtain ⟨k, hki, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_singleton] at hx'
          rw [hx']
          exact fun h => hK_not_adj (Finset.ne_of_mem_erase hki) (hzK i' k) hyK h
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          obtain ⟨k, hki, rfl⟩ := Finset.mem_image.mp hx'
          exact fun h => hK_not_adj (Ne.symm (Finset.ne_of_mem_erase hki)) hyK (hzK i' k) h
        · rw [Finset.mem_singleton] at hx hx'
          exact absurd (hx.trans hx'.symm) hxx'
      have hds := double_star_le_largestInducedTreeSize (G := G) (u := s i') (v := a0)
        hsa0 L hsL ha0L hne hsome hind
      omega

/-! ## Support endpoint lemmas -/

private lemma w3c_support_head {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    p.support.head? = some a := by
  cases p <;> rfl

private lemma w3c_support_getLast {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    p.support.getLast? = some b := by
  induction p with
  | nil => rfl
  | cons h p ih => cases p with
    | nil => rfl
    | cons h' q => exact ih

/-! ## Steps B–D: assembling block paths into a Hamiltonian path -/

/-- Given, for every block `K i` of `G - S`, a clique `K i` and a path `P i` through it with
entry `u i` / exit `w i` attached to the `s`-vertices, stitch the block paths and
`s`-vertices into one Hamiltonian path of `G`. -/
private lemma w3c_assemble {G : SimpleGraph α} {S : Finset α} {κ : ℕ}
    (C : Fin (κ + 1) → SubComp G S) (hCinj : Function.Injective C)
    (hCcard : Nat.card (SubComp G S) = κ + 1)
    (s : Fin κ → ↥(S : Set α)) (hsInj : Function.Injective s)
    (hScard : S.card = κ)
    (K : Fin (κ + 1) → Finset α)
    (hK_mem : ∀ (i : Fin (κ+1)) (v : α),
      v ∈ K i ↔ ∃ h : v ∈ (S : Set α)ᶜ, (⟨v, h⟩ : ↥((S : Set α)ᶜ)) ∈ C i)
    (hK_clique : ∀ (i : Fin (κ+1)) {a b : α}, a ∈ K i → b ∈ K i → a ≠ b → G.Adj a b)
    (u w : Fin (κ+1) → α)
    (hu : ∀ i, u i ∈ K i) (hw : ∀ i, w i ∈ K i)
    (hne : ∀ i, u i ≠ w i ∨ (K i).card = 1)
    (hin : ∀ (i : Fin (κ+1)) (j : Fin κ), i.val = j.val + 1 → G.Adj (s j) (u i))
    (hout : ∀ (i : Fin (κ+1)) (j : Fin κ), i.val = j.val → G.Adj (s j) (w i)) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  -- basic facts about the blocks
  have hKsub : ∀ (i : Fin (κ+1)) {x : α}, x ∈ K i → x ∈ (S : Set α)ᶜ := by
    intro i x hx
    exact ((hK_mem i x).mp hx).choose
  have hKdisj : ∀ ⦃i j : Fin (κ+1)⦄, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hi, hci⟩ := (hK_mem i x).mp hxi
    obtain ⟨hj, hcj⟩ := (hK_mem j x).mp hxj
    have hsub : (⟨x, hi⟩ : ↥((S : Set α)ᶜ)) = ⟨x, hj⟩ := Subtype.ext rfl
    rw [← hsub] at hcj
    exact hij (hCinj (ConnectedComponent.eq_of_common_vertex hci hcj))
  have hsK : ∀ (j : Fin κ) (i : Fin (κ+1)), (s j : α) ∉ K i := by
    intro j i h
    obtain ⟨h', -⟩ := (hK_mem i _).mp h
    exact h' (s j).2
  -- paths through each block
  have hPex : ∀ i : Fin (κ+1), ∃ p : G.Walk (u i) (w i), p.IsPath ∧ p.support.toFinset = K i :=
    fun i => w3c_exists_isPath_of_isClique (fun a ha b hb hab => hK_clique i ha hb hab)
      (hu i) (hw i) (hne i)
  choose P hPpath hPsupp using hPex
  have hPmem : ∀ (i : Fin (κ+1)) {v : α}, v ∈ (P i).support ↔ v ∈ K i := by
    intro i v
    rw [← List.mem_toFinset, hPsupp i]
  -- the interleaved list of all vertices
  let L : Fin (κ+1) → List α := Fin.induction (motive := fun _ => List α) (P 0).support
    (fun i ih => ih ++ [(s i : α)] ++ (P i.succ).support)
  -- membership characterisation and list invariants, proved together
  have hmain : ∀ i : Fin (κ+1),
      (∀ v, v ∈ L i ↔ (∃ k : Fin (κ+1), k.val ≤ i.val ∧ v ∈ K k) ∨
          (∃ j : Fin κ, j.val < i.val ∧ v = (s j : α))) ∧
      (L i).Nodup ∧ (L i).IsChain G.Adj ∧
      (L i).getLast? = some (w i) ∧ (L i).head? = some (u 0) := by
    intro i
    induction i using Fin.induction with
    | zero =>
        have hL0 : L 0 = (P 0).support := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro v
          rw [hL0, hPmem]
          constructor
          · intro hv
            exact Or.inl ⟨0, Nat.zero_le _, hv⟩
          · rintro (⟨k, hk, hv⟩ | ⟨j, hj, -⟩)
            · have hk0 : k = 0 := Fin.ext (by simpa using hk)
              rwa [hk0] at hv
            · exact absurd hj (by simp)
        · rw [hL0]; exact (hPpath 0).support_nodup
        · rw [hL0]; exact Walk.isChain_adj_support (P 0)
        · rw [hL0]; exact w3c_support_getLast (P 0)
        · rw [hL0]; exact w3c_support_head (P 0)
    | succ i ih =>
        obtain ⟨ihmem, ihnodup, ihchain, ihlack, ihhead⟩ := ih
        have hLs : L i.succ = L i.castSucc ++ [(s i : α)] ++ (P i.succ).support := rfl
        have hne0 : L i.castSucc ≠ [] := by
          intro h
          rw [h] at ihhead
          exact absurd ihhead (by simp)
        have hmem : ∀ v, v ∈ L i.succ ↔ (∃ k : Fin (κ+1), k.val ≤ i.succ.val ∧ v ∈ K k) ∨
            (∃ j : Fin κ, j.val < i.succ.val ∧ v = (s j : α)) := by
          intro v
          have hsucc : (i.succ : Fin (κ+1)).val = i.val + 1 := rfl
          have hcast : (i.castSucc : Fin (κ+1)).val = i.val := rfl
          rw [hLs, List.mem_append, List.mem_append, ihmem v, hPmem i.succ, List.mem_singleton]
          constructor
          · rintro (((⟨k, hk, hv⟩ | ⟨j, hj, hv⟩) | hv) | hv)
            · exact Or.inl ⟨k, by omega, hv⟩
            · exact Or.inr ⟨j, by omega, hv⟩
            · exact Or.inr ⟨i, by omega, hv⟩
            · exact Or.inl ⟨i.succ, by omega, hv⟩
          · rintro (⟨k, hk, hv⟩ | ⟨j, hj, hv⟩)
            · rcases Nat.lt_or_ge k.val (i.val + 1) with hlt | hge
              · exact Or.inl (Or.inl (Or.inl ⟨k, by omega, hv⟩))
              · have hk' : k = i.succ := Fin.ext (by omega)
                exact Or.inr (hk' ▸ hv)
            · rcases Nat.lt_or_ge j.val i.val with hlt | hge
              · exact Or.inl (Or.inl (Or.inr ⟨j, by omega, hv⟩))
              · have hj' : j = i := Fin.ext (by omega)
                exact Or.inl (Or.inr (by rw [hv, hj']))
        have hs_not : (s i : α) ∉ L i.castSucc := by
          intro h
          rcases (ihmem _).mp h with ⟨k, -, hk⟩ | ⟨j, hj, hj'⟩
          · exact hsK i k hk
          · have hji : j = i := hsInj (Subtype.ext hj'.symm)
            rw [hji] at hj
            simp only [Fin.val_castSucc] at hj
            omega
        have hK_not : ∀ v ∈ (P i.succ).support, v ∉ L i.castSucc := by
          intro v hv
          have hv' : v ∈ K i.succ := (hPmem i.succ).mp hv
          intro h
          rcases (ihmem _).mp h with ⟨k, hk, hkv⟩ | ⟨j, -, hj⟩
          · have hkne : k ≠ i.succ := by
              intro h'
              rw [h'] at hk
              simp only [Fin.val_succ, Fin.val_castSucc] at hk
              omega
            exact Finset.disjoint_left.mp (hKdisj hkne) hkv hv'
          · rw [hj] at hv'
            exact hsK j i.succ hv'
        refine ⟨hmem, ?_, ?_, ?_, ?_⟩
        · rw [hLs]
          have hnd1 : (L i.castSucc ++ [(s i : α)]).Nodup :=
            List.Nodup.append ihnodup (List.nodup_singleton _) (by
              rw [List.disjoint_left]
              intro a ha hb
              rw [List.mem_singleton] at hb
              exact hs_not (hb ▸ ha))
          refine List.Nodup.append hnd1 (hPpath i.succ).support_nodup ?_
          rw [List.disjoint_left]
          intro a ha hb
          rcases List.mem_append.mp ha with ha' | ha'
          · exact hK_not a hb ha'
          · rw [List.mem_singleton] at ha'
            rw [ha'] at hb
            exact hsK i i.succ ((hPmem i.succ).mp hb)
        · rw [hLs]
          refine List.IsChain.append (List.IsChain.append ihchain
            (List.isChain_singleton _) ?_) (Walk.isChain_adj_support _) ?_
          · intro x hx y hy
            rw [ihlack] at hx
            obtain rfl := Option.mem_some_iff.mp hx
            rw [List.head?_cons] at hy
            obtain rfl := Option.mem_some_iff.mp hy
            exact (hout i.castSucc i rfl).symm
          · intro x hx y hy
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
            obtain rfl := Option.mem_some_iff.mp hx
            rw [w3c_support_head] at hy
            obtain rfl := Option.mem_some_iff.mp hy
            exact hin i.succ i (by simp)
        · rw [hLs, List.getLast?_append_of_ne_nil _ (Walk.support_ne_nil _)]
          exact w3c_support_getLast (P i.succ)
        · rw [hLs, List.head?_append_of_ne_nil _ (by simp : (L i.castSucc ++ [(s i : α)]) ≠ []),
            List.head?_append_of_ne_nil _ hne0]
          exact ihhead
  -- surjectivity of the index maps
  have hssurj : Function.Surjective s := by
    have hcardS : Nat.card ↥(S : Set α) = κ := by
      rw [Nat.card_eq_fintype_card]
      simpa [Fintype.card_coe] using hScard
    exact (hsInj.bijective_of_nat_card_le (by rw [hcardS]; simp)).2
  have hCsurj : Function.Surjective C :=
    (hCinj.bijective_of_nat_card_le (by rw [hCcard]; simp)).2
  -- the final list covers every vertex
  obtain ⟨hmem, hnodup, hchain, -, hhead⟩ := hmain (Fin.last κ)
  have hcover : ∀ v : α, v ∈ L (Fin.last κ) := by
    intro v
    rw [hmem]
    by_cases hv : v ∈ S
    · obtain ⟨j, hj⟩ := hssurj ⟨v, hv⟩
      exact Or.inr ⟨j, by simp, (congrArg Subtype.val hj).symm⟩
    · obtain ⟨k, hk⟩ := hCsurj ((G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩)
      refine Or.inl ⟨k, by rw [Fin.val_last]; omega, ?_⟩
      rw [hK_mem]
      exact ⟨hv, hk ▸ ConnectedComponent.connectedComponentMk_mem⟩
  have hne : L (Fin.last κ) ≠ [] := by
    intro h
    rw [h] at hhead
    exact absurd hhead (by simp)
  obtain ⟨a, L', hL'⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = u 0 := by
    have h := hhead
    rw [hL'] at h
    exact Option.some.inj h
  subst ha
  have hL'' : L (Fin.last κ) = u 0 :: L' := hL'
  have hnodup' : (u 0 :: L').Nodup := hL'' ▸ hnodup
  have hchain' : (u 0 :: L').IsChain G.Adj := hL'' ▸ hchain
  obtain ⟨b, p, hp⟩ := w3c_exists_walk_of_isChain L' (u 0) hchain'
  exact ⟨u 0, b, p, Walk.IsPath.isHamiltonian_of_mem
    (by rw [Walk.isPath_def, hp]; exact hnodup')
    (fun v => by rw [hp, ← hL'']; exact hcover v)⟩

/-! ## The complete case -/

/-- If every component of `G - S` is a clique and `tree(G) ≤ κ + 2`, then `G` has a
Hamiltonian path. -/
theorem w3_complete (G : SimpleGraph α) (hconn : G.Connected) (S : Finset α)
    (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = vertexConnectivity G + 1)
    (C : Fin (vertexConnectivity G + 1) → (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hCinj : Function.Injective C)
    (s : Fin (vertexConnectivity G) → ↥(S : Set α))
    (hsInj : Function.Injective s)
    (hcl : ∀ (i : Fin (vertexConnectivity G + 1)) (x y : ↥((S : Set α)ᶜ)),
      x ∈ C i → y ∈ C i → x ≠ y → G.Adj x y)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hlt := minCut_card_lt G hconn S hmin hsep
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exfalso
      apply hsep
      rw [h]
      have h' : (((∅ : Finset α)) : Set α)ᶜ = (Set.univ : Set α) := by simp
      rw [h']
      have hiso : G.induce (Set.univ : Set α) ≃g G :=
        { toFun := fun a => a.1
          invFun := fun a => ⟨a, Set.mem_univ a⟩
          left_inv := fun a => Subtype.ext rfl
          right_inv := fun a => rfl
          map_rel_iff' := fun {a b} => SimpleGraph.induce_adj.symm }
      exact hiso.connected_iff.mpr hconn
    · exact h
  -- the vertex sets of the components, as finsets
  let K : Fin (vertexConnectivity G + 1) → Finset α := fun i =>
    Finset.univ.filter (fun v => ∃ h : v ∈ (S : Set α)ᶜ, (⟨v, h⟩ : ↥((S : Set α)ᶜ)) ∈ C i)
  have hK_mem : ∀ (i : Fin (vertexConnectivity G + 1)) (v : α),
      v ∈ K i ↔ ∃ h : v ∈ (S : Set α)ᶜ, (⟨v, h⟩ : ↥((S : Set α)ᶜ)) ∈ C i := by
    intro i v
    dsimp only [K]
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hK_clique : ∀ (i : Fin (vertexConnectivity G + 1)) {a b : α},
      a ∈ K i → b ∈ K i → a ≠ b → G.Adj a b := by
    intro i a b ha hb hab
    obtain ⟨ha', hCa⟩ := (hK_mem i a).mp ha
    obtain ⟨hb', hCb⟩ := (hK_mem i b).mp hb
    have hne' : (⟨a, ha'⟩ : ↥((S : Set α)ᶜ)) ≠ ⟨b, hb'⟩ := fun h => hab (congrArg Subtype.val h)
    have := hcl i ⟨a, ha'⟩ ⟨b, hb'⟩ hCa hCb hne'
    simpa using this
  have hK_not_adj : ∀ ⦃i j : Fin (vertexConnectivity G + 1)⦄, i ≠ j → ∀ ⦃a b : α⦄,
      a ∈ K i → b ∈ K j → ¬ G.Adj a b := by
    intro i j hij a b ha hb hab
    obtain ⟨ha', hCa⟩ := (hK_mem i a).mp ha
    obtain ⟨hb', hCb⟩ := (hK_mem j b).mp hb
    have hab' : (G.induce ((S : Set α)ᶜ)).Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := hab
    have hmk := ConnectedComponent.connectedComponentMk_eq_of_adj hab'
    have h1 := (ConnectedComponent.mem_supp_iff (C i) _).mp hCa
    have h2 := (ConnectedComponent.mem_supp_iff (C j) _).mp hCb
    exact hij (hCinj (h1.symm.trans (hmk.trans h2)))
  -- one neighbour of every `s j` in every component
  choose z hzmem hzadj using fun (j : Fin (vertexConnectivity G)) (i : Fin (vertexConnectivity G + 1)) =>
    minCut_adj_every_component G hconn S hsep hmin hlt (s j) (s j).2 (C i)
  have hzK : ∀ (j : Fin (vertexConnectivity G)) (i : Fin (vertexConnectivity G + 1)),
      (z j i : α) ∈ K i := fun j i => (hK_mem i _).mpr ⟨(z j i).2, hzmem j i⟩
  have hz_inj : ∀ (j : Fin (vertexConnectivity G)),
      Function.Injective (fun i : Fin (vertexConnectivity G + 1) => (z j i : α)) := by
    intro j a b hab
    have hmem : z j a ∈ C b := (Subtype.ext hab).symm ▸ hzmem j b
    exact hCinj (ConnectedComponent.eq_of_common_vertex (hzmem j a) hmem)
  have hz_not_mem : ∀ ⦃j : Fin (vertexConnectivity G)⦄ ⦃i k : Fin (vertexConnectivity G + 1)⦄,
      k ≠ i → (z j i : α) ∉ K k := by
    intro j i k hki h
    obtain ⟨h', hC⟩ := (hK_mem k _).mp h
    have h_eq : (⟨(z j i : α), h'⟩ : ↥((S : Set α)ᶜ)) = z j i := Subtype.ext rfl
    rw [h_eq] at hC
    exact hki (hCinj (ConnectedComponent.eq_of_common_vertex hC (hzmem j i)))
  -- entry/exit vertices for each block
  choose u w hu hw huin huout hne using fun i : Fin (vertexConnectivity G + 1) =>
    w3c_endpoints C hCinj s K hK_mem hK_clique hK_not_adj z hzK hz_inj hz_not_mem hzadj htree i
  exact w3c_assemble C hCinj hc s hsInj hmin K hK_mem hK_clique u w hu hw hne huin huout


/-! ## Exit of a walk from a set

A copy of the private helper `SimpleGraph.Walk.exists_adj_exit` of
`Conjecture199MinCutSplit.lean` (private declarations are module-scoped). -/

private lemma w3_exists_adj_exit {V : Type*} {H : SimpleGraph V} {C : Set V} :
    ∀ {x y : V} (p : H.Walk x y), x ∈ C → y ∉ C → ∃ a b, a ∈ C ∧ b ∉ C ∧ H.Adj a b
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, .cons (v := z) h p, hx, hy => by
      by_cases hz : z ∈ C
      · exact w3_exists_adj_exit p hz hy
      · exact ⟨_, _, hx, hz, h⟩

/-! ## Counting bridge between the statement instances -/

private lemma w3_fintype_card_eq_natCard (G : SimpleGraph α) (S : Finset α) :
    Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent =
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  Nat.card_eq_fintype_card.symm

/-! ## Non-complete component: immediate induced tree of order `κ + 3` -/

/-- If a component `C i` of `G - S` is not a clique, then `G` has an induced tree with
`κ + 3` vertices. -/
lemma w3_noncomplete (G : SimpleGraph α) (hconn : G.Connected) (S : Finset α)
    (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = vertexConnectivity G + 1)
    (C : Fin (vertexConnectivity G + 1) → (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hCinj : Function.Injective C)
    (i : Fin (vertexConnectivity G + 1))
    (x y : ↥((S : Set α)ᶜ)) (hx : x ∈ C i) (hy : y ∈ C i) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  letI : Fintype (SubComp G S) := Fintype.ofFinite _
  have hc' : Fintype.card (SubComp G S) = vertexConnectivity G + 1 := by
    rw [Nat.card_eq_fintype_card] at hc
    exact hc
  have hlt := minCut_card_lt G hconn S hmin hsep
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exfalso
      apply hsep
      rw [h]
      have h' : (((∅ : Finset α)) : Set α)ᶜ = (Set.univ : Set α) := by simp
      rw [h']
      have hiso : G.induce (Set.univ : Set α) ≃g G :=
        { toFun := fun a => a.1
          invFun := fun a => ⟨a, Set.mem_univ a⟩
          left_inv := fun a => Subtype.ext rfl
          right_inv := fun a => rfl
          map_rel_iff' := fun {a b} => SimpleGraph.induce_adj.symm }
      exact hiso.connected_iff.mpr hconn
    · exact h
  obtain ⟨s, hsS⟩ := hSne
  have hothers : (Finset.univ.erase i : Finset (Fin (vertexConnectivity G + 1))).card =
      vertexConnectivity G := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  choose z hzmem hzadj using fun k : Fin (vertexConnectivity G + 1) =>
    minCut_adj_every_component G hconn S hsep hmin hlt s hsS (C k)
  have hzinj : Function.Injective z := by
    intro k l hkl
    exact hCinj (ConnectedComponent.eq_of_common_vertex (hzmem k) (hkl ▸ hzmem l))
  have hzinj' : Function.Injective (fun k => (z k : α)) := fun k l h => hzinj (Subtype.ext h)
  by_cases huni : ∀ v : ↥((S : Set α)ᶜ), v ∈ C i → G.Adj s v
  · -- `s` is universal to the component: an induced `K₁,κ+2`
    set L : Finset α :=
      insert (x : α) (insert (y : α) ((Finset.univ.erase i).image (fun k => (z k : α)))) with hL
    have hLsub : ∀ l ∈ L, l ∈ (S : Set α)ᶜ := by
      intro l hl
      rw [hL] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact x.2
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact y.2
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
      exact (z k).2
    have hsL : s ∉ L := fun h => (hLsub s h) hsS
    have hLadj : ∀ l ∈ L, G.Adj s l := by
      intro l hl
      rw [hL] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact huni x hx
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact huni y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
      exact hzadj k
    have hLind : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.Adj a b := by
      intro a ha b hb hab
      rw [hL] at ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd rfl hab
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hnadj
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
          exact not_adj_of_mem_ne (fun h : C i = C k => (Finset.mem_erase.mp hk).1 (hCinj h.symm))
            hx (hzmem k)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact fun h => hnadj h.symm
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd rfl hab
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
          exact not_adj_of_mem_ne (fun h : C i = C k => (Finset.mem_erase.mp hk).1 (hCinj h.symm))
            hy (hzmem k)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact fun h => not_adj_of_mem_ne (fun h' : C i = C k =>
            (Finset.mem_erase.mp hk).1 (hCinj h'.symm)) hx (hzmem k) h.symm
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact fun h => not_adj_of_mem_ne (fun h' : C i = C k =>
            (Finset.mem_erase.mp hk).1 (hCinj h'.symm)) hy (hzmem k) h.symm
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
          exact not_adj_of_mem_ne (fun h : C k = C l =>
            (fun hkl => hab (by rw [hkl])) (hCinj h)) (hzmem k) (hzmem l)
    have hLcard : L.card = vertexConnectivity G + 2 := by
      have hyimg : (y : α) ∉ (Finset.univ.erase i).image (fun k => (z k : α)) := by
        intro h
        obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp h
        have hci : C i = C k := ConnectedComponent.eq_of_common_vertex hy (Subtype.ext hky ▸ hzmem k)
        exact (Finset.mem_erase.mp hk).1 (hCinj hci).symm
      have hximg : (x : α) ∉ insert (y : α) ((Finset.univ.erase i).image (fun k => (z k : α))) := by
        intro h
        rcases Finset.mem_insert.mp h with hxy' | h
        · exact hxy (Subtype.ext hxy')
        · obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp h
          have hci : C i = C k := ConnectedComponent.eq_of_common_vertex hx (Subtype.ext hkx ▸ hzmem k)
          exact (Finset.mem_erase.mp hk).1 (hCinj hci).symm
      rw [hL, Finset.card_insert_of_notMem hximg, Finset.card_insert_of_notMem hyimg,
        Finset.card_image_of_injective _ hzinj', hothers]
    have hstar := star_le_largestInducedTreeSize G L hsL hLadj hLind
    omega
  · -- `s` is not universal: a double star with centres `s` and `a`
    push Not at huni
    obtain ⟨b, hb, hbs⟩ := huni
    obtain ⟨a, ha, hsa⟩ := minCut_adj_every_component G hconn S hsep hmin hlt s hsS (C i)
    -- an edge `a' - b'` inside `C i` with `s` adjacent to `a'` but not to `b'`
    obtain ⟨p⟩ := ((C i).connected_toSimpleGraph).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a', b', ha'adj, hb'notadj, hab'⟩ :=
      w3_exists_adj_exit (H := (C i).toSimpleGraph)
        (C := {v : ↥(C i).supp | G.Adj s (v : α)}) p (by exact hsa) (by exact hbs)
    have ha'G : G.Adj s (a' : α) := ha'adj
    have hb'G : ¬ G.Adj s (b' : α) := fun h => hb'notadj h
    have hab'G : G.Adj (a' : α) (b' : α) := ((C i).toSimpleGraph_adj a'.2 b'.2).mp hab'
    set L : Finset α := insert (b' : α) ((Finset.univ.erase i).image (fun k => (z k : α))) with hL
    have hLsub : ∀ l ∈ L, l ∈ (S : Set α)ᶜ := by
      intro l hl
      rw [hL] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact b'.val.2
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
      exact (z k).2
    have hsL : s ∉ L := fun h => (hLsub s h) hsS
    have ha'L : (a' : α) ∉ L := by
      intro h
      rw [hL] at h
      rcases Finset.mem_insert.mp h with h1 | h
      · exact hab'G.ne h1
      obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp h
      have hci : C i = C k := ConnectedComponent.eq_of_common_vertex a'.2 (Subtype.ext hkx ▸ hzmem k)
      exact (Finset.mem_erase.mp hk).1 (hCinj hci).symm
    have hne : ∀ l ∈ L, (G.Adj l s ↔ ¬ G.Adj l (a' : α)) := by
      intro l hl
      rw [hL] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · constructor
        · intro h
          exact absurd h.symm hb'G
        · intro h
          exact absurd hab'.symm h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
      have h2 : ¬ G.Adj (z k : α) (a' : α) := not_adj_of_mem_ne
        (fun h : C k = C i => (Finset.mem_erase.mp hk).1 (hCinj h)) (hzmem k) a'.2
      constructor
      · intro _
        exact h2
      · intro _
        exact (hzadj k).symm
    have hsome : ∀ l ∈ L, G.Adj l s ∨ G.Adj l (a' : α) := by
      intro l hl
      rw [hL] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr hab'.symm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
      exact Or.inl (hzadj k).symm
    have hLind : ∀ a1 ∈ L, ∀ b1 ∈ L, a1 ≠ b1 → ¬ G.Adj a1 b1 := by
      intro a1 ha1 b1 hb1 hab1
      rw [hL] at ha1 hb1
      rcases Finset.mem_insert.mp ha1 with rfl | ha1
      · rcases Finset.mem_insert.mp hb1 with rfl | hb1
        · exact absurd rfl hab1
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb1
          exact not_adj_of_mem_ne (fun h : C i = C k =>
            (Finset.mem_erase.mp hk).1 (hCinj h.symm)) b'.2 (hzmem k)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha1
        rcases Finset.mem_insert.mp hb1 with rfl | hb1
        · exact fun h => not_adj_of_mem_ne (fun h' : C i = C k =>
            (Finset.mem_erase.mp hk).1 (hCinj h'.symm)) b'.2 (hzmem k) h.symm
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb1
          exact not_adj_of_mem_ne (fun h : C k = C l =>
            (fun hkl => hab1 (by rw [hkl])) (hCinj h)) (hzmem k) (hzmem l)
    have hLcard : L.card = vertexConnectivity G + 1 := by
      have hb'img : (b' : α) ∉ (Finset.univ.erase i).image (fun k => (z k : α)) := by
        intro h
        obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp h
        have hkb' : z k = b'.val := Subtype.ext hkb
        have hci : C i = C k := ConnectedComponent.eq_of_common_vertex b'.2 (hkb' ▸ hzmem k)
        exact (Finset.mem_erase.mp hk).1 (hCinj hci).symm
      rw [hL, Finset.card_insert_of_notMem hb'img,
        Finset.card_image_of_injective _ hzinj', hothers]
    have hds := double_star_le_largestInducedTreeSize G ha'G L hsL ha'L hne hsome hLind
    omega

/-! ## Final assembly: sharpened minimum-cut non-toughness -/

/-- `conjecture199_of_minCut_non_tough` with the component count stated as `Nat.card`,
which is independent of the `Fintype` instance chosen. -/
private lemma w3_minCut_non_tough_natCard (G : SimpleGraph α) (hconn : G.Connected)
    (S : Finset α) (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hnt : vertexConnectivity G + 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  refine conjecture199_of_minCut_non_tough G hconn S hmin hsep ?_
  simpa [← Nat.card_eq_fintype_card] using hnt

/-- **Sharpened minimum-cut non-toughness**: if a minimum separator of a connected graph
leaves at least `κ + 1` components and `G` has no Hamiltonian path, then
`tree(G) ≥ κ + 3`. -/
theorem conjecture199_of_minCut_non_traceable_ge_kappa_add_one (G : SimpleGraph α)
    (hconn : G.Connected) (S : Finset α) (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hnoham : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    (hnt : vertexConnectivity G + 1 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  by_cases h2 : vertexConnectivity G + 2 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent
  · exact w3_minCut_non_tough_natCard G hconn S hmin hsep (by
      simpa [← Nat.card_eq_fintype_card] using h2)
  · have hntN : vertexConnectivity G + 1 ≤ Nat.card (SubComp G S) := by
      simpa [← Nat.card_eq_fintype_card] using hnt
    have h2N : ¬ vertexConnectivity G + 2 ≤ Nat.card (SubComp G S) := by
      simpa [← Nat.card_eq_fintype_card] using h2
    have hcN : Nat.card (SubComp G S) = vertexConnectivity G + 1 := by omega
    letI : Fintype (SubComp G S) := Fintype.ofFinite _
    have hcF : Fintype.card (SubComp G S) = vertexConnectivity G + 1 := by
      rw [Nat.card_eq_fintype_card] at hcN
      exact hcN
    let eC : Fin (vertexConnectivity G + 1) ≃ SubComp G S := (Fintype.equivFinOfCardEq hcF).symm
    have hScard : Fintype.card ↥(S : Set α) = vertexConnectivity G := by
      simpa [Fintype.card_coe] using hmin
    let eS : Fin (vertexConnectivity G) ≃ ↥(S : Set α) := (Fintype.equivFinOfCardEq hScard).symm
    by_cases hcl : ∀ (i : Fin (vertexConnectivity G + 1)) (x y : ↥((S : Set α)ᶜ)),
        x ∈ eC i → y ∈ eC i → x ≠ y → G.Adj x y
    · by_cases htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2
      · exact absurd (w3_complete G hconn S hmin hsep hcN (fun i => eC i)
          (fun a b h => eC.injective h) (fun j => eS j)
          (fun a b h => eS.injective h) hcl htree) hnoham
      · omega
    · push Not at hcl
      obtain ⟨i, x, y, hx, hy, hxy, hnadj⟩ := hcl
      exact w3_noncomplete G hconn S hmin hsep hcN (fun i => eC i)
        (fun a b h => eC.injective h) i x y hx hy hxy hnadj

/-- **Sharpened minimum-cut non-toughness, conjecture form**: if a minimum separator of a
connected graph leaves at least `κ + 1` components, then `Conjecture199Statement G` holds. -/
theorem conjecture199Statement_of_minCut_ge_kappa_add_one (G : SimpleGraph α)
    (hconn : G.Connected) (S : Finset α) (hmin : S.card = vertexConnectivity G)
    (hsep : ¬ (G.induce ((S : Set α)ᶜ)).Connected)
    (hnt : vertexConnectivity G + 1 ≤
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    Conjecture199Statement G := by
  intro _ hhyp
  by_contra hnoham
  have h := conjecture199_of_minCut_non_traceable_ge_kappa_add_one G hconn S hmin hsep hnoham hnt
  omega



/-- A universal vertex in a graph with `tree(G) ≤ 4` and `κ(G) ≥ 2` satisfies Conjecture 199:
the graph has a Hamiltonian path by Chvátal–Erdős, since `α(G) ≤ 3 ≤ κ(G) + 1`. -/
theorem conjecture199Statement_of_universal_of_tree_le_four (G : SimpleGraph α)
    (hconn : G.Connected) (u : α) (huniv : ∀ v, v ≠ u → G.Adj u v)
    (ht : largestInducedTreeSize G ≤ 4) (hκ : 2 ≤ vertexConnectivity G) :
    Conjecture199Statement G := by
  intro _ _
  apply hamPath_of_alpha_le_kappa_add_one G hconn
  have hα3 : G.indepNum ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ G.indepNum := by omega
    obtain ⟨t, htind, htcard⟩ := exists_isNIndepSet_indepNum (G := G)
    rw [← htcard] at h4
    -- any independent set of size `≥ 4` lies away from `u`, and is `{u}`-bounded if it meets `u`
    have hu_of_mem : ∀ {v : α}, v ∈ t → v = u ∨ G.Adj u v := by
      intro v hv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · exact Or.inr (huniv v hvu)
    have huT_mem : u ∉ t := by
      intro hu
      have hsub : (t : Set α) ⊆ {u} := by
        intro v hv
        rw [Set.mem_singleton_iff]
        by_contra hvu
        exact htind hv hu hvu (huniv v hvu).symm
      have hsub' : t ⊆ ({u} : Finset α) := by
        intro v hv
        have h1 : v ∈ ({u} : Set α) := hsub hv
        rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact Finset.mem_singleton_self u
      have hcard := Finset.card_le_card hsub'
      simp only [Finset.card_singleton] at hcard
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
    have hTind : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → ¬ G.Adj y z :=
      fun y hy z hz hyz => htind (hTsub hy) (hTsub hz) hyz
    have huT : u ∉ T := fun h => huT_mem (hTsub h)
    have hadj : ∀ y ∈ T, G.Adj u y := fun y hy => huniv y (fun h => huT (h ▸ hy))
    have hstar := star_le_largestInducedTreeSize G T huT hadj hTind
    rw [hTcard] at hstar
    omega
  omega



end ProofGen.Conjecture199
