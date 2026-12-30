module

public import ProofGen.Conjecture199.Conjecture199WallReductions

/-!
# Conjecture 199: the big-separator wall (no restriction on `|S|`)

Formalizes the Main Lemma of the W10-BigSep report: if `G` is connected and
`tree(G) ≤ κ(G) + 2`, then every independent set `J` satisfies
`|J| ≤ |N(J)| + 1`.  Corollaries: `c(G - S) ≤ |S| + 1` for every separator,
`tree(G) ≥ κ(G) + 3` for every non-tough separator, and `α(G) ≤ (n+1)/2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

open SimpleGraph Classical ProofGen.Conjecture84
open ProofGen.Conjecture199.Toughness
attribute [local instance] Classical.propDecidable

namespace ProofGen.Conjecture199

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The open neighbourhood of a finite set -/

/-- The open neighbourhood `N(J)` of a finite vertex set `J`: all vertices adjacent to
some member of `J`. -/
noncomputable def setNeighbor (G : SimpleGraph α) (J : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun v => ∃ j ∈ J, G.Adj v j)

lemma mem_setNeighbor {G : SimpleGraph α} {J : Finset α} {v : α} :
    v ∈ setNeighbor G J ↔ ∃ j ∈ J, G.Adj v j := by
  classical
  rw [setNeighbor, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma setNeighbor_mono {G : SimpleGraph α} {J J' : Finset α} (h : J ⊆ J') :
    setNeighbor G J ⊆ setNeighbor G J' := by
  intro v hv
  rw [mem_setNeighbor] at hv ⊢
  obtain ⟨j, hj, hadj⟩ := hv
  exact ⟨j, h hj, hadj⟩

lemma adj_mem_setNeighbor {G : SimpleGraph α} {J : Finset α} {v j : α}
    (hvj : G.Adj v j) (hj : j ∈ J) : v ∈ setNeighbor G J :=
  mem_setNeighbor.mpr ⟨j, hj, hvj⟩

lemma setNeighbor_subset_compl {G : SimpleGraph α} {J : Finset α}
    (hJ : G.IsIndepSet (J : Set α)) : setNeighbor G J ⊆ Jᶜ := by
  intro v hv
  rw [Finset.mem_compl]
  intro hvJ
  obtain ⟨j, hj, hvj⟩ := mem_setNeighbor.mp hv
  exact hJ (Finset.mem_coe.mpr hvJ) (Finset.mem_coe.mpr hj) hvj.ne hvj

lemma disjoint_setNeighbor {G : SimpleGraph α} {J : Finset α}
    (hJ : G.IsIndepSet (J : Set α)) : Disjoint J (setNeighbor G J) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact (Finset.mem_compl.mp (setNeighbor_subset_compl hJ hv')) hv

/-! ## Links `D_v = N(v) ∩ J` -/

/-- The set `D_v = N(v) ∩ J` of members of `J` adjacent to `v`. -/
noncomputable def link (G : SimpleGraph α) (J : Finset α) (v : α) : Finset α := by
  classical
  exact J.filter (fun j => G.Adj v j)

lemma mem_link {G : SimpleGraph α} {J : Finset α} {v j : α} :
    j ∈ link G J v ↔ j ∈ J ∧ G.Adj v j := by
  classical
  rw [link, Finset.mem_filter]

lemma link_subset {G : SimpleGraph α} (J : Finset α) (v : α) : link G J v ⊆ J :=
  fun _ h => (mem_link.mp h).1

lemma link_adj {G : SimpleGraph α} {J : Finset α} {v j : α} (h : j ∈ link G J v) :
    G.Adj v j :=
  (mem_link.mp h).2

lemma adj_mem_link {G : SimpleGraph α} {J : Finset α} {v j : α}
    (hj : j ∈ J) (hvj : G.Adj v j) : j ∈ link G J v :=
  mem_link.mpr ⟨hj, hvj⟩

lemma notMem_link_self {G : SimpleGraph α} (J : Finset α) (v : α) :
    v ∉ link G J v := by
  intro h
  exact G.irrefl (link_adj h)

lemma link_eq_empty_iff {G : SimpleGraph α} {J : Finset α} {v : α} :
    link G J v = ∅ ↔ ∀ j ∈ J, ¬ G.Adj v j := by
  constructor
  · intro h j hj hvj
    have hj' : j ∈ link G J v := adj_mem_link hj hvj
    rw [h] at hj'
    exact Finset.notMem_empty j hj'
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    rw [mem_link] at hj
    exact h j hj.1 hj.2

lemma link_mono {G : SimpleGraph α} {J J' : Finset α} (h : J ⊆ J') (v : α) :
    link G J v ⊆ link G J' v := by
  intro j hj
  rw [mem_link] at hj ⊢
  exact ⟨h hj.1, hj.2⟩

/-- Members of an independent set have no neighbours inside it. -/
lemma link_eq_empty_of_indep {G : SimpleGraph α} {J : Finset α}
    (hJ : G.IsIndepSet (J : Set α)) {v : α} (hv : v ∈ J) : link G J v = ∅ := by
  rw [link_eq_empty_iff]
  intro j hj hvj
  exact hJ (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hv) hvj.ne' hvj.symm

lemma link_pairwise_of_indep {G : SimpleGraph α} {J : Finset α}
    (hJ : G.IsIndepSet (J : Set α)) {v : α} :
    ∀ y ∈ link G J v, ∀ z ∈ link G J v, y ≠ z → ¬ G.Adj y z := by
  intro y hy z hz _hyz
  exact hJ (Finset.mem_coe.mpr (link_subset J v hy))
    (Finset.mem_coe.mpr (link_subset J v hz)) _hyz

/-! ## The star bound -/

/-- **Star bound** (report Lemma 1): under `tree(G) ≤ κ(G) + 2`, for an independent set
`J` and `v ∉ J` we have `|D_v| ≤ κ(G) + 1`. -/
lemma link_card_le_kappa_add_one (G : SimpleGraph α) (htree :
    largestInducedTreeSize G ≤ vertexConnectivity G + 2) {J : Finset α}
    (hJ : G.IsIndepSet (J : Set α)) {v : α} (hv : v ∉ J) :
    (link G J v).card ≤ vertexConnectivity G + 1 := by
  have hstar := star_le_largestInducedTreeSize G (link G J v) (notMem_link_self J v)
    (fun y hy => link_adj hy) (link_pairwise_of_indep hJ)
  omega

/-! ## Attaching pendant leaves to an induced tree -/

/-- If `P` induces a tree, `x ∈ P`, and `L` is a finset of pairwise non-adjacent vertices
outside `P`, each adjacent to `x` and to no other vertex of `P`, then `P ∪ L` induces a tree. -/
lemma isTree_attach_star {G : SimpleGraph α} {P : Finset α}
    (hT : (G.induce (P : Set α)).IsTree) {x : α} (hx : x ∈ P)
    (L : Finset α) (hLP : Disjoint L P)
    (hadj : ∀ y ∈ L, G.Adj x y)
    (huniq : ∀ y ∈ L, ∀ z ∈ P, G.Adj y z → z = x)
    (hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z) :
    (G.induce ((P ∪ L : Finset α) : Set α)).IsTree := by
  classical
  induction L using Finset.induction_on with
  | empty => rw [Finset.union_empty]; exact hT
  | insert y L hy ih =>
    have hLP' : Disjoint L P :=
      Finset.disjoint_left.mpr fun z hz hzP =>
        Finset.disjoint_left.mp hLP (Finset.mem_insert_of_mem hz) hzP
    have hT' := ih hLP'
      (fun z hz => hadj z (Finset.mem_insert_of_mem hz))
      (fun z hz w hw => huniq z (Finset.mem_insert_of_mem hz) w hw)
      (fun z hz w hw => hind z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw))
    have hyPL : y ∉ P ∪ L := by
      intro h
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.disjoint_left.mp hLP (Finset.mem_insert_self y L)) h'
      · exact hy h'
    have hxPL : x ∈ P ∪ L := Finset.mem_union_left L hx
    have hstep := isTree_insert_leaf G hT' hyPL hxPL (hadj y (Finset.mem_insert_self y L)).symm
      (fun w hw hyw => by
        rcases Finset.mem_union.mp hw with hw' | hw'
        · exact huniq y (Finset.mem_insert_self y L) w hw' hyw
        · exact absurd hyw (hind y (Finset.mem_insert_self y L) w (Finset.mem_insert_of_mem hw')
            (fun h => hy (h ▸ hw'))))
    rw [Finset.union_insert]
    exact hstep

/-! ## Chordless shortest paths -/

section ShortestPath

variable {G : SimpleGraph α} {a b : α} {p : G.Walk a b}

lemma getVert_ne (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : i ≠ j) : p.getVert i ≠ p.getVert j :=
  fun h => hij (hp.getVert_injOn hi hj h)

/-- On a shortest path, vertices at indices differing by at least two are non-adjacent. -/
lemma not_adj_getVert_of_lt (hconn : G.Connected) (hlen : p.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : i < j) (hne : j ≠ i + 1) : ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  have h1 : G.dist (p.getVert i) (p.getVert j) ≤ 1 := dist_adj_le_one G hadj
  have h2 : G.dist (p.getVert i) (p.getVert j) = j - i :=
    dist_getVert_of_shortest G hconn hlen (le_of_lt hij) hj
  omega

/-- A member of `D_a` is not adjacent to `v_j` for `j ≥ 3` on a shortest `a`-`b` path. -/
lemma not_adj_getVert_of_mem_link_left (hconn : G.Connected) (hlen : p.length = G.dist a b)
    {w : α} (hw : w ∈ link G J a) {j : ℕ} (hj3 : 3 ≤ j) (hj : j ≤ p.length) :
    ¬ G.Adj w (p.getVert j) := by
  intro hadj
  have h0 : G.dist a b = p.length := hlen.symm
  have h1 : G.dist a b ≤ G.dist a w + G.dist w b := hconn.dist_triangle
  have h2 : G.dist a w ≤ 1 := dist_adj_le_one G (link_adj hw)
  have h3 : G.dist w b ≤ G.dist w (p.getVert j) + G.dist (p.getVert j) b := hconn.dist_triangle
  have h4 : G.dist w (p.getVert j) ≤ 1 := dist_adj_le_one G hadj
  have h5 : G.dist (p.getVert j) b = p.length - j := by
    have h := dist_getVert_of_shortest G hconn hlen (i := j) (j := p.length) hj (le_refl _)
    simpa using h
  omega

/-- A member of `D_b` is not adjacent to `v_j` for `j + 3 ≤ p.length`. -/
lemma not_adj_getVert_of_mem_link_right (hconn : G.Connected) (hlen : p.length = G.dist a b)
    {w : α} (hw : w ∈ link G J b) {j : ℕ} (hj : j + 3 ≤ p.length) :
    ¬ G.Adj w (p.getVert j) := by
  intro hadj
  have h0 : G.dist b a = p.length := by rw [SimpleGraph.dist_comm]; exact hlen.symm
  have h1 : G.dist b a ≤ G.dist b w + G.dist w a := hconn.dist_triangle
  have h2 : G.dist b w ≤ 1 := dist_adj_le_one G (link_adj hw)
  have h3 : G.dist w a ≤ G.dist w (p.getVert j) + G.dist (p.getVert j) a := hconn.dist_triangle
  have h4 : G.dist w (p.getVert j) ≤ 1 := dist_adj_le_one G hadj
  have h5 : G.dist (p.getVert j) a = j := by
    have h := dist_getVert_of_shortest G hconn hlen (i := 0) (j := j) (Nat.zero_le j) (by omega : j ≤ p.length)
    rw [SimpleGraph.dist_comm]
    simpa using h
  omega

/-- The vertices `v_i, …, v_j` of a shortest path induce a tree. -/
lemma isTree_image_Icc_getVert (hconn : G.Connected) (hp : p.IsPath)
    (hlen : p.length = G.dist a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    (G.induce (((Finset.Icc i j).image (fun k => p.getVert k) : Finset α) : Set α)).IsTree := by
  classical
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Finset.Icc_self, Finset.image_singleton]
    exact induce_singleton_isTree G _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h
      rw [Finset.Icc_self, Finset.image_singleton]
      exact induce_singleton_isTree G _
    · have hj' : j ≤ p.length := by omega
      have hT := ih (by omega) hj'
      have hmem : p.getVert (j+1) ∉ (Finset.Icc i j).image (fun k => p.getVert k) := by
        intro h
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp h
        have hkL : k ≤ p.length := by have := (Finset.mem_Icc.mp hk).2; omega
        have h1 : k = j + 1 := hp.getVert_injOn hkL (by omega) hkeq
        have := (Finset.mem_Icc.mp hk).2
        omega
      have hadj : G.Adj (p.getVert (j+1)) (p.getVert j) :=
        (Walk.adj_getVert_succ p (by omega)).symm
      have huniq : ∀ w ∈ (Finset.Icc i j).image (fun k => p.getVert k),
          G.Adj (p.getVert (j+1)) w → w = p.getVert j := by
        intro w hw hadjw
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
        have hk1 : k ≤ j := (Finset.mem_Icc.mp hk).2
        have hkL : k ≤ p.length := by omega
        by_contra hne
        have hklt : k < j := by
          rcases Nat.lt_or_ge k j with hlt | hge
          · exact hlt
          · exact absurd (show p.getVert k = p.getVert j by rw [le_antisymm hk1 hge]) hne
        exact not_adj_getVert_of_lt (p := p) hconn hlen (i := k) (j := j + 1) hkL (by omega) (by omega) (by omega) hadjw.symm
      have hT' := isTree_insert_leaf G hT hmem (t := p.getVert j) (Finset.mem_image.mpr ⟨j, by simp only [Finset.mem_Icc]; omega, rfl⟩) hadj huniq
      have himg : (Finset.Icc i (j+1)).image (fun k => p.getVert k)
          = insert (p.getVert (j+1)) ((Finset.Icc i j).image (fun k => p.getVert k)) := by
        rw [show Finset.Icc i (j+1) = insert (j+1) (Finset.Icc i j) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.image_insert]
      rw [himg]
      exact hT'

end ShortestPath

/-! ## The pairwise intersection bound -/

/-- If `a` and `b` are adjacent with full links, then the symmetric difference of the
links is a double-star leaf set, so `|D a Δ D b| ≤ κ(G)` and hence
`2 |D a ∩ D b| ≥ κ(G) + 2`. -/
lemma two_mul_card_inter_ge_of_adj (G : SimpleGraph α)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α}
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hab : G.Adj a b) :
    vertexConnectivity G + 2 ≤ 2 * (link G J a ∩ link G J b).card := by
  classical
  set L : Finset α := (link G J a \ link G J b) ∪ (link G J b \ link G J a) with hL
  have hLJ : L ⊆ J := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact link_subset J a (Finset.mem_sdiff.mp h).1
    · exact link_subset J b (Finset.mem_sdiff.mp h).1
  have hLa : a ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact notMem_link_self J a (Finset.mem_sdiff.mp h).1
    · exact ha (link_subset J b (Finset.mem_sdiff.mp h).1)
  have hLb : b ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hb (link_subset J a (Finset.mem_sdiff.mp h).1)
    · exact notMem_link_self J b (Finset.mem_sdiff.mp h).1
  have hne : ∀ x ∈ L, (G.Adj x a ↔ ¬ G.Adj x b) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp h
      constructor
      · intro _ hxb'
        exact hxb (adj_mem_link (link_subset J a hxa) hxb'.symm)
      · intro _
        exact (link_adj hxa).symm
    · obtain ⟨hxb, hxa⟩ := Finset.mem_sdiff.mp h
      constructor
      · intro hxa' hxb'
        exact hxa (adj_mem_link (link_subset J b hxb) hxa'.symm)
      · intro h
        exact absurd (link_adj hxb).symm h
  have hsome : ∀ x ∈ L, G.Adj x a ∨ G.Adj x b := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl (link_adj (Finset.mem_sdiff.mp h).1).symm
    · exact Or.inr (link_adj (Finset.mem_sdiff.mp h).1).symm
  have hind : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ G.Adj x y :=
    fun x hx y hy hne =>
      hJ (Finset.mem_coe.mpr (hLJ hx)) (Finset.mem_coe.mpr (hLJ hy)) hne
  have hds := double_star_le_largestInducedTreeSize G hab L hLa hLb hne hsome hind
  have hc1 : (link G J a \ link G J b).card =
      vertexConnectivity G + 1 - (link G J a ∩ link G J b).card := by
    rw [Finset.card_sdiff, hDa, Finset.inter_comm (link G J b) (link G J a)]
  have hc2 : (link G J b \ link G J a).card =
      vertexConnectivity G + 1 - (link G J a ∩ link G J b).card := by
    rw [Finset.card_sdiff, hDb]
  have hLsum : L.card = (link G J a \ link G J b).card +
      (link G J b \ link G J a).card := by
    rw [hL, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext y
    constructor
    · intro hy
      exfalso
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1
    · intro hy
      exact absurd hy (Finset.notMem_empty y)
  have hcle : (link G J a ∩ link G J b).card ≤ vertexConnectivity G + 1 := by
    rw [← hDa]
    exact Finset.card_le_card Finset.inter_subset_left
  have hLbound : L.card ≤ vertexConnectivity G := by omega
  have hLformula : L.card + 2 * (link G J a ∩ link G J b).card =
      2 * (vertexConnectivity G + 1) := by
    rw [hLsum, hc1, hc2]
    omega
  omega

/-- If `a` and `b` are non-adjacent, have full links and a common link element `w`, then the
path `a - w - b` with the symmetric difference of the links as pendant leaves gives
`3 + |D a Δ D b| ≤ tree`, hence `2 |D a ∩ D b| ≥ κ(G) + 3`. -/
lemma two_mul_card_inter_ge_of_not_adj_of_inter_nonempty (G : SimpleGraph α) [Nontrivial α]
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hnab : ¬ G.Adj a b) {w : α} (hw : w ∈ link G J a ∩ link G J b) :
    vertexConnectivity G + 2 ≤ 2 * (link G J a ∩ link G J b).card := by
  classical
  have hwa : w ∈ link G J a := (Finset.mem_inter.mp hw).1
  have hwb : w ∈ link G J b := (Finset.mem_inter.mp hw).2
  have hwJ : w ∈ J := link_subset J a hwa
  have haw : G.Adj a w := link_adj hwa
  have hwb' : G.Adj w b := (link_adj hwb).symm
  set L : Finset α := (link G J a \ link G J b) ∪ (link G J b \ link G J a) with hL
  have hLJ : L ⊆ J := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact link_subset J a (Finset.mem_sdiff.mp h).1
    · exact link_subset J b (Finset.mem_sdiff.mp h).1
  have hLa : a ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact notMem_link_self J a (Finset.mem_sdiff.mp h).1
    · exact ha (link_subset J b (Finset.mem_sdiff.mp h).1)
  have hLb : b ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hb (link_subset J a (Finset.mem_sdiff.mp h).1)
    · exact notMem_link_self J b (Finset.mem_sdiff.mp h).1
  have hLw : w ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hwb
    · exact (Finset.mem_sdiff.mp h).2 hwa
  have hne : ∀ x ∈ L, (G.Adj x a ↔ ¬ G.Adj x b) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp h
      constructor
      · intro _ hxb'
        exact hxb (adj_mem_link (link_subset J a hxa) hxb'.symm)
      · intro _
        exact (link_adj hxa).symm
    · obtain ⟨hxb, hxa⟩ := Finset.mem_sdiff.mp h
      constructor
      · intro hxa' hxb'
        exact hxa (adj_mem_link (link_subset J b hxb) hxa'.symm)
      · intro h
        exact absurd (link_adj hxb).symm h
  have hsome : ∀ x ∈ L, G.Adj x a ∨ G.Adj x b := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl (link_adj (Finset.mem_sdiff.mp h).1).symm
    · exact Or.inr (link_adj (Finset.mem_sdiff.mp h).1).symm
  have hnotw : ∀ y ∈ L, ¬ G.Adj y w := by
    intro y hy hyw
    exact hJ (Finset.mem_coe.mpr (hLJ hy)) (Finset.mem_coe.mpr hwJ)
      (fun h => hLw (h ▸ hy)) hyw
  have hind : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ G.Adj x y :=
    fun x hx y hy hne =>
      hJ (Finset.mem_coe.mpr (hLJ hx)) (Finset.mem_coe.mpr (hLJ hy)) hne
  have hpl := path_leaves_le_largestInducedTreeSize G haw hwb' hnab hab L hLa hLb hLw
    hne hsome hnotw hind
  have hc1 : (link G J a \ link G J b).card =
      vertexConnectivity G + 1 - (link G J a ∩ link G J b).card := by
    rw [Finset.card_sdiff, hDa, Finset.inter_comm (link G J b) (link G J a)]
  have hc2 : (link G J b \ link G J a).card =
      vertexConnectivity G + 1 - (link G J a ∩ link G J b).card := by
    rw [Finset.card_sdiff, hDb]
  have hLsum : L.card = (link G J a \ link G J b).card +
      (link G J b \ link G J a).card := by
    rw [hL, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext y
    constructor
    · intro hy
      exfalso
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1
    · intro hy
      exact absurd hy (Finset.notMem_empty y)
  have hcle : (link G J a ∩ link G J b).card ≤ vertexConnectivity G + 1 := by
    rw [← hDa]
    exact Finset.card_le_card Finset.inter_subset_left
  have hLbound : L.card ≤ vertexConnectivity G - 1 := by omega
  have hLformula : L.card + 2 * (link G J a ∩ link G J b).card =
      2 * (vertexConnectivity G + 1) := by
    rw [hLsum, hc1, hc2]
    omega
  omega

/-! ## The intersection claim: the `L = 2` case -/

/-- The `L = 2` case of the intersection claim: for the path `a - v₁ - b`, all leaves not
attached to `v₁` together with the path form an induced tree of order `≥ d+4`. -/
private lemma false_of_length_two (G : SimpleGraph α)
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hdisj : link G J a ∩ link G J b = ∅)
    {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = G.dist a b) (hL : p.length = 2) :
    False := by
  classical
  have ha1 : G.Adj a (p.getVert 1) := by
    have h := p.adj_getVert_succ (i := 0) (by omega)
    simpa using h
  have h2b : p.getVert 2 = b := by
    rw [← hL]
    exact p.getVert_length
  have h1b : G.Adj (p.getVert 1) b := by
    have h := p.adj_getVert_succ (i := 1) (by omega)
    simpa [h2b] using h
  have hv1J : p.getVert 1 ∉ J := by
    intro h
    exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
      (adj_mem_link h ha1) (adj_mem_link h h1b.symm)
  have hL1card : (link G J (p.getVert 1)).card ≤ vertexConnectivity G + 1 :=
    link_card_le_kappa_add_one G htree hJ hv1J
  have hnab : ¬ G.Adj a b := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 2)
      (by omega) (by omega) (by omega) (by omega)
    simpa [h2b] using h
  -- the base path `a - v₁ - b`
  have hpair : (G.induce (({a, p.getVert 1} : Finset α) : Set α)).IsTree := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact induced_pair_isTree G ha1
  have hbnot : b ∉ ({a, p.getVert 1} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab.symm, h1b.ne'⟩
  have hbase : (G.induce (({b, a, p.getVert 1} : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hpair hbnot (t := p.getVert 1) (by simp) h1b.symm
      (fun w hw hbw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exfalso
          exact hnab hbw.symm
        · rw [Finset.mem_singleton] at hw'
          exact hw')
  have hbasecard : (({b, a, p.getVert 1} : Finset α)).card = 3 := by
    rw [Finset.card_insert_of_notMem hbnot,
      Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact ha1.ne),
      Finset.card_singleton]
  -- kept leaves `K = (D a ∪ D b) \\ N(v₁)`
  set U : Finset α := link G J a ∪ link G J b with hU
  have hUcard : U.card = 2 * (vertexConnectivity G + 1) := by
    rw [hU, Finset.card_union_of_disjoint (by rwa [Finset.disjoint_iff_inter_eq_empty]),
      hDa, hDb]
    ring
  set K : Finset α := U \ link G J (p.getVert 1) with hK
  have hKcard : vertexConnectivity G + 1 ≤ K.card := by
    have h1 : K.card + (U ∩ link G J (p.getVert 1)).card = U.card := by
      rw [hK]
      exact Finset.card_sdiff_add_card_inter U (link G J (p.getVert 1))
    have h2 : (U ∩ link G J (p.getVert 1)).card ≤ (link G J (p.getVert 1)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hbaseJ : ∀ y ∈ (({b, a, p.getVert 1} : Finset α)), y ∉ J := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hb
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha
    · rw [Finset.mem_singleton] at hy
      subst hy
      exact hv1J
  -- attach the `D a`-leaves at `a`
  have hdisjKa : Disjoint (K ∩ link G J a) (({b, a, p.getVert 1} : Finset α)) :=
    Finset.disjoint_left.mpr fun y hy hbase' =>
      hbaseJ y hbase' (link_subset J a (Finset.mem_inter.mp hy).2)
  have hadjKa : ∀ y ∈ K ∩ link G J a, G.Adj a y :=
    fun y hy => link_adj (Finset.mem_inter.mp hy).2
  have huniqKa : ∀ y ∈ K ∩ link G J a, ∀ z ∈ ({b, a, p.getVert 1} : Finset α),
      G.Adj y z → z = a := by
    intro y hy z hz hyz
    have hyDa : y ∈ link G J a := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J a hyDa
    have hynv : y ∉ link G J (p.getVert 1) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exfalso
      exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
        hyDa (adj_mem_link hyJ hyz.symm)
    rcases Finset.mem_insert.mp hz' with rfl | hz''
    · rfl
    · rw [Finset.mem_singleton] at hz''
      subst hz''
      exact absurd (adj_mem_link hyJ hyz.symm) hynv
  have hindKa : ∀ y ∈ K ∩ link G J a, ∀ z ∈ K ∩ link G J a, y ≠ z → ¬ G.Adj y z :=
    fun y hy z hz hne =>
      hJ (link_subset J a (Finset.mem_inter.mp hy).2)
        (link_subset J a (Finset.mem_inter.mp hz).2) hne
  have hT1 := isTree_attach_star hbase (x := a) (by simp)
    (K ∩ link G J a) hdisjKa hadjKa huniqKa hindKa
  -- attach the `D b`-leaves at `b`
  have hbP1 : b ∈ ({b, a, p.getVert 1} : Finset α) ∪ (K ∩ link G J a) :=
    Finset.mem_union_left _ (by simp)
  have hdisjKb : Disjoint (K ∩ link G J b)
      (({b, a, p.getVert 1} : Finset α) ∪ (K ∩ link G J a)) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hyDb : y ∈ link G J b := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J b hyDb
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hbaseJ y hz hyJ
    · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
        (Finset.mem_inter.mp hz).2 hyDb
  have hadjKb : ∀ y ∈ K ∩ link G J b, G.Adj b y :=
    fun y hy => link_adj (Finset.mem_inter.mp hy).2
  have huniqKb : ∀ y ∈ K ∩ link G J b,
      ∀ z ∈ ({b, a, p.getVert 1} : Finset α) ∪ (K ∩ link G J a),
        G.Adj y z → z = b := by
    intro y hy z hz hyz
    have hyDb : y ∈ link G J b := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J b hyDb
    have hynv : y ∉ link G J (p.getVert 1) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · rfl
      rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exfalso
        exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
          (adj_mem_link hyJ hyz.symm) hyDb
      · rw [Finset.mem_singleton] at hz''
        subst hz''
        exfalso
        exact hynv (adj_mem_link hyJ hyz.symm)
    · exfalso
      have hne : y ≠ z := by
        intro h
        exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
          (Finset.mem_inter.mp hz).2 (h ▸ hyDb)
      exact hJ (Finset.mem_coe.mpr hyJ)
        (Finset.mem_coe.mpr (link_subset J a (Finset.mem_inter.mp hz).2)) hne hyz
  have hindKb : ∀ y ∈ K ∩ link G J b, ∀ z ∈ K ∩ link G J b, y ≠ z → ¬ G.Adj y z :=
    fun y hy z hz hne =>
      hJ (link_subset J b (Finset.mem_inter.mp hy).2)
        (link_subset J b (Finset.mem_inter.mp hz).2) hne
  have hT2 := isTree_attach_star hT1 hbP1
    (K ∩ link G J b) hdisjKb hadjKb huniqKb hindKb
  -- count
  have hKsum : (K ∩ link G J a).card + (K ∩ link G J b).card = K.card := by
    have hunion : K ∩ link G J a ∪ K ∩ link G J b = K := by
      ext y
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_inter.mp h).1
        · exact (Finset.mem_inter.mp h).1
      · intro h
        have hyU : y ∈ link G J a ∪ link G J b := by
          rw [← hU]
          rw [hK] at h
          exact (Finset.mem_sdiff.mp h).1
        rcases Finset.mem_union.mp hyU with hyU | hyU
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hyU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hyU⟩)
    have hdisj' : Disjoint (K ∩ link G J a) (K ∩ link G J b) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      calc (K ∩ link G J a) ∩ (K ∩ link G J b) = K ∩ (link G J a ∩ link G J b) := by
            ext y; simp only [Finset.mem_inter]; tauto
        _ = ∅ := by rw [hdisj, Finset.inter_empty]
    have h := Finset.card_union_of_disjoint hdisj'
    rw [hunion] at h
    omega
  have hfinal : vertexConnectivity G + 4 ≤
      (({b, a, p.getVert 1} : Finset α) ∪ (K ∩ link G J a) ∪
        (K ∩ link G J b)).card := by
    rw [Finset.card_union_of_disjoint hdisjKb.symm,
      Finset.card_union_of_disjoint hdisjKa.symm, hbasecard]
    omega
  have := le_largestInducedTreeSize G hT2
  omega

/-! ## The intersection claim: the `L = 3` case -/

/-- The `L = 3` case of the intersection claim when a `D a`-leaf is adjacent to `v₂`:
the path `a - w - v₂ - b` together with all leaves not attached to `v₂` is an induced
tree of order `≥ d+5`. -/
private lemma false_of_length_three_of_sees_left (G : SimpleGraph α)
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hdisj : link G J a ∩ link G J b = ∅)
    {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = G.dist a b) (hL : p.length = 3)
    {w : α} (hwDa : w ∈ link G J a) (hwv2 : G.Adj w (p.getVert 2)) :
    False := by
  classical
  have h3b : p.getVert 3 = b := by
    rw [← hL]
    exact p.getVert_length
  have h2b : G.Adj (p.getVert 2) b := by
    have h := p.adj_getVert_succ (i := 2) (by omega)
    simpa [h3b] using h
  have hwJ : w ∈ J := link_subset J a hwDa
  have haw : G.Adj a w := link_adj hwDa
  have hv2J : p.getVert 2 ∉ J := by
    intro h
    exact hJ (Finset.mem_coe.mpr hwJ) (Finset.mem_coe.mpr h)
      (fun he => G.irrefl (he ▸ hwv2)) hwv2
  have hav2 : ¬ G.Adj a (p.getVert 2) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 2)
      (by omega) (by omega) (by omega) (by omega)
    simpa using h
  have hba : ¬ G.Adj b a := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 3)
      (by omega) (by omega) (by omega) (by omega)
    exact fun h' => h (by simpa [h3b] using h'.symm)
  have hnotb : ∀ y ∈ link G J a, ¬ G.Adj y b := by
    intro y hy hyb
    have hyn : y ∉ link G J b := fun h =>
      Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) hy h
    have hstar := star_le_largestInducedTreeSize G (insert y (link G J b))
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hyb.ne', notMem_link_self J b⟩)
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with hz1 | hz
        · subst hz1
          exact hyb.symm
        · exact link_adj hz)
      (fun z hz z' hz' hzz' => by
        have hzJ : z ∈ J := by
          rcases Finset.mem_insert.mp hz with hz1 | hz
          · rw [hz1]; exact link_subset J a hy
          · exact link_subset J b hz
        have hz'J : z' ∈ J := by
          rcases Finset.mem_insert.mp hz' with hz1 | hz'
          · rw [hz1]; exact link_subset J a hy
          · exact link_subset J b hz'
        exact hJ (Finset.mem_coe.mpr hzJ) (Finset.mem_coe.mpr hz'J) hzz')
    have hcard : (insert y (link G J b)).card = vertexConnectivity G + 2 := by
      rw [Finset.card_insert_of_notMem hyn, hDb]
    omega
  -- base path `a - w - v₂ - b`
  have hpair : (G.induce (({a, w} : Finset α) : Set α)).IsTree := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact induced_pair_isTree G haw
  have hv2a : p.getVert 2 ≠ a := by
    have h := getVert_ne (p := p) hp (i := 2) (j := 0) (by omega) (by omega) (by omega)
    simpa using h
  have hv2w : p.getVert 2 ≠ w := fun h => hv2J (h.symm ▸ hwJ)
  have hbase2 : (G.induce (({p.getVert 2, a, w} : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hpair
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hv2a, hv2w⟩)
      (t := w) (by simp) hwv2.symm
      (fun z hz hzw => by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · exfalso
          exact hav2 (hz1 ▸ hzw).symm
        · rw [Finset.mem_singleton] at hz'
          subst hz'
          rfl)
  have hbnotAll : b ∉ ({p.getVert 2, a, w} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h2b.ne.symm, hab.symm, fun h => hb (h.symm ▸ hwJ)⟩
  have hbase : (G.induce (({b, p.getVert 2, a, w} : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hbase2 hbnotAll (t := p.getVert 2) (by simp) h2b.symm
      (fun z hz hbw => by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · exact hz1
        rcases Finset.mem_insert.mp hz' with hz2 | hz''
        · exfalso
          exact hba (hz2 ▸ hbw)
        · rw [Finset.mem_singleton] at hz''
          exfalso
          exact hnotb w hwDa (hz'' ▸ hbw).symm)
  -- kept leaves
  set U : Finset α := link G J a ∪ link G J b with hU
  have hUcard : U.card = 2 * (vertexConnectivity G + 1) := by
    rw [hU, Finset.card_union_of_disjoint (by rwa [Finset.disjoint_iff_inter_eq_empty]),
      hDa, hDb]
    ring
  set K : Finset α := U \ link G J (p.getVert 2) with hK
  have hv2card : (link G J (p.getVert 2)).card ≤ vertexConnectivity G + 1 :=
    link_card_le_kappa_add_one G htree hJ hv2J
  have hKcard : vertexConnectivity G + 1 ≤ K.card := by
    have h1 : K.card + (U ∩ link G J (p.getVert 2)).card = U.card := by
      rw [hK]
      exact Finset.card_sdiff_add_card_inter U (link G J (p.getVert 2))
    have h2 : (U ∩ link G J (p.getVert 2)).card ≤ (link G J (p.getVert 2)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega

  -- attach the `D a`-leaves at `a`
  have hdisjKa : Disjoint (K ∩ link G J a) ({b, p.getVert 2, a, w} : Finset α) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hyJ : y ∈ J := link_subset J a (Finset.mem_inter.mp hy).2
    have hynv : y ∉ link G J (p.getVert 2) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_insert.mp hz with h1 | hz'
    · rw [h1] at hyJ
      exact hb hyJ
    rcases Finset.mem_insert.mp hz' with h1 | hz''
    · rw [h1] at hyJ
      exact hv2J hyJ
    rcases Finset.mem_insert.mp hz'' with h1 | hz'''
    · rw [h1] at hyJ
      exact ha hyJ
    · rw [Finset.mem_singleton] at hz'''
      exact hynv (by rw [hz''']; exact adj_mem_link hwJ hwv2.symm)
  have hadjKa : ∀ y ∈ K ∩ link G J a, G.Adj a y :=
    fun y hy => link_adj (Finset.mem_inter.mp hy).2
  have huniqKa : ∀ y ∈ K ∩ link G J a,
      ∀ z ∈ ({b, p.getVert 2, a, w} : Finset α), G.Adj y z → z = a := by
    intro y hy z hz hyz
    have hyDa : y ∈ link G J a := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J a hyDa
    have hynv : y ∉ link G J (p.getVert 2) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_insert.mp hz with hz1 | hz'
    · exfalso
      rw [hz1] at hyz
      exact hnotb y hyDa hyz
    rcases Finset.mem_insert.mp hz' with hz2 | hz''
    · exfalso
      rw [hz2] at hyz
      exact hynv (adj_mem_link hyJ hyz.symm)
    rcases Finset.mem_insert.mp hz'' with hz3 | hz'''
    · exact hz3
    · rw [Finset.mem_singleton] at hz'''
      exfalso
      have hne : y ≠ w := fun h => hynv (h ▸ adj_mem_link hwJ hwv2.symm)
      rw [hz'''] at hyz
      exact hJ (Finset.mem_coe.mpr hyJ) (Finset.mem_coe.mpr hwJ) hne hyz
  have hindKa : ∀ y ∈ K ∩ link G J a, ∀ z ∈ K ∩ link G J a, y ≠ z → ¬ G.Adj y z :=
    fun y hy z hz hne =>
      hJ (link_subset J a (Finset.mem_inter.mp hy).2)
        (link_subset J a (Finset.mem_inter.mp hz).2) hne
  have hT1 := isTree_attach_star hbase (x := a) (by simp) (K ∩ link G J a)
    hdisjKa hadjKa huniqKa hindKa
  -- attach the `D b`-leaves at `b`
  have hbP1 : b ∈ ({b, p.getVert 2, a, w} : Finset α) ∪ (K ∩ link G J a) :=
    Finset.mem_union_left _ (by simp)
  have hdisjKb : Disjoint (K ∩ link G J b)
      (({b, p.getVert 2, a, w} : Finset α) ∪ (K ∩ link G J a)) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hyDb : y ∈ link G J b := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J b hyDb
    have hynv : y ∉ link G J (p.getVert 2) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_insert.mp hz with h1 | hz'
      · rw [h1] at hyJ
        exact hb hyJ
      rcases Finset.mem_insert.mp hz' with h1 | hz''
      · rw [h1] at hyJ
        exact hv2J hyJ
      rcases Finset.mem_insert.mp hz'' with h1 | hz'''
      · rw [h1] at hyJ
        exact ha hyJ
      · rw [Finset.mem_singleton] at hz'''
        exact hynv (by rw [hz''']; exact adj_mem_link hwJ hwv2.symm)
    · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
        (Finset.mem_inter.mp hz).2 hyDb
  have hadjKb : ∀ y ∈ K ∩ link G J b, G.Adj b y :=
    fun y hy => link_adj (Finset.mem_inter.mp hy).2
  have huniqKb : ∀ y ∈ K ∩ link G J b,
      ∀ z ∈ (({b, p.getVert 2, a, w} : Finset α) ∪ (K ∩ link G J a)),
        G.Adj y z → z = b := by
    intro y hy z hz hyz
    have hyDb : y ∈ link G J b := (Finset.mem_inter.mp hy).2
    have hyJ : y ∈ J := link_subset J b hyDb
    have hynv : y ∉ link G J (p.getVert 2) := by
      have hyK : y ∈ K := (Finset.mem_inter.mp hy).1
      rw [hK] at hyK
      exact (Finset.mem_sdiff.mp hyK).2
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_insert.mp hz with hz1 | hz'
      · exact hz1
      rcases Finset.mem_insert.mp hz' with hz2 | hz''
      · exfalso
        rw [hz2] at hyz
        exact hynv (adj_mem_link hyJ hyz.symm)
      rcases Finset.mem_insert.mp hz'' with hz3 | hz'''
      · exfalso
        rw [hz3] at hyz
        exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
          (adj_mem_link hyJ hyz.symm) hyDb
      · rw [Finset.mem_singleton] at hz'''
        exfalso
        rw [hz'''] at hyz
        have hne : y ≠ w := fun h => hynv (h ▸ adj_mem_link hwJ hwv2.symm)
        exact hJ (Finset.mem_coe.mpr hyJ) (Finset.mem_coe.mpr hwJ) hne hyz
    · exfalso
      have hzDa : z ∈ link G J a := (Finset.mem_inter.mp hz).2
      exact hJ (Finset.mem_coe.mpr hyJ) (Finset.mem_coe.mpr (link_subset J a hzDa))
        (fun h => Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
          hzDa (h ▸ hyDb)) hyz
  have hindKb : ∀ y ∈ K ∩ link G J b, ∀ z ∈ K ∩ link G J b, y ≠ z → ¬ G.Adj y z :=
    fun y hy z hz hne =>
      hJ (link_subset J b (Finset.mem_inter.mp hy).2)
        (link_subset J b (Finset.mem_inter.mp hz).2) hne
  have hT2 := isTree_attach_star hT1 hbP1 (K ∩ link G J b)
    hdisjKb hadjKb huniqKb hindKb
  -- count
  have hunion : K ∩ link G J a ∪ K ∩ link G J b = K := by
    ext y
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
    · intro h
      have hyU : y ∈ link G J a ∪ link G J b := by
        rw [← hU]
        rw [hK] at h
        exact (Finset.mem_sdiff.mp h).1
      rcases Finset.mem_union.mp hyU with hyU | hyU
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hyU⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hyU⟩)
  have hKsum : (K ∩ link G J a).card + (K ∩ link G J b).card = K.card := by
    have hdisj' : Disjoint (K ∩ link G J a) (K ∩ link G J b) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      calc (K ∩ link G J a) ∩ (K ∩ link G J b) = K ∩ (link G J a ∩ link G J b) := by
            ext y; simp only [Finset.mem_inter]; tauto
        _ = ∅ := by rw [hdisj, Finset.inter_empty]
    have h := Finset.card_union_of_disjoint hdisj'
    rw [hunion] at h
    omega
  have hfinal : vertexConnectivity G + 5 ≤
      (({b, p.getVert 2, a, w} : Finset α) ∪ (K ∩ link G J a) ∪
        (K ∩ link G J b)).card := by
    rw [Finset.card_union_of_disjoint hdisjKb.symm,
      Finset.card_union_of_disjoint hdisjKa.symm]
    have hbc : ({b, p.getVert 2, a, w} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem hbnotAll,
        Finset.card_insert_of_notMem
          (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hv2a, hv2w⟩),
        Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact haw.ne),
        Finset.card_singleton]
    rw [hbc]
    omega
  have := le_largestInducedTreeSize G hT2
  omega

/-- The mirror of `false_of_length_three_of_sees_left`: a `D b`-leaf adjacent to `v₁`. -/
private lemma false_of_length_three_of_sees_right (G : SimpleGraph α)
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hdisj : link G J a ∩ link G J b = ∅)
    {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = G.dist a b) (hL : p.length = 3)
    {w : α} (hwDb : w ∈ link G J b) (hwv1 : G.Adj w (p.getVert 1)) :
    False := by
  have hlen' : p.reverse.length = G.dist b a := by
    rw [Walk.length_reverse, hlen, SimpleGraph.dist_comm]
  have hL' : p.reverse.length = 3 := by
    rw [Walk.length_reverse, hL]
  have hdisj' : link G J b ∩ link G J a = ∅ := by
    rwa [Finset.inter_comm]
  have hwv2' : G.Adj w (p.reverse.getVert 2) := by
    rw [Walk.getVert_reverse, hL]
    simpa using hwv1
  exact false_of_length_three_of_sees_left G hconn htree hJ hab.symm hb ha hDb hDa hdisj'
    hp.reverse hlen' hL' hwDb hwv2'


/-- Attach a single centre `a` at `x` and then a star of leaves at `a`.  Every leaf of `D`
is adjacent to `a` but not to `x`, and its only neighbour in the tree is `x`. -/
lemma isTree_attach_centre_star {G : SimpleGraph α} {T : Finset α}
    (hT : (G.induce (T : Set α)).IsTree) {x a : α} (hx : x ∈ T) (haT : a ∉ T)
    (hax : G.Adj a x) (huniq : ∀ u ∈ T, G.Adj a u → u = x)
    (D : Finset α) (hDT : Disjoint D T) (haD : a ∉ D)
    (hadj : ∀ z ∈ D, G.Adj a z)
    (huniqD : ∀ z ∈ D, ∀ u ∈ T, G.Adj z u → u = x)
    (hnotx : ∀ z ∈ D, ¬ G.Adj z x)
    (hind : ∀ z ∈ D, ∀ z' ∈ D, z ≠ z' → ¬ G.Adj z z') :
    (G.induce ((T ∪ insert a D : Finset α) : Set α)).IsTree := by
  classical
  have hT' : (G.induce ((insert a T : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hT haT hx hax huniq
  have hD' : Disjoint D (insert a T) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz''
    · exact haD hz
    · exact Finset.disjoint_left.mp hDT hz hz''
  have huniq' : ∀ z ∈ D, ∀ u ∈ insert a T, G.Adj z u → u = a := by
    intro z hz u hu hzu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · rfl
    · exfalso
      rw [huniqD z hz u hu' hzu] at hzu
      exact hnotx z hz hzu
  have hres := isTree_attach_star hT' (x := a) (Finset.mem_insert_self a T) D hD' hadj huniq' hind
  have hset : T ∪ insert a D = insert a T ∪ D := by
    rw [Finset.union_insert, Finset.insert_union]
  rw [hset]
  exact hres

/-- The `L = 3` case of the intersection claim when neither end sees the far vertex.
Keeping the edge `v₁ - v₂`, at the `a`-end we add either the `D a`-leaves adjacent to
`v₁` or `a` together with the remaining `D a`-leaves (at least `(d+2)/2` vertices), and
symmetrically at the `b`-end; the two extensions have no edges between them, so the result
is an induced tree of order `≥ d + 4`. -/
private lemma false_of_length_three_of_neither (G : SimpleGraph α)
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hdisj : link G J a ∩ link G J b = ∅)
    {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = G.dist a b) (hL : p.length = 3)
    (hna : ∀ w ∈ link G J a, ¬ G.Adj w (p.getVert 2))
    (hnb : ∀ w ∈ link G J b, ¬ G.Adj w (p.getVert 1)) :
    False := by
  classical
  have h3b : p.getVert 3 = b := by rw [← hL]; exact p.getVert_length
  have h01 : G.Adj a (p.getVert 1) := by
    have h := p.adj_getVert_succ (i := 0) (by omega)
    simpa using h
  have h12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
  have h23 : G.Adj (p.getVert 2) b := by
    have h := p.adj_getVert_succ (i := 2) (by omega)
    simpa [h3b] using h
  have hav2 : ¬ G.Adj a (p.getVert 2) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 2)
      (by omega) (by omega) (by omega) (by omega)
    simpa using h
  have hbv1 : ¬ G.Adj b (p.getVert 1) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 1) (j := 3)
      (by omega) (by omega) (by omega) (by omega)
    rw [h3b] at h
    exact fun hc => h hc.symm
  have hab' : ¬ G.Adj a b := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 3)
      (by omega) (by omega) (by omega) (by omega)
    simpa [h3b] using h
  have hv1J : p.getVert 1 ∉ J := by
    intro h
    exact hna _ (adj_mem_link h h01) h12
  have hv2J : p.getVert 2 ∉ J := by
    intro h
    exact hnb _ (adj_mem_link h h23.symm) h12.symm
  have hav1 : a ≠ p.getVert 1 := by
    have h := getVert_ne (p := p) hp (i := 0) (j := 1) (by omega) (by omega) (by omega)
    simpa using h
  have hav2' : a ≠ p.getVert 2 := by
    have h := getVert_ne (p := p) hp (i := 0) (j := 2) (by omega) (by omega) (by omega)
    simpa using h
  have hbv1' : b ≠ p.getVert 1 := by
    have h := getVert_ne (p := p) hp (i := 1) (j := 3) (by omega) (by omega) (by omega)
    exact fun hc => h (hc.symm.trans h3b.symm)
  have hbv2 : b ≠ p.getVert 2 := by
    have h := getVert_ne (p := p) hp (i := 2) (j := 3) (by omega) (by omega) (by omega)
    exact fun hc => h (hc.symm.trans h3b.symm)
  have hv1v2 : p.getVert 1 ≠ p.getVert 2 := h12.ne
  have hbase : (G.induce (({p.getVert 1, p.getVert 2} : Finset α) : Set α)).IsTree := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact induced_pair_isTree G h12
  -- the four link pieces
  set Pa : Finset α := link G J a ∩ link G J (p.getVert 1) with hPa
  set Ra : Finset α := link G J a \ link G J (p.getVert 1) with hRa
  set Pb : Finset α := link G J b ∩ link G J (p.getVert 2) with hPb
  set Rb : Finset α := link G J b \ link G J (p.getVert 2) with hRb
  have hPa_mem : ∀ z, z ∈ Pa ↔ z ∈ link G J a ∧ z ∈ link G J (p.getVert 1) := by
    intro z; rw [hPa]; exact Finset.mem_inter
  have hRa_mem : ∀ z, z ∈ Ra ↔ z ∈ link G J a ∧ z ∉ link G J (p.getVert 1) := by
    intro z; rw [hRa]; exact Finset.mem_sdiff
  have hPb_mem : ∀ z, z ∈ Pb ↔ z ∈ link G J b ∧ z ∈ link G J (p.getVert 2) := by
    intro z; rw [hPb]; exact Finset.mem_inter
  have hRb_mem : ∀ z, z ∈ Rb ↔ z ∈ link G J b ∧ z ∉ link G J (p.getVert 2) := by
    intro z; rw [hRb]; exact Finset.mem_sdiff
  have hPa_sub : Pa ⊆ link G J a := fun z hz => ((hPa_mem z).mp hz).1
  have hRa_sub : Ra ⊆ link G J a := fun z hz => ((hRa_mem z).mp hz).1
  have hPb_sub : Pb ⊆ link G J b := fun z hz => ((hPb_mem z).mp hz).1
  have hRb_sub : Rb ⊆ link G J b := fun z hz => ((hRb_mem z).mp hz).1
  have hPa_card : Pa.card + Ra.card = vertexConnectivity G + 1 := by
    have h := Finset.card_inter_add_card_sdiff (link G J a) (link G J (p.getVert 1))
    rw [← hPa, ← hRa] at h
    omega
  have hPb_card : Pb.card + Rb.card = vertexConnectivity G + 1 := by
    have h := Finset.card_inter_add_card_sdiff (link G J b) (link G J (p.getVert 2))
    rw [← hPb, ← hRb] at h
    omega
  -- the `a`-end extension
  have hAend : ∃ Xa : Finset α, Xa ⊆ insert a (link G J a) ∧
      Disjoint Xa {p.getVert 1, p.getVert 2} ∧
      vertexConnectivity G + 2 ≤ 2 * Xa.card ∧
      (G.induce (({p.getVert 1, p.getVert 2} ∪ Xa : Finset α) : Set α)).IsTree := by
    by_cases hpa : Ra.card < Pa.card
    · have hdisjA : Disjoint Pa {p.getVert 1, p.getVert 2} := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hzJ : z ∈ J := link_subset J a (hPa_sub hz)
        rcases Finset.mem_insert.mp hz' with h1 | h1
        · exact hv1J (h1 ▸ hzJ)
        · rw [Finset.mem_singleton] at h1
          exact hv2J (h1 ▸ hzJ)
      have huniqA : ∀ z ∈ Pa, ∀ w ∈ ({p.getVert 1, p.getVert 2} : Finset α),
          G.Adj z w → w = p.getVert 1 := by
        intro z hz w hw hzw
        rcases Finset.mem_insert.mp hw with h1 | h1
        · exact h1
        · rw [Finset.mem_singleton] at h1
          exact absurd (h1 ▸ hzw) (hna z (hPa_sub hz))
      have hindA : ∀ z ∈ Pa, ∀ z' ∈ Pa, z ≠ z' → ¬ G.Adj z z' :=
        fun z hz z' hz' hne =>
          hJ (Finset.mem_coe.mpr (link_subset J a (hPa_sub hz)))
            (Finset.mem_coe.mpr (link_subset J a (hPa_sub hz'))) hne
      have hadjA : ∀ z ∈ Pa, G.Adj (p.getVert 1) z :=
        fun z hz => link_adj ((hPa_mem z).mp hz).2
      refine ⟨Pa, ?_, hdisjA, ?_, ?_⟩
      · intro z hz
        exact Finset.mem_insert_of_mem (hPa_sub hz)
      · omega
      · exact isTree_attach_star hbase (x := p.getVert 1) (by simp) Pa hdisjA hadjA huniqA hindA
    · push Not at hpa
      have haRa : a ∉ Ra := fun h => ha (link_subset J a (hRa_sub h))
      have hdisjA : Disjoint Ra {p.getVert 1, p.getVert 2} := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hzJ : z ∈ J := link_subset J a (hRa_sub hz)
        rcases Finset.mem_insert.mp hz' with h1 | h1
        · exact hv1J (h1 ▸ hzJ)
        · rw [Finset.mem_singleton] at h1
          exact hv2J (h1 ▸ hzJ)
      have huniqA : ∀ z ∈ Ra, ∀ w ∈ ({p.getVert 1, p.getVert 2} : Finset α),
          G.Adj z w → w = p.getVert 1 := by
        intro z hz w hw hzw
        rcases Finset.mem_insert.mp hw with h1 | h1
        · exact h1
        · rw [Finset.mem_singleton] at h1
          exact absurd (h1 ▸ hzw) (hna z (hRa_sub hz))
      have huniqa : ∀ w ∈ ({p.getVert 1, p.getVert 2} : Finset α), G.Adj a w → w = p.getVert 1 := by
        intro w hw haw
        rcases Finset.mem_insert.mp hw with h1 | h1
        · exact h1
        · rw [Finset.mem_singleton] at h1
          exact absurd (h1 ▸ haw) hav2
      have hnotxA : ∀ z ∈ Ra, ¬ G.Adj z (p.getVert 1) := by
        intro z hz hzu
        exact ((hRa_mem z).mp hz).2 (adj_mem_link (link_subset J a (hRa_sub hz)) hzu.symm)
      have hindA : ∀ z ∈ Ra, ∀ z' ∈ Ra, z ≠ z' → ¬ G.Adj z z' :=
        fun z hz z' hz' hne =>
          hJ (Finset.mem_coe.mpr (link_subset J a (hRa_sub hz)))
            (Finset.mem_coe.mpr (link_subset J a (hRa_sub hz'))) hne
      have hadjA : ∀ z ∈ Ra, G.Adj a z := fun z hz => link_adj (hRa_sub hz)
      refine ⟨insert a Ra, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with h1 | h1
        · rw [h1]
          exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (hRa_sub h1)
      · rw [Finset.disjoint_left]
        intro z hz hz'
        rcases Finset.mem_insert.mp hz with h1 | h1
        · subst h1
          rcases Finset.mem_insert.mp hz' with h2 | h2
          · exact hav1 h2
          · rw [Finset.mem_singleton] at h2
            exact hav2' h2
        · have hzJ : z ∈ J := link_subset J a (hRa_sub h1)
          rcases Finset.mem_insert.mp hz' with h2 | h2
          · exact hv1J (h2 ▸ hzJ)
          · rw [Finset.mem_singleton] at h2
            exact hv2J (h2 ▸ hzJ)
      · rw [Finset.card_insert_of_notMem haRa]
        omega
      · exact isTree_attach_centre_star hbase (x := p.getVert 1) (by simp)
          (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hav1, hav2'⟩)
          h01 huniqa Ra hdisjA haRa hadjA huniqA hnotxA hindA
  obtain ⟨Xa, hXa_sub, hXa_disj, hXa_card, hTa⟩ := hAend
  -- the `b`-end extension, on top of the `a`-end one
  have hBend : ∃ Xb : Finset α, Xb ⊆ insert b (link G J b) ∧
      Disjoint Xb ({p.getVert 1, p.getVert 2} ∪ Xa) ∧
      vertexConnectivity G + 2 ≤ 2 * Xb.card ∧
      (G.induce (({p.getVert 1, p.getVert 2} ∪ Xa ∪ Xb : Finset α) : Set α)).IsTree := by
    by_cases hpb : Rb.card < Pb.card
    · have hdisjB : Disjoint Pb ({p.getVert 1, p.getVert 2} ∪ Xa) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hzDb : z ∈ link G J b := hPb_sub hz
        have hzJ : z ∈ J := link_subset J b hzDb
        rcases Finset.mem_union.mp hz' with hz' | hz'
        · rcases Finset.mem_insert.mp hz' with h1 | h1
          · exact hv1J (h1 ▸ hzJ)
          · rw [Finset.mem_singleton] at h1
            exact hv2J (h1 ▸ hzJ)
        · rcases Finset.mem_insert.mp (hXa_sub hz') with h1 | h1
          · exact ha (h1 ▸ hzJ)
          · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h1 hzDb
      have huniqB : ∀ z ∈ Pb, ∀ w ∈ ({p.getVert 1, p.getVert 2} ∪ Xa : Finset α),
          G.Adj z w → w = p.getVert 2 := by
        intro z hz w hw hzw
        have hzDb : z ∈ link G J b := hPb_sub hz
        have hzJ : z ∈ J := link_subset J b hzDb
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_insert.mp hw with h1 | h1
          · exact absurd (h1 ▸ hzw) (hnb z hzDb)
          · rw [Finset.mem_singleton] at h1
            exact h1
        · rcases Finset.mem_insert.mp (hXa_sub hw) with h1 | h1
          · exfalso
            exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
              (adj_mem_link hzJ (h1 ▸ hzw).symm) hzDb
          · exfalso
            exact hJ (Finset.mem_coe.mpr hzJ) (Finset.mem_coe.mpr (link_subset J a h1))
              (fun hc => Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h1 (hc ▸ hzDb))
              hzw
      have hindB : ∀ z ∈ Pb, ∀ z' ∈ Pb, z ≠ z' → ¬ G.Adj z z' :=
        fun z hz z' hz' hne =>
          hJ (Finset.mem_coe.mpr (link_subset J b (hPb_sub hz)))
            (Finset.mem_coe.mpr (link_subset J b (hPb_sub hz'))) hne
      have hadjB : ∀ z ∈ Pb, G.Adj (p.getVert 2) z :=
        fun z hz => link_adj ((hPb_mem z).mp hz).2
      refine ⟨Pb, ?_, hdisjB, ?_, ?_⟩
      · intro z hz
        exact Finset.mem_insert_of_mem (hPb_sub hz)
      · omega
      · exact isTree_attach_star hTa (x := p.getVert 2) (by simp) Pb hdisjB hadjB huniqB hindB
    · push Not at hpb
      have hbRb : b ∉ Rb := fun h => notMem_link_self J b ((hRb_mem b).mp h).1
      have hbT : b ∉ ({p.getVert 1, p.getVert 2} ∪ Xa : Finset α) := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_insert.mp h with h1 | h1
          · exact hbv1' h1
          · rw [Finset.mem_singleton] at h1
            exact hbv2 h1
        · rcases Finset.mem_insert.mp (hXa_sub h) with h1 | h1
          · exact hab h1.symm
          · exact hb (link_subset J a h1)
      have huniqa : ∀ u ∈ ({p.getVert 1, p.getVert 2} ∪ Xa : Finset α),
          G.Adj b u → u = p.getVert 2 := by
        intro u hu hbu
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases Finset.mem_insert.mp hu with h1 | h1
          · exact absurd (h1 ▸ hbu) hbv1
          · rw [Finset.mem_singleton] at h1
            exact h1
        · rcases Finset.mem_insert.mp (hXa_sub hu) with h1 | h1
          · exfalso
            exact hab' (h1 ▸ hbu).symm
          · exfalso
            have huJ : u ∈ J := link_subset J a h1
            exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
              h1 (adj_mem_link huJ hbu)
      have hdisjB : Disjoint Rb ({p.getVert 1, p.getVert 2} ∪ Xa) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hzDb : z ∈ link G J b := hRb_sub hz
        have hzJ : z ∈ J := link_subset J b hzDb
        rcases Finset.mem_union.mp hz' with hz' | hz'
        · rcases Finset.mem_insert.mp hz' with h1 | h1
          · exact hv1J (h1 ▸ hzJ)
          · rw [Finset.mem_singleton] at h1
            exact hv2J (h1 ▸ hzJ)
        · rcases Finset.mem_insert.mp (hXa_sub hz') with h1 | h1
          · exact ha (h1 ▸ hzJ)
          · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h1 hzDb
      have huniqD : ∀ z ∈ Rb, ∀ u ∈ ({p.getVert 1, p.getVert 2} ∪ Xa : Finset α),
          G.Adj z u → u = p.getVert 2 := by
        intro z hz u hu hzu
        have hzDb : z ∈ link G J b := hRb_sub hz
        have hzJ : z ∈ J := link_subset J b hzDb
        have hznv2 : z ∉ link G J (p.getVert 2) := ((hRb_mem z).mp hz).2
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases Finset.mem_insert.mp hu with h1 | h1
          · exact absurd (h1 ▸ hzu) (hnb z hzDb)
          · rw [Finset.mem_singleton] at h1
            exact h1
        · rcases Finset.mem_insert.mp (hXa_sub hu) with h1 | h1
          · exfalso
            exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
              (adj_mem_link hzJ (h1 ▸ hzu).symm) hzDb
          · exfalso
            exact hJ (Finset.mem_coe.mpr hzJ) (Finset.mem_coe.mpr (link_subset J a h1))
              (fun hc => Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h1 (hc ▸ hzDb))
              hzu
      have hnotx : ∀ z ∈ Rb, ¬ G.Adj z (p.getVert 2) :=
        fun z hz hzu =>
          ((hRb_mem z).mp hz).2 (adj_mem_link (link_subset J b (hRb_sub hz)) hzu.symm)
      have hindB : ∀ z ∈ Rb, ∀ z' ∈ Rb, z ≠ z' → ¬ G.Adj z z' :=
        fun z hz z' hz' hne =>
          hJ (Finset.mem_coe.mpr (link_subset J b (hRb_sub hz)))
            (Finset.mem_coe.mpr (link_subset J b (hRb_sub hz'))) hne
      have hadjB : ∀ z ∈ Rb, G.Adj b z := fun z hz => link_adj (hRb_sub hz)
      refine ⟨insert b Rb, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with h1 | h1
        · rw [h1]
          exact Finset.mem_insert_self b _
        · exact Finset.mem_insert_of_mem (hRb_sub h1)
      · rw [Finset.disjoint_left]
        intro z hz hz'
        rcases Finset.mem_insert.mp hz with h1 | hz''
        · subst h1
          exact hbT hz'
        · have hzDb : z ∈ link G J b := hRb_sub hz''
          have hzJ : z ∈ J := link_subset J b hzDb
          rcases Finset.mem_union.mp hz' with hz' | hz'
          · rcases Finset.mem_insert.mp hz' with h1 | h1
            · exact hv1J (h1 ▸ hzJ)
            · rw [Finset.mem_singleton] at h1
              exact hv2J (h1 ▸ hzJ)
          · rcases Finset.mem_insert.mp (hXa_sub hz') with h1 | h1
            · exact ha (h1 ▸ hzJ)
            · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h1 hzDb
      · rw [Finset.card_insert_of_notMem hbRb]
        omega
      · exact isTree_attach_centre_star hTa (x := p.getVert 2) (by simp) hbT h23.symm huniqa Rb
          hdisjB hbRb hadjB huniqD hnotx hindB
  obtain ⟨Xb, hXb_sub, hXb_disj, hXb_card, hTb⟩ := hBend
  have hcard : (({p.getVert 1, p.getVert 2} ∪ Xa ∪ Xb : Finset α)).card = 2 + Xa.card + Xb.card := by
    rw [Finset.card_union_of_disjoint hXb_disj.symm, Finset.card_union_of_disjoint hXa_disj.symm]
    have h2 : ({p.getVert 1, p.getVert 2} : Finset α).card = 2 := by
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact hv1v2),
        Finset.card_singleton]
    omega
  have := le_largestInducedTreeSize G hTb
  omega

/-- One end of the middle path, general form.  `T` is an induced tree containing the path
vertex `x`; `y` is the next path vertex towards the end and `c` the end vertex, so that
`y - x` and `c - y` are path edges and `c` is not adjacent to `x`.  The link `D_c = N(c) ∩ J`
is split at `x` (and at `y`), and at least `(d+2)/2` vertices are added to `T`, either as
leaves or together with `y`/`c`. -/
private lemma end_extension (G : SimpleGraph α)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α))
    {T : Finset α} (hT : (G.induce (T : Set α)).IsTree)
    {x y c : α} (hxT : x ∈ T) (hyT : y ∉ T) (hcT : c ∉ T)
    (hxy : G.Adj y x) (hcy : G.Adj y c) (hcx : ¬ G.Adj c x) (hcJ : c ∉ J)
    (hDcard : (link G J c).card = vertexConnectivity G + 1)
    (hyuniq : ∀ u ∈ T, G.Adj y u → u = x)
    (hcuniq : ∀ u ∈ T, G.Adj c u → u = y)
    (hcross : ∀ z ∈ link G J c, ∀ u ∈ T, G.Adj z u → u = x)
    (hDT : Disjoint (link G J c) T) :
    ∃ E : Finset α, Disjoint E T ∧ E ⊆ insert y (insert c (link G J c)) ∧
      vertexConnectivity G + 2 ≤ 2 * E.card ∧
      (G.induce ((T ∪ E : Finset α) : Set α)).IsTree := by
  classical
  have hDJ : link G J c ⊆ J := link_subset J c
  have hDnT : ∀ z ∈ link G J c, z ∉ T := fun z hz => Finset.disjoint_left.mp hDT hz
  set P : Finset α := link G J c ∩ link G J x with hPdef
  set R : Finset α := link G J c \ link G J x with hRdef
  have hP_mem : ∀ z, z ∈ P ↔ z ∈ link G J c ∧ z ∈ link G J x := by
    intro z; rw [hPdef]; exact Finset.mem_inter
  have hR_mem : ∀ z, z ∈ R ↔ z ∈ link G J c ∧ z ∉ link G J x := by
    intro z; rw [hRdef]; exact Finset.mem_sdiff
  have hP_sub : P ⊆ link G J c := fun z hz => ((hP_mem z).mp hz).1
  have hR_sub : R ⊆ link G J c := fun z hz => ((hR_mem z).mp hz).1
  have hPR : P.card + R.card = vertexConnectivity G + 1 := by
    have h := Finset.card_inter_add_card_sdiff (link G J c) (link G J x)
    rw [← hPdef, ← hRdef] at h
    rw [hDcard] at h
    omega
  by_cases hP0 : P.card = 0
  · have hPempty : ∀ z ∈ link G J c, ¬ G.Adj z x := by
      intro z hz hzx
      have hzP : z ∈ P := (hP_mem z).mpr ⟨hz, adj_mem_link (hDJ hz) hzx.symm⟩
      have hPnil : P = ∅ := Finset.card_eq_zero.mp hP0
      rw [hPnil] at hzP
      exact Finset.notMem_empty z hzP
    have hTy : (G.induce ((insert y T : Finset α) : Set α)).IsTree :=
      isTree_insert_leaf G hT hyT hxT hxy hyuniq
    set Q : Finset α := link G J c ∩ link G J y with hQdef
    set R2 : Finset α := link G J c \ link G J y with hR2def
    have hQ_mem : ∀ z, z ∈ Q ↔ z ∈ link G J c ∧ z ∈ link G J y := by
      intro z; rw [hQdef]; exact Finset.mem_inter
    have hR2_mem : ∀ z, z ∈ R2 ↔ z ∈ link G J c ∧ z ∉ link G J y := by
      intro z; rw [hR2def]; exact Finset.mem_sdiff
    have hQ_sub : Q ⊆ link G J c := fun z hz => ((hQ_mem z).mp hz).1
    have hR2_sub : R2 ⊆ link G J c := fun z hz => ((hR2_mem z).mp hz).1
    have hQR2 : Q.card + R2.card = vertexConnectivity G + 1 := by
      have h := Finset.card_inter_add_card_sdiff (link G J c) (link G J y)
      rw [← hQdef, ← hR2def] at h
      rw [hDcard] at h
      omega
    have hyQ : y ∉ Q := fun h => notMem_link_self J y ((hQ_mem y).mp h).2
    by_cases hQc : vertexConnectivity G + 2 ≤ 2 * Q.card
    · refine ⟨insert y Q, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz hzT
        rcases Finset.mem_insert.mp hz with h1 | h1
        · exact hyT (h1 ▸ hzT)
        · exact hDnT z (hQ_sub h1) hzT
      · intro z hz
        rcases Finset.mem_insert.mp hz with h1 | h1
        · rw [h1]
          exact Finset.mem_insert_self y _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQ_sub h1))
      · rw [Finset.card_insert_of_notMem hyQ]
        omega
      · have hdisj : Disjoint Q (insert y T) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rcases Finset.mem_insert.mp hz' with h1 | h1
          · exact hyQ (h1 ▸ hz)
          · exact hDnT z (hQ_sub hz) h1
        have hadj : ∀ z ∈ Q, G.Adj y z := fun z hz => link_adj ((hQ_mem z).mp hz).2
        have huniq : ∀ z ∈ Q, ∀ u ∈ insert y T, G.Adj z u → u = y := by
          intro z hz u hu hzu
          rcases Finset.mem_insert.mp hu with h1 | h1
          · exact h1
          · exfalso
            have hux : u = x := hcross z (hQ_sub hz) u h1 hzu
            exact hPempty z (hQ_sub hz) (hux ▸ hzu)
        have hind : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → ¬ G.Adj z z' :=
          fun z hz z' hz' hne => hJ (Finset.mem_coe.mpr (hDJ (hQ_sub hz)))
            (Finset.mem_coe.mpr (hDJ (hQ_sub hz'))) hne
        have hset : T ∪ insert y Q = insert y T ∪ Q := by
          rw [Finset.union_insert, Finset.insert_union]
        rw [hset]
        exact isTree_attach_star hTy (x := y) (Finset.mem_insert_self y T) Q hdisj hadj huniq hind
    · push Not at hQc
      have hyR2 : y ∉ R2 := by
        intro h
        have hyD : y ∈ link G J c := ((hR2_mem y).mp h).1
        have hyJ : y ∈ J := hDJ hyD
        have hyP : y ∈ P := (hP_mem y).mpr ⟨hyD, adj_mem_link hyJ hxy.symm⟩
        have hPnil : P = ∅ := Finset.card_eq_zero.mp hP0
        rw [hPnil] at hyP
        exact Finset.notMem_empty y hyP
      have hcR2 : c ∉ R2 := fun h => notMem_link_self J c ((hR2_mem c).mp h).1
      have hcTy : c ∉ insert y T := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hcy.ne', hcT⟩
      have hcuniq' : ∀ u ∈ insert y T, G.Adj c u → u = y := by
        intro u hu hcu
        rcases Finset.mem_insert.mp hu with h1 | h1
        · exact h1
        · exact hcuniq u h1 hcu
      have hTc : (G.induce ((insert c (insert y T) : Finset α) : Set α)).IsTree :=
        isTree_insert_leaf G hTy hcTy (Finset.mem_insert_self y T) hcy.symm hcuniq'
      refine ⟨insert y (insert c R2), ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz hzT
        rcases Finset.mem_insert.mp hz with h1 | hz'
        · exact hyT (h1 ▸ hzT)
        rcases Finset.mem_insert.mp hz' with h2 | h2
        · exact hcT (h2 ▸ hzT)
        · exact hDnT z (hR2_sub h2) hzT
      · intro z hz
        rcases Finset.mem_insert.mp hz with h1 | hz'
        · rw [h1]
          exact Finset.mem_insert_self y _
        rcases Finset.mem_insert.mp hz' with h2 | h2
        · rw [h2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self c _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hR2_sub h2))
      · rw [Finset.card_insert_of_notMem (by
            rw [Finset.mem_insert]
            exact fun h => h.elim (fun h1 => hcy.ne h1) hyR2),
          Finset.card_insert_of_notMem hcR2]
        omega
      · have hdisj : Disjoint R2 (insert c (insert y T)) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rcases Finset.mem_insert.mp hz' with h1 | hz''
          · exact hcR2 (h1 ▸ hz)
          rcases Finset.mem_insert.mp hz'' with h2 | h2
          · exact hyR2 (h2 ▸ hz)
          · exact hDnT z (hR2_sub hz) h2
        have hadj : ∀ z ∈ R2, G.Adj c z := fun z hz => link_adj ((hR2_mem z).mp hz).1
        have huniq : ∀ z ∈ R2, ∀ u ∈ insert c (insert y T), G.Adj z u → u = c := by
          intro z hz u hu hzu
          rcases Finset.mem_insert.mp hu with h1 | hu'
          · exact h1
          rcases Finset.mem_insert.mp hu' with h2 | h2
          · exfalso
            exact ((hR2_mem z).mp hz).2 (adj_mem_link (hDJ (hR2_sub hz)) (h2 ▸ hzu).symm)
          · exfalso
            have hux : u = x := hcross z (hR2_sub hz) u h2 hzu
            exact hPempty z (hR2_sub hz) (hux ▸ hzu)
        have hind : ∀ z ∈ R2, ∀ z' ∈ R2, z ≠ z' → ¬ G.Adj z z' :=
          fun z hz z' hz' hne => hJ (Finset.mem_coe.mpr (hDJ (hR2_sub hz)))
            (Finset.mem_coe.mpr (hDJ (hR2_sub hz'))) hne
        have hset : T ∪ insert y (insert c R2) = insert c (insert y T) ∪ R2 := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hset]
        exact isTree_attach_star hTc (x := c) (Finset.mem_insert_self c _) R2 hdisj hadj huniq hind
  · have hPpos : 0 < P.card := Nat.pos_of_ne_zero hP0
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hPpos
    have hwD : w ∈ link G J c := ((hP_mem w).mp hw).1
    have hwx : w ∈ link G J x := ((hP_mem w).mp hw).2
    have hwJ : w ∈ J := hDJ hwD
    have hwT : w ∉ T := hDnT w hwD
    by_cases hPc : vertexConnectivity G + 2 ≤ 2 * P.card
    · refine ⟨P, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz hzT
        exact hDnT z (hP_sub hz) hzT
      · intro z hz
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP_sub hz))
      · exact hPc
      · have hadj : ∀ z ∈ P, G.Adj x z := fun z hz => link_adj ((hP_mem z).mp hz).2
        have huniq : ∀ z ∈ P, ∀ u ∈ T, G.Adj z u → u = x :=
          fun z hz u hu hzu => hcross z (hP_sub hz) u hu hzu
        have hind : ∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → ¬ G.Adj z z' :=
          fun z hz z' hz' hne => hJ (Finset.mem_coe.mpr (hDJ (hP_sub hz)))
            (Finset.mem_coe.mpr (hDJ (hP_sub hz'))) hne
        have hdisj : Disjoint P T := by
          rw [Finset.disjoint_left]
          intro z hz hzT
          exact hDnT z (hP_sub hz) hzT
        exact isTree_attach_star hT (x := x) hxT P hdisj hadj huniq hind
    · push Not at hPc
      have hcw : c ≠ w := fun h => hcJ (h.symm ▸ hwJ)
      have hcT' : c ∉ insert w T := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hcw, hcT⟩
      have huniqc : ∀ u ∈ insert w T, G.Adj c u → u = w := by
        intro u hu hcu
        rcases Finset.mem_insert.mp hu with h1 | h1
        · exact h1
        · exfalso
          have huy : u = y := hcuniq u h1 hcu
          rw [huy] at h1
          exact hyT h1
      have hTw : (G.induce ((insert w T : Finset α) : Set α)).IsTree :=
        isTree_insert_leaf G hT hwT hxT (link_adj hwx).symm
          (fun u hu hwu => hcross w hwD u hu hwu)
      have hcR : c ∉ R := fun h => notMem_link_self J c ((hR_mem c).mp h).1
      have hdisjR : Disjoint R (insert w T) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        rcases Finset.mem_insert.mp hz' with h1 | h1
        · exact ((hR_mem z).mp hz).2 (h1 ▸ hwx)
        · exact hDnT z (hR_sub hz) h1
      have hadjR : ∀ z ∈ R, G.Adj c z := fun z hz => link_adj ((hR_mem z).mp hz).1
      have huniqR : ∀ z ∈ R, ∀ u ∈ insert w T, G.Adj z u → u = w := by
        intro z hz u hu hzu
        rcases Finset.mem_insert.mp hu with h1 | h1
        · exfalso
          have hzJ : z ∈ J := hDJ (hR_sub hz)
          exact hJ (Finset.mem_coe.mpr hzJ) (Finset.mem_coe.mpr hwJ)
            (fun h => ((hR_mem z).mp hz).2 (h ▸ hwx)) (h1 ▸ hzu)
        · exfalso
          have hux : u = x := hcross z (hR_sub hz) u h1 hzu
          exact ((hR_mem z).mp hz).2 (adj_mem_link (hDJ (hR_sub hz)) (hux ▸ hzu).symm)
      have hnotx : ∀ z ∈ R, ¬ G.Adj z w := by
        intro z hz hzw
        have hzJ : z ∈ J := hDJ (hR_sub hz)
        have hzw' : z ≠ w := fun h => ((hR_mem z).mp hz).2 (h ▸ hwx)
        exact hJ (Finset.mem_coe.mpr hzJ) (Finset.mem_coe.mpr hwJ) hzw' hzw
      have hindR : ∀ z ∈ R, ∀ z' ∈ R, z ≠ z' → ¬ G.Adj z z' :=
        fun z hz z' hz' hne => hJ (Finset.mem_coe.mpr (hDJ (hR_sub hz)))
          (Finset.mem_coe.mpr (hDJ (hR_sub hz'))) hne
      refine ⟨insert w (insert c R), ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz hzT
        rcases Finset.mem_insert.mp hz with h1 | hz'
        · exact hwT (h1 ▸ hzT)
        rcases Finset.mem_insert.mp hz' with h2 | h2
        · exact hcT (h2 ▸ hzT)
        · exact hDnT z (hR_sub h2) hzT
      · intro z hz
        rcases Finset.mem_insert.mp hz with h1 | hz'
        · rw [h1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwD)
        rcases Finset.mem_insert.mp hz' with h2 | h2
        · rw [h2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self c _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hR_sub h2))
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hcR]
        · omega
        · rw [Finset.mem_insert]
          exact fun h => h.elim (fun h1 => hcw.symm h1) (fun h1 => ((hR_mem w).mp h1).2 hwx)
      have hset : T ∪ insert w (insert c R) = insert w T ∪ insert c R := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hset]
      exact isTree_attach_centre_star hTw (x := w) (Finset.mem_insert_self w T) hcT'
        (link_adj hwD) huniqc R hdisjR hcR hadjR huniqR hnotx hindR

/-- The `L ≥ 4` case of the intersection claim: keep the middle path `v₂ … v_{L-2}` and
extend it at both ends with the end-extension of `end_extension`; each end adds at least
`(d+2)/2` vertices, so the induced tree has order `≥ |M| + d + 2 ≥ d + 3`. -/
private lemma false_of_length_ge_four (G : SimpleGraph α)
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α} (hab : a ≠ b)
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hdisj : link G J a ∩ link G J b = ∅)
    {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = G.dist a b) (hL : 4 ≤ p.length) :
    False := by
  classical
  set M : Finset α := (Finset.Icc 2 (p.length - 2)).image (fun i => p.getVert i) with hMdef
  have hMmem : ∀ z, z ∈ M ↔ ∃ i ∈ Finset.Icc 2 (p.length - 2), p.getVert i = z := by
    intro z; rw [hMdef]; exact Finset.mem_image
  have hMinj : Set.InjOn p.getVert ↑(Finset.Icc 2 (p.length - 2)) := by
    intro i hi j hj hij
    have hi' : i ∈ Finset.Icc 2 (p.length - 2) := by simpa using hi
    have hj' : j ∈ Finset.Icc 2 (p.length - 2) := by simpa using hj
    exact hp.getVert_injOn (le_trans (Finset.mem_Icc.mp hi').2 (Nat.sub_le _ _))
      (le_trans (Finset.mem_Icc.mp hj').2 (Nat.sub_le _ _)) hij
  have hMtree : (G.induce (M : Set α)).IsTree := by
    rw [hMdef]
    exact isTree_image_Icc_getVert hconn hp hlen (by omega) (by omega)
  have hMcard : M.card = p.length - 3 := by
    rw [hMdef, Finset.card_image_of_injOn hMinj, Nat.card_Icc]
    omega
  have hMpos : 1 ≤ M.card := by rw [hMcard]; omega
  have hM_adj_a : ∀ u ∈ M, ¬ G.Adj a u := by
    intro u hu
    rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := j)
      (by omega) (by omega) (by omega) (by omega)
    simpa using h
  have hM_adj_b : ∀ u ∈ M, ¬ G.Adj b u := by
    intro u hu
    rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := j) (j := p.length)
      (by omega) (by omega) (by omega) (by omega)
    rw [p.getVert_length] at h
    exact fun hc => h hc.symm
  have hv2M : p.getVert 2 ∈ M :=
    (hMmem _).mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hvL2M : p.getVert (p.length - 2) ∈ M :=
    (hMmem _).mpr ⟨p.length - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hv1M : p.getVert 1 ∉ M := by
    intro h
    rcases (hMmem _).mp h with ⟨j, hj, hjeq⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have h1 : p.getVert 1 = p.getVert j := hjeq.symm
    have := hp.getVert_injOn (by omega : 1 ≤ p.length) (by omega : j ≤ p.length) h1
    omega
  have hvL1M : p.getVert (p.length - 1) ∉ M := by
    intro h
    rcases (hMmem _).mp h with ⟨j, hj, hjeq⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have := hp.getVert_injOn (by omega : j ≤ p.length) (by omega : p.length - 1 ≤ p.length) hjeq
    omega
  have haM : a ∉ M := by
    intro h
    rcases (hMmem a).mp h with ⟨j, hj, hjeq⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have h0 : p.getVert 0 = a := p.getVert_zero
    have h1 : p.getVert j = p.getVert 0 := by rw [hjeq, h0]
    have := hp.getVert_injOn (by omega : j ≤ p.length) (by omega : 0 ≤ p.length) h1
    omega
  have hbM : b ∉ M := by
    intro h
    rcases (hMmem b).mp h with ⟨j, hj, hjeq⟩
    obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
    have h1 : p.getVert j = p.getVert p.length := by rw [hjeq, p.getVert_length]
    have := hp.getVert_injOn (by omega : j ≤ p.length) (by omega : p.length ≤ p.length) h1
    omega
  -- first end: at `v₂`, with `v₁` and `a`
  have h12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
  have h01 : G.Adj a (p.getVert 1) := by
    have h := p.adj_getVert_succ (i := 0) (by omega)
    simpa using h
  have hav2 : ¬ G.Adj a (p.getVert 2) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := 2)
      (by omega) (by omega) (by omega) (by omega)
    simpa using h
  obtain ⟨Xa, hXa_disj, hXa_sub, hXa_card, hTa⟩ :=
    end_extension G htree hJ hMtree (x := p.getVert 2) (y := p.getVert 1) (c := a)
      hv2M hv1M haM h12 h01.symm hav2 ha hDa
      (by
        intro u hu h1u
        rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
        obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
        by_cases h : j = 2
        · rw [h]
        · exfalso
          exact not_adj_getVert_of_lt (p := p) hconn hlen (i := 1) (j := j)
            (by omega) (by omega) (by omega) (by omega) h1u)
      (fun u hu hau => absurd hau (hM_adj_a u hu))
      (by
        intro z hz u hu hzu
        rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
        obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
        by_cases h : j = 2
        · rw [h]
        · exfalso
          exact not_adj_getVert_of_mem_link_left hconn hlen hz (by omega) (by omega) hzu)
      (by
        rw [Finset.disjoint_left]
        intro z hz hzM
        exact hM_adj_a z hzM (link_adj hz))
  -- second end: at `v_{L-2}`, with `v_{L-1}` and `b`
  have hL1 : G.Adj (p.getVert (p.length - 1)) (p.getVert (p.length - 2)) := by
    have h := p.adj_getVert_succ (i := p.length - 2) (by omega)
    rw [show p.length - 2 + 1 = p.length - 1 from by omega] at h
    exact h.symm
  have hLb : G.Adj (p.getVert (p.length - 1)) b := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    have h2 : p.getVert (p.length - 1 + 1) = b := by
      rw [show p.length - 1 + 1 = p.length from by omega]
      exact p.getVert_length
    rw [h2] at h
    exact h
  have hbL2 : ¬ G.Adj b (p.getVert (p.length - 2)) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := p.length - 2) (j := p.length)
      (by omega) (by omega) (by omega) (by omega)
    rw [p.getVert_length] at h
    exact fun hc => h hc.symm
  have havL1 : ¬ G.Adj a (p.getVert (p.length - 1)) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := p.length - 1)
      (by omega) (by omega) (by omega) (by omega)
    simpa using h
  have hbv1 : ¬ G.Adj b (p.getVert 1) := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 1) (j := p.length)
      (by omega) (by omega) (by omega) (by omega)
    rw [p.getVert_length] at h
    exact fun hc => h hc.symm
  have hab' : ¬ G.Adj a b := by
    have h := not_adj_getVert_of_lt (p := p) hconn hlen (i := 0) (j := p.length)
      (by omega) (by omega) (by omega) (by omega)
    rw [p.getVert_length] at h
    simpa using h
  have hyXa : p.getVert (p.length - 1) ∉ Xa := by
    intro h
    rcases Finset.mem_insert.mp (hXa_sub h) with h1 | h1
    · have := hp.getVert_injOn (by omega : 1 ≤ p.length) (by omega : p.length - 1 ≤ p.length) h1.symm
      omega
    rcases Finset.mem_insert.mp h1 with h2 | h2
    · have h0 : p.getVert 0 = a := p.getVert_zero
      have := hp.getVert_injOn (by omega : 0 ≤ p.length) (by omega : p.length - 1 ≤ p.length)
        (by rw [h0, h2])
      omega
    · exact havL1 (link_adj h2)
  have hbXa : b ∉ Xa := by
    intro h
    rcases Finset.mem_insert.mp (hXa_sub h) with h1 | h1
    · have h1' : p.getVert p.length = p.getVert 1 := p.getVert_length.trans h1
      have := hp.getVert_injOn (by omega : p.length ≤ p.length) (by omega : 1 ≤ p.length) h1'
      omega
    rcases Finset.mem_insert.mp h1 with h2 | h2
    · exact hab h2.symm
    · exact hb (link_subset J a h2)
  have hyT : p.getVert (p.length - 1) ∉ M ∪ Xa := by
    rw [Finset.mem_union]
    exact fun h => h.elim hvL1M hyXa
  have hbT : b ∉ M ∪ Xa := by
    rw [Finset.mem_union]
    exact fun h => h.elim hbM hbXa
  obtain ⟨Xb, hXb_disj, hXb_sub, hXb_card, hTb⟩ :=
    end_extension G htree hJ hTa (x := p.getVert (p.length - 2)) (y := p.getVert (p.length - 1))
      (c := b) (Finset.mem_union_left _ hvL2M) hyT hbT hL1 hLb hbL2 hb hDb
      (by
        intro u hu hLu
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
          obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
          by_cases h : j = p.length - 2
          · rw [h]
          · exfalso
            exact not_adj_getVert_of_lt (p := p) hconn hlen (i := j) (j := p.length - 1)
              (by omega) (by omega) (by omega) (by omega) hLu.symm
        · rcases Finset.mem_insert.mp (hXa_sub hu) with h1 | h1
          · exfalso
            exact not_adj_getVert_of_lt (p := p) hconn hlen (i := 1) (j := p.length - 1)
              (by omega) (by omega) (by omega) (by omega) (h1 ▸ hLu).symm
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exfalso
              exact havL1 (h2 ▸ hLu).symm
            · exfalso
              exact not_adj_getVert_of_mem_link_left hconn hlen h2 (j := p.length - 1)
                (by omega) (by omega) hLu.symm)
      (by
        intro u hu hbu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact absurd hbu (hM_adj_b u hu)
        · rcases Finset.mem_insert.mp (hXa_sub hu) with h1 | h1
          · exfalso
            exact hbv1 (h1 ▸ hbu)
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exfalso
              exact hab' (h2 ▸ hbu).symm
            · exfalso
              exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
                h2 (adj_mem_link (link_subset J a h2) hbu))
      (by
        intro z hz u hu hzu
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases (hMmem u).mp hu with ⟨j, hj, rfl⟩
          obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
          by_cases h : j = p.length - 2
          · rw [h]
          · exfalso
            exact not_adj_getVert_of_mem_link_right hconn hlen hz (j := j) (by omega) hzu
        · rcases Finset.mem_insert.mp (hXa_sub hu) with h1 | h1
          · exfalso
            exact not_adj_getVert_of_mem_link_right hconn hlen hz (j := 1) (by omega) (h1 ▸ hzu)
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exfalso
              exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
                (adj_mem_link (link_subset J b hz) (h2 ▸ hzu).symm) hz
            · exfalso
              rcases eq_or_ne u z with huz | huz
              · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h2 (huz ▸ hz)
              · exact hJ (Finset.mem_coe.mpr (link_subset J a h2)) (Finset.mem_coe.mpr (link_subset J b hz)) huz hzu.symm)
      (by
        rw [Finset.disjoint_left]
        intro z hz hz'
        rcases Finset.mem_union.mp hz' with hz' | hz'
        · exact hM_adj_b z hz' (link_adj hz)
        · rcases Finset.mem_insert.mp (hXa_sub hz') with h1 | h1
          · exact hbv1 (h1 ▸ link_adj hz)
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact ha (h2 ▸ link_subset J b hz)
            · exact Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) h2 hz)
  have hcard : (M ∪ Xa ∪ Xb).card = M.card + Xa.card + Xb.card := by
    rw [Finset.card_union_of_disjoint hXb_disj.symm, Finset.card_union_of_disjoint hXa_disj.symm]
  have h := le_largestInducedTreeSize G hTb
  omega

/-- **The crux of the intersection claim**: two non-adjacent vertices outside `J` with full
links cannot have disjoint links (a shortest path between them would give an induced tree of
order `≥ κ(G) + 3`). -/
private lemma exists_inter_of_card_eq_kappa_add_one (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α}
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1)
    (hnab : ¬ G.Adj a b)
    (hdisj : link G J a ∩ link G J b = ∅) :
    False := by
  classical
  have hab : a ≠ b := by
    intro h
    have h1 : (link G J a ∩ link G J b).card = vertexConnectivity G + 1 := by
      rw [← h, Finset.inter_self, hDa]
    rw [hdisj] at h1
    simp at h1
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist a b
  have hLpos : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exfalso
      have h0 : p.getVert 0 = p.getVert p.length := by rw [h]
      rw [p.getVert_zero, p.getVert_length] at h0
      exact hab h0
    · exact h
  rcases Nat.lt_or_ge p.length 2 with h2 | h2
  · rcases Nat.lt_or_ge p.length 1 with h0 | h1
    · exfalso
      have h0' : p.length = 0 := by omega
      have hb0 : p.getVert 0 = p.getVert p.length := by rw [h0']
      rw [p.getVert_zero, p.getVert_length] at hb0
      exact hab hb0
    · have h1' : p.length = 1 := by omega
      have hadj := p.adj_getVert_succ (i := 0) (by omega)
      have hb1 : p.getVert 1 = b := by rw [← h1']; exact p.getVert_length
      rw [p.getVert_zero, hb1] at hadj
      exact hnab hadj
  rcases Nat.lt_or_ge p.length 3 with h3 | h3
  · exact false_of_length_two G hconn htree hJ hab ha hb hDa hDb hdisj hp hlen (by omega)
  rcases Nat.lt_or_ge p.length 4 with h4 | h4
  · have hL3 : p.length = 3 := by omega
    by_cases hseeA : ∃ w ∈ link G J a, G.Adj w (p.getVert 2)
    · obtain ⟨w, hw, hwv⟩ := hseeA
      exact false_of_length_three_of_sees_left G hconn htree hJ hab ha hb hDa hDb hdisj
        hp hlen hL3 hw hwv
    by_cases hseeB : ∃ w ∈ link G J b, G.Adj w (p.getVert 1)
    · obtain ⟨w, hw, hwv⟩ := hseeB
      exact false_of_length_three_of_sees_right G hconn htree hJ hab ha hb hDa hDb hdisj
        hp hlen hL3 hw hwv
    · exact false_of_length_three_of_neither G hconn htree hJ hab ha hb hDa hDb hdisj
        hp hlen hL3
        (fun w hw hc => hseeA ⟨w, hw, hc⟩)
        (fun w hw hc => hseeB ⟨w, hw, hc⟩)
  · exact false_of_length_ge_four G hconn htree hJ hab ha hb hDa hDb hdisj hp hlen (by omega)

/-- **Intersection claim** (report Lemma 2), doubled form: two vertices outside an
independent set `J` with full links satisfy `2 |D a ∩ D b| ≥ κ(G) + 2`. -/
lemma two_mul_card_inter_ge (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) {a b : α}
    (ha : a ∉ J) (hb : b ∉ J)
    (hDa : (link G J a).card = vertexConnectivity G + 1)
    (hDb : (link G J b).card = vertexConnectivity G + 1) :
    vertexConnectivity G + 2 ≤ 2 * (link G J a ∩ link G J b).card := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [Finset.inter_self, hDa]
    omega
  by_cases hnab : G.Adj a b
  · exact two_mul_card_inter_ge_of_adj G htree hJ ha hb hDa hDb hnab
  · by_cases h : link G J a ∩ link G J b = ∅
    · exact absurd h (exists_inter_of_card_eq_kappa_add_one G hconn htree hJ ha hb hDa hDb hnab)
    · have hne : (link G J a ∩ link G J b).Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      obtain ⟨w, hw⟩ := hne
      exact two_mul_card_inter_ge_of_not_adj_of_inter_nonempty G htree hJ hab ha hb hDa hDb hnab hw

/-! ## The counting argument -/

/-- Edge double count: summing the link sizes over `N(J)` counts every edge from `J`. -/
private lemma sum_link_eq_sum_degree (G : SimpleGraph α) (J : Finset α) :
    ∑ v ∈ setNeighbor G J, (link G J v).card = ∑ j ∈ J, G.degree j := by
  classical
  have h1 : ∀ v : α, (link G J v).card = ∑ j ∈ J, if G.Adj v j then 1 else 0 := by
    intro v
    rw [link, Finset.card_filter]
  calc ∑ v ∈ setNeighbor G J, (link G J v).card
      = ∑ v ∈ setNeighbor G J, ∑ j ∈ J, if G.Adj v j then 1 else 0 :=
        Finset.sum_congr rfl (fun v _ => h1 v)
    _ = ∑ j ∈ J, ∑ v ∈ setNeighbor G J, if G.Adj v j then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ J, G.degree j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hsub : G.neighborFinset j ⊆ setNeighbor G J := by
          intro v hv
          rw [mem_setNeighbor]
          exact ⟨j, hj, (G.mem_neighborFinset j v).mp hv |>.symm⟩
        have hfilter : (setNeighbor G J).filter (fun v => G.Adj v j) = G.neighborFinset j := by
          apply Finset.Subset.antisymm
          · intro v hv
            exact (G.mem_neighborFinset j v).mpr (Finset.mem_filter.mp hv).2.symm
          · intro v hv
            exact Finset.mem_filter.mpr ⟨hsub hv, (G.mem_neighborFinset j v).mp hv |>.symm⟩
        calc ∑ v ∈ setNeighbor G J, (if G.Adj v j then 1 else 0)
            = ((setNeighbor G J).filter (fun v => G.Adj v j)).card := (Finset.card_filter _ _).symm
          _ = (G.neighborFinset j).card := by rw [hfilter]
          _ = G.degree j := G.card_neighborFinset_eq_degree j

/-- Elementary identity behind the lower bound: `k (k-1)` is the number of ordered pairs of
distinct elements of a `k`-element set, summed over the elements adjacent to `j`. -/
private lemma card_filter_mul_card_filter_sub_one (G : SimpleGraph α) (B : Finset α) (j : α) :
    (B.filter (fun v => G.Adj v j)).card * ((B.filter (fun v => G.Adj v j)).card - 1)
      = ∑ u ∈ B, ∑ v ∈ B.erase u, (if G.Adj u j ∧ G.Adj v j then 1 else 0) := by
  classical
  set Bj : Finset α := B.filter (fun v => G.Adj v j) with hBj
  have h1 : ∀ u ∈ B, ∑ v ∈ B.erase u, (if G.Adj u j ∧ G.Adj v j then 1 else 0)
      = if G.Adj u j then (Bj.erase u).card else 0 := by
    intro u hu
    by_cases huB : G.Adj u j
    · rw [if_pos huB]
      have hinner : ∑ v ∈ B.erase u, (if G.Adj u j ∧ G.Adj v j then 1 else 0)
          = ∑ v ∈ B.erase u, (if G.Adj v j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hvj : G.Adj v j <;> simp [huB, hvj]
      rw [hinner, ← Finset.card_filter]
      congr 1
      rw [hBj, Finset.filter_erase]
    · rw [if_neg huB]
      apply Finset.sum_eq_zero
      intro v hv
      rw [if_neg (show ¬ (G.Adj u j ∧ G.Adj v j) from fun h => huB h.1)]
  calc Bj.card * (Bj.card - 1)
      = ∑ _u ∈ Bj, (Bj.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ Bj, (Bj.erase u).card :=
        Finset.sum_congr rfl (fun u hu => by rw [Finset.card_erase_of_mem hu])
    _ = ∑ u ∈ B, if G.Adj u j then (Bj.erase u).card else 0 := by
        rw [hBj, Finset.sum_filter]
    _ = ∑ u ∈ B, ∑ v ∈ B.erase u, (if G.Adj u j ∧ G.Adj v j then 1 else 0) :=
        Finset.sum_congr rfl (fun u hu => (h1 u hu).symm)

/-! ## The Main Lemma: the counting argument -/

/-- Pure arithmetic core of the counting argument: if `d ≥ 1`, `s ≥ m + 2`,
`(s - m) * d + x ≤ h` and `(h - 1) * (d + 2) ≤ 2 * ((d - 1) * (d + 1) + x)`, then `False`. -/
private lemma counting_contradiction (d x h m s : ℕ) (hd : 1 ≤ d) (hsm : m + 2 ≤ s)
    (hh : (s - m) * d + x ≤ h)
    (hineq : (h - 1) * (d + 2) ≤ 2 * ((d - 1) * (d + 1) + x)) : False := by
  have hms : m ≤ s := by omega
  have hh2 : 2 ≤ h := by
    have h1 : 2 ≤ s - m := by omega
    have h2 : 2 ≤ (s - m) * d := by
      have h3 := Nat.mul_le_mul h1 hd
      simpa using h3
    omega
  have hhc : ((s : ℤ) - m) * d + x ≤ h := by
    have h1 : (((s - m) * d + x : ℕ) : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have h2 : ((s - m : ℕ) : ℤ) = (s : ℤ) - m := by rw [Nat.cast_sub hms]
    push_cast at h1
    rwa [h2] at h1
  have hineqc : ((h : ℤ) - 1) * ((d : ℤ) + 2) ≤
      2 * (((d : ℤ) - 1) * ((d : ℤ) + 1) + x) := by
    have h1 : (((h - 1) * (d + 2) : ℕ) : ℤ) ≤
        ((2 * ((d - 1) * (d + 1) + x) : ℕ) : ℤ) := by exact_mod_cast hineq
    have h2 : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    have h3 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    push_cast at h1
    rwa [h2, h3] at h1
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hx' : (0 : ℤ) ≤ x := by exact_mod_cast Nat.zero_le x
  have hsm' : (m : ℤ) + 2 ≤ s := by exact_mod_cast hsm
  have h2d : 2 * (d : ℤ) ≤ ((s : ℤ) - m) * d := by nlinarith
  have hh2' : 2 * (d : ℤ) + x ≤ h := by nlinarith
  have h1 : 2 * (d : ℤ) + x - 1 ≤ (h : ℤ) - 1 := by nlinarith
  have h2 : (2 * (d : ℤ) + x - 1) * ((d : ℤ) + 2) ≤
      2 * (((d : ℤ) - 1) * ((d : ℤ) + 1) + x) := by
    have h3 : (0 : ℤ) ≤ (d : ℤ) + 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h1 h3
    linarith
  have h5 : (2 * (d : ℤ) + x - 1) * ((d : ℤ) + 2) -
      2 * (((d : ℤ) - 1) * ((d : ℤ) + 1) + x) = 3 * (d : ℤ) + x * d := by ring
  have h6 : (0 : ℤ) < 3 * (d : ℤ) + x * d := by nlinarith
  linarith

/-- **Counting lemma** (report A.2(3)): if `G` is connected with `tree(G) ≤ κ(G) + 2`,
then no independent set `J` satisfies `|N(J)| + 2 ≤ |J|`. -/
private lemma false_of_indep_card (G : SimpleGraph α) [Nontrivial α] (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α))
    (hcard : (setNeighbor G J).card + 2 ≤ J.card) : False := by
  classical
  let d : ℕ := vertexConnectivity G
  let H : Finset α := (setNeighbor G J).filter (fun v => (link G J v).card = d + 1)
  let x : ℕ := (∑ j ∈ J, G.degree j) - J.card * d
  let f : α → ℕ := fun j => (H.filter (fun v => G.Adj v j)).card
  have hdpos : 1 ≤ d := Nat.succ_le_of_lt (vertexConnectivity_pos_of_connected hconn)
  have hAnJ : ∀ v ∈ setNeighbor G J, v ∉ J := fun v hv =>
    Finset.mem_compl.mp (setNeighbor_subset_compl hJ hv)
  have hHsub : H ⊆ setNeighbor G J := Finset.filter_subset _ _
  have hHfull : ∀ v ∈ H, (link G J v).card = d + 1 := by
    intro v hv
    have hv' : v ∈ (setNeighbor G J).filter (fun v => (link G J v).card = d + 1) := hv
    exact (Finset.mem_filter.mp hv').2
  have hAle : ∀ v ∈ setNeighbor G J, (link G J v).card ≤ d + 1 :=
    fun v hv => link_card_le_kappa_add_one G htree hJ (hAnJ v hv)
  have hdeg : ∀ j ∈ J, d ≤ G.degree j := fun j _ => vertexConnectivity_le_degree hconn j
  have hsumdeg : J.card * d ≤ ∑ j ∈ J, G.degree j := by
    have h : ∑ j ∈ J, d ≤ ∑ j ∈ J, G.degree j := Finset.sum_le_sum hdeg
    rwa [Finset.sum_const, smul_eq_mul] at h
  have hxeq : J.card * d + x = ∑ j ∈ J, G.degree j := Nat.add_sub_of_le hsumdeg
  have hsumA : ∑ v ∈ setNeighbor G J, (link G J v).card = ∑ j ∈ J, G.degree j :=
    sum_link_eq_sum_degree G J
  have hsplit : ∑ v ∈ setNeighbor G J, (link G J v).card =
      ∑ v ∈ H, (link G J v).card + ∑ v ∈ setNeighbor G J \ H, (link G J v).card := by
    have h := Finset.sum_sdiff hHsub (f := fun v => (link G J v).card)
    omega
  have hHsum : ∑ v ∈ H, (link G J v).card = H.card * (d + 1) := by
    calc ∑ v ∈ H, (link G J v).card = ∑ _v ∈ H, (d + 1) := Finset.sum_congr rfl hHfull
      _ = H.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hAHle : ∑ v ∈ setNeighbor G J \ H, (link G J v).card ≤
      ((setNeighbor G J).card - H.card) * d := by
    have h1 : ∑ v ∈ setNeighbor G J \ H, (link G J v).card ≤
        ∑ _v ∈ setNeighbor G J \ H, d := by
      apply Finset.sum_le_sum
      intro v hv
      have hvA : v ∈ setNeighbor G J := (Finset.mem_sdiff.mp hv).1
      have hvH : v ∉ H := (Finset.mem_sdiff.mp hv).2
      have hle := hAle v hvA
      by_contra hcon
      have heq : (link G J v).card = d + 1 := by omega
      exact hvH (Finset.mem_filter.mpr ⟨hvA, heq⟩)
    rwa [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hHsub] at h1
  have hedge : J.card * d + x ≤ (setNeighbor G J).card * d + H.card := by
    have h := hsumA
    rw [← hxeq, hsplit, hHsum] at h
    have h2 := hAHle
    have h3 : H.card * (d + 1) + ((setNeighbor G J).card - H.card) * d =
        (setNeighbor G J).card * d + H.card := by
      have hA' : (setNeighbor G J).card - H.card + H.card = (setNeighbor G J).card :=
        Nat.sub_add_cancel (Finset.card_le_card hHsub)
      have h4 : ((setNeighbor G J).card - H.card) * d + H.card * d =
          (setNeighbor G J).card * d := by
        rw [← Nat.add_mul, hA']
      rw [Nat.mul_succ]
      omega
    omega
  have hJA : (setNeighbor G J).card ≤ J.card := by omega
  have hHineq : (J.card - (setNeighbor G J).card) * d + x ≤ H.card := by
    have hid : J.card * d =
        (J.card - (setNeighbor G J).card) * d + (setNeighbor G J).card * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hJA]
    omega
  have hHpos : 0 < H.card := by
    have h2 : 2 ≤ J.card - (setNeighbor G J).card := by omega
    have h3 : 2 ≤ (J.card - (setNeighbor G J).card) * d := by
      have h4 := Nat.mul_le_mul h2 hdpos
      simpa using h4
    omega
  -- the triple count
  have hlast : ∀ u v : α, (link G J u ∩ link G J v).card =
      ∑ j ∈ J, (if G.Adj u j ∧ G.Adj v j then 1 else 0) := by
    intro u v
    have hset : link G J u ∩ link G J v = J.filter (fun j => G.Adj u j ∧ G.Adj v j) := by
      ext j
      simp only [Finset.mem_inter, mem_link, Finset.mem_filter]
      tauto
    rw [hset, Finset.card_filter]
  have htriple : ∑ j ∈ J, f j * (f j - 1) =
      ∑ u ∈ H, ∑ v ∈ H.erase u, (link G J u ∩ link G J v).card := by
    calc ∑ j ∈ J, f j * (f j - 1)
        = ∑ j ∈ J, ∑ u ∈ H, ∑ v ∈ H.erase u,
            (if G.Adj u j ∧ G.Adj v j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          exact card_filter_mul_card_filter_sub_one G H j
      _ = ∑ u ∈ H, ∑ j ∈ J, ∑ v ∈ H.erase u,
            (if G.Adj u j ∧ G.Adj v j then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ H, ∑ v ∈ H.erase u, ∑ j ∈ J,
            (if G.Adj u j ∧ G.Adj v j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
      _ = ∑ u ∈ H, ∑ v ∈ H.erase u, (link G J u ∩ link G J v).card := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          exact (hlast u v).symm
  -- lower bound
  have hpair : ∀ u ∈ H, ∀ v ∈ H.erase u,
      d + 2 ≤ 2 * (link G J u ∩ link G J v).card := by
    intro u hu v hv
    have hvH : v ∈ H := Finset.mem_of_mem_erase hv
    exact two_mul_card_inter_ge G hconn htree hJ (hAnJ u (hHsub hu)) (hAnJ v (hHsub hvH))
      (hHfull u hu) (hHfull v hvH)
  have hlow : H.card * (H.card - 1) * (d + 2) ≤
      2 * ∑ u ∈ H, ∑ v ∈ H.erase u, (link G J u ∩ link G J v).card := by
    have h1 : ∑ u ∈ H, ∑ v ∈ H.erase u, (d + 2) ≤
        ∑ u ∈ H, ∑ v ∈ H.erase u, 2 * (link G J u ∩ link G J v).card :=
      Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hpair u hu v hv))
    have h2 : ∑ u ∈ H, ∑ v ∈ H.erase u, (d + 2) = H.card * (H.card - 1) * (d + 2) := by
      have hinner : ∀ u ∈ H, ∑ v ∈ H.erase u, (d + 2) = (H.card - 1) * (d + 2) := by
        intro u hu
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu]
      calc ∑ u ∈ H, ∑ v ∈ H.erase u, (d + 2) = ∑ u ∈ H, (H.card - 1) * (d + 2) :=
            Finset.sum_congr rfl hinner
        _ = H.card * ((H.card - 1) * (d + 2)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = H.card * (H.card - 1) * (d + 2) := by ring
    have h3 : ∑ u ∈ H, ∑ v ∈ H.erase u, 2 * (link G J u ∩ link G J v).card =
        2 * ∑ u ∈ H, ∑ v ∈ H.erase u, (link G J u ∩ link G J v).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    omega
  -- upper bound
  have hfH : ∀ j, f j ≤ H.card := fun j => Finset.card_le_card (Finset.filter_subset _ _)
  have hfdeg : ∀ j ∈ J, f j ≤ G.degree j := by
    intro j _
    have hsub : H.filter (fun v => G.Adj v j) ⊆ G.neighborFinset j := by
      intro v hv
      rw [G.mem_neighborFinset]
      exact ((Finset.mem_filter.mp hv).2).symm
    calc (H.filter (fun v => G.Adj v j)).card ≤ (G.neighborFinset j).card :=
          Finset.card_le_card hsub
      _ = G.degree j := G.card_neighborFinset_eq_degree j
  have hpoint : ∀ j ∈ J, f j * (f j - 1) ≤
      (d - 1) * f j + H.card * (G.degree j - d) := by
    intro j hj
    rcases Nat.lt_or_ge d (f j) with hlt | hle
    · have h1 : f j * (f j - 1) = f j * (f j - d) + f j * (d - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have h2 : f j * (f j - d) ≤ H.card * (G.degree j - d) :=
        Nat.mul_le_mul (hfH j) (Nat.sub_le_sub_right (hfdeg j hj) d)
      have h3 : f j * (d - 1) = (d - 1) * f j := Nat.mul_comm _ _
      omega
    · have h1 : f j * (f j - 1) ≤ (d - 1) * f j := by
        rcases Nat.eq_zero_or_pos (f j) with h0 | hpos
        · rw [h0]
          simp
        · have hle' : f j - 1 ≤ d - 1 := Nat.sub_le_sub_right hle 1
          calc f j * (f j - 1) ≤ f j * (d - 1) := Nat.mul_le_mul_left _ hle'
            _ = (d - 1) * f j := Nat.mul_comm _ _
      omega
  have hfsum : ∑ j ∈ J, f j = H.card * (d + 1) := by
    have h1 : ∑ j ∈ J, f j = ∑ j ∈ J, ∑ v ∈ H, (if G.Adj v j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      have hfj : f j = (H.filter (fun v => G.Adj v j)).card := rfl
      rw [hfj, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    calc ∑ v ∈ H, ∑ j ∈ J, (if G.Adj v j then 1 else 0)
        = ∑ v ∈ H, (link G J v).card := by
          apply Finset.sum_congr rfl
          intro v _
          rw [← Finset.card_filter]
          rfl
      _ = H.card * (d + 1) := by
          calc ∑ v ∈ H, (link G J v).card = ∑ _v ∈ H, (d + 1) := Finset.sum_congr rfl hHfull
            _ = H.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hxsum : ∑ j ∈ J, (G.degree j - d) = x := by
    have h := Finset.sum_tsub_distrib (s := J) (f := fun j => G.degree j)
      (g := fun _ => d) hdeg
    rw [Finset.sum_const, smul_eq_mul] at h
    exact h
  have hupper : ∑ j ∈ J, f j * (f j - 1) ≤ H.card * ((d - 1) * (d + 1) + x) := by
    have h1 : ∑ j ∈ J, f j * (f j - 1) ≤
        ∑ j ∈ J, ((d - 1) * f j + H.card * (G.degree j - d)) := Finset.sum_le_sum hpoint
    have h2 : ∑ j ∈ J, ((d - 1) * f j + H.card * (G.degree j - d)) =
        (d - 1) * (H.card * (d + 1)) + H.card * x := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.mul_sum, hfsum]
      · rw [← Finset.mul_sum, hxsum]
    have h3 : (d - 1) * (H.card * (d + 1)) + H.card * x =
        H.card * ((d - 1) * (d + 1) + x) := by ring
    omega
  -- combine
  have hcomb : H.card * (H.card - 1) * (d + 2) ≤
      H.card * (2 * ((d - 1) * (d + 1) + x)) := by
    have h1 : 2 * ∑ u ∈ H, ∑ v ∈ H.erase u, (link G J u ∩ link G J v).card =
        2 * ∑ j ∈ J, f j * (f j - 1) := by rw [htriple]
    have h2 : 2 * ∑ j ∈ J, f j * (f j - 1) ≤
        2 * (H.card * ((d - 1) * (d + 1) + x)) := Nat.mul_le_mul_left 2 hupper
    have h3 : 2 * (H.card * ((d - 1) * (d + 1) + x)) =
        H.card * (2 * ((d - 1) * (d + 1) + x)) := by ring
    omega
  have hcancel : (H.card - 1) * (d + 2) ≤ 2 * ((d - 1) * (d + 1) + x) := by
    have h : H.card * ((H.card - 1) * (d + 2)) ≤
        H.card * (2 * ((d - 1) * (d + 1) + x)) := by
      rw [← mul_assoc]
      exact hcomb
    exact Nat.le_of_mul_le_mul_left h hHpos
  exact counting_contradiction d x H.card (setNeighbor G J).card J.card hdpos hcard hHineq hcancel

/-- **Main Lemma** (W10-BigSep report, Appendix A): if `G` is connected and
`tree(G) ≤ κ(G) + 2`, then every independent set `J` satisfies `|J| ≤ |N(J)| + 1`. -/
theorem card_le_setNeighbor_card_add_one_of_tree_le_kappa_add_two (G : SimpleGraph α)
    [Nontrivial α] (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    {J : Finset α} (hJ : G.IsIndepSet (J : Set α)) :
    J.card ≤ (setNeighbor G J).card + 1 := by
  by_contra h
  have h' : (setNeighbor G J).card + 2 ≤ J.card := by
    have := Nat.not_le.mp h
    omega
  exact false_of_indep_card G hconn htree hJ h'

/-- **Corollary 3** of the Main Lemma: `α(G) ≤ (n+1)/2` in doubled form. -/
theorem indepNum_le_half_card_add_one (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    2 * G.indepNum ≤ Fintype.card α + 1 := by
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := G)
  have hsind : G.IsIndepSet (s : Set α) := hs.isIndepSet
  have hscard : s.card = G.indepNum := hs.card_eq
  have hmain := card_le_setNeighbor_card_add_one_of_tree_le_kappa_add_two G hconn htree hsind
  have hsub : setNeighbor G s ⊆ sᶜ := setNeighbor_subset_compl hsind
  have hle : (setNeighbor G s).card ≤ Fintype.card α - s.card := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_compl] at h
  have hcardα : s.card ≤ Fintype.card α := Finset.card_le_univ s
  omega

/-! ## The component bound: the `|A| ≤ 2κ` case -/

/-- The `|A| ≤ 2κ` case of the component bound `c(G - A) ≤ |A| + 1`
(contrapositive of the W9-Sk wall theorem `conjecture199_of_non_tough_sep_le_two_kappa`).
The remaining case `|A| ≥ 2κ + 1` is the W10 big-separator case and is not proved here. -/
theorem card_subComp_le_card_add_one_of_card_le_two_mul_kappa (G : SimpleGraph α)
    [Nontrivial α] (hconn : G.Connected)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2)
    (A : Finset α) (hA : A.card ≤ 2 * vertexConnectivity G) :
    Fintype.card (SubComp G A) ≤ A.card + 1 := by
  by_contra h
  have hbad : A.card + 2 ≤ Fintype.card (SubComp G A) := by omega
  have hbadN : A.card + 2 ≤ Nat.card (SubComp G A) := by
    rwa [Fintype.card_eq_nat_card] at hbad
  have hbad' : A.card + 2 ≤ @Fintype.card (SubComp G A) SetLike.instFintype := by
    rw [Fintype.card_eq_nat_card]
    exact hbadN
  have hbig := conjecture199_of_non_tough_sep_le_two_kappa G hconn A hA hbad'
  omega
end ProofGen.Conjecture199
