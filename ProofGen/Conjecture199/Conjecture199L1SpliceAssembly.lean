import ProofGen.Conjecture199.Conjecture199L1Splice
import ProofGen.Conjecture199.Conjecture199L1Descent

open List

namespace ProofGen.Conjecture199.L1

variable {α : Type*}

/-! ## Bookkeeping for heads and lasts of concatenations -/

lemma head_append_left' {U V : List α} (hU : U ≠ []) :
    ∀ h : (U ++ V) ≠ [], (U ++ V).head h = U.head hU := by
  intro h
  cases U with
  | nil => exact absurd rfl hU
  | cons u t => rfl

lemma getLast_append_right {U V : List α} (_hU : U ≠ []) (hV : V ≠ []) :
    ∀ h : (U ++ V) ≠ [], (U ++ V).getLast h = V.getLast hV := by
  intro h
  rw [getLast_proof_irrel (U ++ V) h (List.append_ne_nil_of_right_ne_nil U hV)]
  exact List.getLast_append_of_right_ne_nil U V hV

namespace Block

lemma head_flatten {Bs : List (Block α)} (h : Bs ≠ []) :
    (flatten Bs).head (flatten_ne_nil h) = (Bs.head h).head := by
  cases Bs with
  | nil => exact absurd rfl h
  | cons B rest => exact head_append_left' B.ne _

lemma getLast_flatten {Bs : List (Block α)} (h : Bs ≠ []) :
    (flatten Bs).getLast (flatten_ne_nil h) = (Bs.getLast h).last := by
  induction Bs with
  | nil => exact absurd rfl h
  | cons B rest ih =>
    cases rest with
    | nil => simp [flatten, Block.last]
    | cons C rest' =>
      have hRne : C :: rest' ≠ [] := List.cons_ne_nil C rest'
      have h1 : (B.l ++ flatten (C :: rest')).getLast (flatten_ne_nil h) =
          (flatten (C :: rest')).getLast (flatten_ne_nil hRne) := by
        rw [getLast_proof_irrel (B.l ++ flatten (C :: rest')) (flatten_ne_nil h)
          (List.append_ne_nil_of_right_ne_nil B.l (flatten_ne_nil hRne))]
        exact List.getLast_append_of_right_ne_nil B.l (flatten (C :: rest')) (flatten_ne_nil hRne)
      exact h1.trans ((ih hRne).trans (by rw [List.getLast_cons hRne]))

/-- Different blocks of a nodup flatten have disjoint vertex sets. -/
lemma ne_of_mem_flatten {Bs : List (Block α)} (hnd : (flatten Bs).Nodup)
    {D E : Block α} (hD : D ∈ Bs) (hE : E ∈ Bs) (hDE : D ≠ E)
    {a b : α} (ha : a ∈ D.l) (hb : b ∈ E.l) : a ≠ b := by
  induction Bs with
  | nil => exact absurd hD (by simp)
  | cons F rest ih =>
    rw [flatten_cons] at hnd
    obtain ⟨-, hrest, hdisj⟩ := List.nodup_append.mp hnd
    rcases List.mem_cons.mp hD with rfl | hD'
    · rcases List.mem_cons.mp hE with rfl | hE'
      · exact (hDE rfl).elim
      · exact hdisj a ha b (mem_flatten.mpr ⟨E, hE', hb⟩)
    · rcases List.mem_cons.mp hE with rfl | hE'
      · exact fun hab => hdisj b hb a (mem_flatten.mpr ⟨D, hD', ha⟩) hab.symm
      · exact ih hrest hD' hE'

/-- Consecutive blocks of a nodup flatten are distinct. -/
lemma ne_of_nodup_cons {B C : Block α} {rest : List (Block α)}
    (hnd : (flatten (B :: C :: rest)).Nodup) : B ≠ C := by
  intro hEq
  rw [flatten_cons] at hnd
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil B.l B.ne
  exact hdisj a ha a (mem_flatten.mpr ⟨C, by simp, hEq ▸ ha⟩) rfl

end Block

/-! ## `ListAdj` as a pointwise condition on consecutive pairs -/

lemma listAdj_iff_forall_consPairs {R : α → α → Prop} {L : List α} :
    ListAdj R L ↔ ∀ p ∈ consPairs L, R p.1 p.2 := by
  induction L with
  | nil => simp [consPairs, ListAdj]
  | cons a t ih =>
    cases t with
    | nil => simp [consPairs, ListAdj]
    | cons b t =>
      constructor
      · intro h p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact h.1
        · exact ih.mp h.2 p hp'
      · intro h
        exact ⟨h (a, b) (by simp [consPairs]),
          ih.mpr (fun p hp => h p (by simp [consPairs, hp]))⟩

/-- Prepending a vertex adjacent to the head of a `ListAdj` path. -/
lemma ListAdj.cons_of_head {R : α → α → Prop} {a : α} {L : List α} (hL : L ≠ [])
    (h : R a (L.head hL)) (ht : ListAdj R L) : ListAdj R (a :: L) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b t => exact ⟨h, ht⟩

/-! ## Orientations of a block -/

namespace Block

/-- The block oriented so that it *ends* at the chosen end. -/
def orientToBlock (B : Block α) (e : SegEnd) : Block α :=
  ⟨B.orientTo e, B.orientTo_ne e⟩

/-- The block oriented so that it *starts* at the chosen end. -/
def orientFromBlock (B : Block α) (e : SegEnd) : Block α :=
  ⟨B.orientFrom e, B.orientFrom_ne e⟩

lemma ends_orientToBlock {B : Block α} {e : SegEnd} {Nx : α → Prop}
    (hh : Nx B.head) (hl : Nx B.last) :
    Nx (B.orientToBlock e).head ∧ Nx (B.orientToBlock e).last := by
  constructor
  · have hhead : (B.orientToBlock e).head = B.head ∨ (B.orientToBlock e).head = B.last := by
      rcases B.head_orientTo e with h | h
      · left; exact h
      · right; exact h
    rcases hhead with h | h
    · exact h ▸ hh
    · exact h ▸ hl
  · rw [show (B.orientToBlock e).last = B.pick e from B.last_orientTo e]
    cases e
    · simpa [Block.pick] using hh
    · simpa [Block.pick] using hl

lemma ends_orientFromBlock {B : Block α} {e : SegEnd} {Nx : α → Prop}
    (hh : Nx B.head) (hl : Nx B.last) :
    Nx (B.orientFromBlock e).head ∧ Nx (B.orientFromBlock e).last := by
  constructor
  · rw [show (B.orientFromBlock e).head = B.pick e from B.head_orientFrom e]
    cases e
    · simpa [Block.pick] using hh
    · simpa [Block.pick] using hl
  · have hlast : (B.orientFromBlock e).last = B.head ∨ (B.orientFromBlock e).last = B.last := by
      rcases B.getLast_orientFrom e with h | h
      · left; exact h
      · right; exact h
    rcases hlast with h | h
    · exact h ▸ hh
    · exact h ▸ hl

end Block

/-- Orienting a `ListAdj` path to end at an end is still a `ListAdj` path. -/
lemma ListAdj.orientTo {R : α → α → Prop} [DecidableRel R]
    (hsym : ∀ a b, R a b → R b a) {B : Block α}
    (h : ListAdj R B.l) (e : SegEnd) : ListAdj R (B.orientTo e) := by
  cases e
  · exact ListAdj.reverse (P := R) h hsym
  · exact h

/-- Orienting a `ListAdj` path to start at an end is still a `ListAdj` path. -/
lemma ListAdj.orientFrom {R : α → α → Prop} [DecidableRel R]
    (hsym : ∀ a b, R a b → R b a) {B : Block α}
    (h : ListAdj R B.l) (e : SegEnd) : ListAdj R (B.orientFrom e) := by
  rw [Block.orientFrom_eq_reverse_orientTo]
  exact ListAdj.reverse (P := R) (ListAdj.orientTo hsym h e) hsym

/-! ## The re-spliced list -/

/-- The blocks of the re-spliced cycle: the two joined segments first (oriented so that
they are traversed completely, ending at `eB` resp. starting at `eC`), then all
remaining segments. -/
def spliceBlocks (B C : Block α) (eB eC : SegEnd) (Ds : List (Block α)) : List (Block α) :=
  B.orientToBlock eB :: C.orientFromBlock eC :: Ds

/-- The re-spliced cyclic list: start at `x`, traverse the joined segments and the
remaining ones, and return to `x`. -/
def spliceList (x : α) (B C : Block α) (eB eC : SegEnd) (Ds : List (Block α)) : List α :=
  x :: Block.flatten (spliceBlocks B C eB eC Ds)

lemma spliceBlocks_eq (B C : Block α) (eB eC : SegEnd) (Ds : List (Block α)) :
    spliceBlocks B C eB eC Ds = B.orientToBlock eB :: C.orientFromBlock eC :: Ds := rfl

lemma spliceList_eq (x : α) (B C : Block α) (eB eC : SegEnd) (Ds : List (Block α)) :
    spliceList x B C eB eC Ds = x :: Block.flatten (spliceBlocks B C eB eC Ds) := rfl

/-- Flattening the re-spliced blocks is a permutation of the original vertices. -/
lemma flatten_spliceBlocks_perm {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)} (hperm : Bs.Perm (B :: C :: Ds)) :
    Block.flatten (spliceBlocks B C eB eC Ds) ~ Block.flatten Bs := by
  have h1 : Block.flatten (spliceBlocks B C eB eC Ds) ~ Block.flatten (B :: C :: Ds) :=
    List.Perm.append (Block.orientTo_perm B eB)
      (List.Perm.append (Block.orientFrom_perm C eC) (List.Perm.refl _))
  exact h1.trans (Block.perm_flatten hperm).symm

/-! ## A chain of blocks with joins only constrained at the ends -/

lemma chainPairs_adj_ends {P K : α → α → Prop} [DecidableRel P] {Bs : List (Block α)}
    (hnd : (Block.flatten Bs).Nodup)
    (hK : ∀ C ∈ Bs, ∀ D ∈ Bs, C ≠ D → K C.last D.head)
    (hseg : ∀ C ∈ Bs, ListAdj P C.l) :
    ∀ p ∈ chainPairs Bs, P p.1 p.2 ∨ K p.1 p.2 := by
  induction Bs with
  | nil => intro p hp; exact absurd hp (by simp [chainPairs])
  | cons B rest ih =>
    cases rest with
    | nil =>
      intro p hp
      rw [chainPairs] at hp
      exact Or.inl (ListAdj.forall_mem_consPairs P (hseg B (by simp)) p hp)
    | cons C rest' =>
      have hnd' := hnd
      rw [Block.flatten_cons] at hnd'
      obtain ⟨-, hrestnod, -⟩ := List.nodup_append.mp hnd'
      have hBC : B ≠ C := Block.ne_of_nodup_cons hnd
      have hsegrest : ∀ D ∈ C :: rest', ListAdj P D.l := fun D hD => hseg D (by simp [hD])
      have hKrest : ∀ D ∈ C :: rest', ∀ E ∈ C :: rest', D ≠ E → K D.last E.head :=
        fun D hD E hE hDE => hK D (by simp [hD]) E (by simp [hE]) hDE
      have hIH := ih hrestnod hKrest hsegrest
      intro p hp
      rw [chainPairs] at hp
      rcases List.mem_append.mp hp with hp' | hp'
      · rcases List.mem_append.mp hp' with hp'' | hp''
        · exact Or.inl (ListAdj.forall_mem_consPairs P (hseg B (by simp)) p hp'')
        · rw [List.mem_singleton] at hp''
          rw [hp'']
          exact Or.inr (hK B (by simp) C (by simp) hBC)
      · exact hIH p hp'

/-! ## The re-spliced cycle is a Hamiltonian cycle -/

section Assembly

variable {G : SimpleGraph α} {x : α} [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

lemma ends_spliceBlocks {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last) :
    ∀ D ∈ spliceBlocks B C eB eC Ds, G.Adj x D.head ∧ G.Adj x D.last := by
  intro D hD
  have hB : B ∈ Bs := hperm.mem_iff.mpr (by simp)
  have hC : C ∈ Bs := hperm.mem_iff.mpr (by simp)
  rw [spliceBlocks_eq] at hD
  rcases List.mem_cons.mp hD with hD | hD
  · subst hD
    exact Block.ends_orientToBlock (hends B hB).1 (hends B hB).2
  · rcases List.mem_cons.mp hD with hD | hD
    · subst hD
      exact Block.ends_orientFromBlock (hends C hC).1 (hends C hC).2
    · exact hends D (hperm.mem_iff.mpr (by simp [hD]))

lemma seg_spliceBlocks {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l) :
    ∀ D ∈ spliceBlocks B C eB eC Ds, ListAdj G.Adj D.l := by
  intro D hD
  have hB : B ∈ Bs := hperm.mem_iff.mpr (by simp)
  have hC : C ∈ Bs := hperm.mem_iff.mpr (by simp)
  rw [spliceBlocks_eq] at hD
  rcases List.mem_cons.mp hD with hD | hD
  · subst hD
    exact ListAdj.orientTo (fun _ _ h => h.symm) (hseg B hB) eB
  · rcases List.mem_cons.mp hD with hD | hD
    · subst hD
      exact ListAdj.orientFrom (fun _ _ h => h.symm) (hseg C hC) eC
    · exact hseg D (hperm.mem_iff.mpr (by simp [hD]))

lemma spliceList_nodup {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hx : x ∉ Block.flatten Bs) :
    (spliceList x B C eB eC Ds).Nodup := by
  have hAperm := flatten_spliceBlocks_perm (eB := eB) (eC := eC) hperm
  have hAnodup : (Block.flatten (spliceBlocks B C eB eC Ds)).Nodup := hAperm.nodup_iff.mpr hnd
  have hxA : x ∉ Block.flatten (spliceBlocks B C eB eC Ds) :=
    fun h => hx (hAperm.mem_iff.mp h)
  rw [spliceList_eq]
  exact List.nodup_cons.mpr ⟨hxA, hAnodup⟩

lemma spliceList_toFinset {Bs : List (Block α)} {B C : Block α}
    {eB eC : SegEnd} {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hspan : (x :: Block.flatten Bs).toFinset = Finset.univ) :
    (spliceList x B C eB eC Ds).toFinset = Finset.univ := by
  have hAperm := flatten_spliceBlocks_perm (eB := eB) (eC := eC) hperm
  have hLperm : (x :: Block.flatten (spliceBlocks B C eB eC Ds)) ~
      (x :: Block.flatten Bs) := hAperm.cons x
  rw [spliceList_eq, ← hspan]
  ext a
  simp only [List.mem_toFinset]
  exact hLperm.mem_iff

lemma spliceList_cycAdj {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last) :
    CycAdj (localCompletion G x) (spliceList x B C eB eC Ds) := by
  have hne : spliceBlocks B C eB eC Ds ≠ [] := by simp [spliceBlocks]
  have hAne : Block.flatten (spliceBlocks B C eB eC Ds) ≠ [] := Block.flatten_ne_nil hne
  have hnd' : (Block.flatten (spliceBlocks B C eB eC Ds)).Nodup :=
    (flatten_spliceBlocks_perm (eB := eB) (eC := eC) hperm).nodup_iff.mpr hnd
  have hends' := ends_spliceBlocks (eB := eB) (eC := eC) hperm hends
  have hseg' := seg_spliceBlocks (G := G) (eB := eB) (eC := eC) hperm hseg
  have hhead : (Block.flatten (spliceBlocks B C eB eC Ds)).head hAne =
      (B.orientToBlock eB).head := by
    rw [Block.head_flatten hne]
    simp [spliceBlocks]
  constructor
  · rw [spliceList_eq]
    apply ListAdj.cons_of_head hAne
    · rw [hhead]
      exact le_localCompletion G x (hends' _ (by simp [spliceBlocks])).1
    · rw [listAdj_iff_forall_consPairs]
      intro p hp
      rw [consPairs_flatten hne] at hp
      have hK : ∀ D ∈ spliceBlocks B C eB eC Ds, ∀ E ∈ spliceBlocks B C eB eC Ds,
          D ≠ E → (localCompletion G x).Adj D.last E.head := by
        intro D hD E hE hDE
        have hD' := hends' D hD
        have hE' := hends' E hE
        exact adj_localCompletion_of_neighbor
          (Block.ne_of_mem_flatten hnd' hD hE hDE (List.getLast_mem D.ne) (List.head_mem E.ne))
          hD'.2 hE'.1
      rcases chainPairs_adj_ends hnd' hK hseg' p hp with h | h
      · exact le_localCompletion G x h
      · exact h
  · intro h
    have h1 : (spliceList x B C eB eC Ds).getLast h =
        (Block.flatten (spliceBlocks B C eB eC Ds)).getLast hAne := List.getLast_cons hAne
    have h2 : (spliceList x B C eB eC Ds).head h = x := rfl
    rw [h1, h2]
    rw [Block.getLast_flatten hne]
    have hD : (spliceBlocks B C eB eC Ds).getLast hne ∈ spliceBlocks B C eB eC Ds :=
      List.getLast_mem hne
    exact le_localCompletion G x (hends' _ hD).2.symm

/-! ## Counting the non-`G` edges -/

/-- Indicator of a pair that is not an edge of `G`. -/
def badPair (G : SimpleGraph α) [DecidableRel G.Adj] : α × α → Bool :=
  fun p => !decide (G.Adj p.1 p.2)

lemma badPair_mk (G : SimpleGraph α) [DecidableRel G.Adj] {a b : α} (h : G.Adj a b) :
    badPair G (a, b) = false := by
  simp [badPair, h]

lemma countNotP_eq (L : List α) :
    countNotP G.Adj L = (cycPairs L).countP (badPair G) := rfl

lemma countNotP_spliceList {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last)
    (hjoin : G.Adj (B.pick eB) (C.pick eC)) :
    countNotP G.Adj (spliceList x B C eB eC Ds) ≤ Bs.length - 2 := by
  have hne : spliceBlocks B C eB eC Ds ≠ [] := by simp [spliceBlocks]
  have hAne : Block.flatten (spliceBlocks B C eB eC Ds) ≠ [] := Block.flatten_ne_nil hne
  have hends' := ends_spliceBlocks (eB := eB) (eC := eC) hperm hends
  have hseg' := seg_spliceBlocks (G := G) (eB := eB) (eC := eC) hperm hseg
  have hlenBs : Bs.length = Ds.length + 2 := by
    have h := hperm.length_eq
    simp at h
    omega
  have hhead : G.Adj x ((Block.flatten (spliceBlocks B C eB eC Ds)).head hAne) := by
    rw [Block.head_flatten hne]
    exact (hends' _ (by simp [spliceBlocks])).1
  have hlast : G.Adj x ((Block.flatten (spliceBlocks B C eB eC Ds)).getLast hAne) := by
    rw [Block.getLast_flatten hne]
    exact (hends' _ (List.getLast_mem hne)).2
  have hchain : (consPairs (Block.flatten (spliceBlocks B C eB eC Ds))).countP (badPair G)
      ≤ Ds.length := by
    rw [consPairs_flatten hne, spliceBlocks_eq]
    have hdecomp : chainPairs (B.orientToBlock eB :: C.orientFromBlock eC :: Ds) =
        consPairs (B.orientToBlock eB).l ++
          [((B.orientToBlock eB).last, (C.orientFromBlock eC).head)] ++
            chainPairs (C.orientFromBlock eC :: Ds) := rfl
    rw [hdecomp, List.countP_append, List.countP_append]
    have hB'seg : ListAdj G.Adj (B.orientToBlock eB).l := hseg' _ (by simp [spliceBlocks])
    have hC'seg : ListAdj G.Adj (C.orientFromBlock eC).l := hseg' _ (by simp [spliceBlocks])
    have h0' : (consPairs (B.orientToBlock eB).l).countP (badPair G) = 0 :=
      ListAdj.countP_consPairs (P := G.Adj) hB'seg
    have hjoin' : G.Adj (B.orientToBlock eB).last (C.orientFromBlock eC).head := by
      rw [show (B.orientToBlock eB).last = B.pick eB from B.last_orientTo eB,
        show (C.orientFromBlock eC).head = C.pick eC from C.head_orientFrom eC]
      exact hjoin
    have hsingle : ([((B.orientToBlock eB).last, (C.orientFromBlock eC).head)] :
        List (α × α)).countP (badPair G) = 0 := by
      rw [List.countP_cons, badPair_mk G hjoin']
      rfl
    have hDs : ∀ D ∈ C.orientFromBlock eC :: Ds, ListAdj G.Adj D.l := by
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hC'seg
      · exact hseg' D (by simp [spliceBlocks, hD])
    have hrest : (chainPairs (C.orientFromBlock eC :: Ds)).countP (badPair G) ≤
        (C.orientFromBlock eC :: Ds).length - 1 :=
      chainPairs_notP_le (P := G.Adj) (List.cons_ne_nil _ _) hDs
    have hlen : (C.orientFromBlock eC :: Ds).length = Ds.length + 1 := rfl
    omega
  have hsingleLast :
      ([((Block.flatten (spliceBlocks B C eB eC Ds)).getLast hAne, x)] :
        List (α × α)).countP (badPair G) = 0 := by
    rw [List.countP_cons, badPair_mk G hlast.symm]
    rfl
  rw [countNotP_eq, spliceList_eq, cycPairs_cons x hAne, List.countP_cons,
    badPair_mk G hhead, List.countP_append, hsingleLast]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  omega

/-! ## The splice assembly lemma -/

/-- **Splice assembly.** Let `x :: flatten Bs` be a Hamiltonian cyclic list of
`G' = localCompletion G x` decomposed into segments `Bs` that are `G`-paths with both
ends adjacent to `x`, and let `B, C` be two distinct segments joined by a black edge
between the ends `eB, eC`. Then the re-spliced cyclic list (start at `x`, traverse `B`
ending at `eB`, jump to `C` at `eC`, traverse `C`, chain all remaining segments through
the clique `N_{G'}(x)`, and return to `x`) is a Hamiltonian cycle of `G'` with at most
`|Bs| - 2` non-`G` edges. -/
theorem splice_assembly {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd}
    {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hx : x ∉ Block.flatten Bs)
    (hspan : (x :: Block.flatten Bs).toFinset = Finset.univ)
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last)
    (hjoin : G.Adj (B.pick eB) (C.pick eC)) :
    IsHamCycle (localCompletion G x) (spliceList x B C eB eC Ds) ∧
      countNotP G.Adj (spliceList x B C eB eC Ds) ≤ Bs.length - 2 :=
  ⟨⟨spliceList_nodup hperm hnd hx, spliceList_toFinset hperm hspan,
    spliceList_cycAdj hperm hnd hseg hends⟩,
    countNotP_spliceList hperm hseg hends hjoin⟩

end Assembly

end ProofGen.Conjecture199.L1
