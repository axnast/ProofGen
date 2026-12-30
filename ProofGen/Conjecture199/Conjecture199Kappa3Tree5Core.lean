import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound

/-!
# WOWII Conjecture 199 — A.2: `κ = 3, tree(G) ≤ 5` Core Forbidden Trees (Module #279)

Pure, zero-`sorry`, zero-custom-axiom structural lemmas for ANY graph `G` with
`TreeLe G 5`:

1. **`p6_is_induced_tree`**: an induced `P₆` (`v0 — v1 — v2 — v3 — v4 — v5`) is a
   `6`-vertex induced tree.
2. **`no_induced_p6_of_tree_le_5`**: `TreeLe G 5` implies `G` is **`P₆`-free**!
3. **`indep_nbrs_le_four_of_tree_le_5`**: `TreeLe G 5` implies `G` is
   **`K_{1,5}`-free** (no vertex has `5` pairwise non-adjacent neighbors).
4. **`double_star_priv_le_three_of_tree_le_5`**: for any edge `a ~ b` and disjoint
   private independent sets `A, B` (no cross edges, `a` hits `A` only, `b` hits
   `B` only), **`A.card + B.card ≤ 3`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5Core

open SimpleGraph ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An induced `P₆` (`v0 — v1 — v2 — v3 — v4 — v5`) is a 6-vertex induced tree. -/
theorem p6_is_induced_tree {G : SimpleGraph V}
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5)
    (hn02 : ¬ G.Adj v0 v2) (hn03 : ¬ G.Adj v0 v3) (hn04 : ¬ G.Adj v0 v4) (hn05 : ¬ G.Adj v0 v5)
    (hn13 : ¬ G.Adj v1 v3) (hn14 : ¬ G.Adj v1 v4) (hn15 : ¬ G.Adj v1 v5)
    (hn24 : ¬ G.Adj v2 v4) (hn25 : ¬ G.Adj v2 v5)
    (hn35 : ¬ G.Adj v3 v5)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    IsInducedTree G ({v0, v1, v2, v3, v4, v5} : Finset V) := by
  classical
  let S : Finset V := {v0, v1, v2, v3, v4, v5}
  let H := G.induce (S : Set V)
  have hmem : ∀ i ∈ [v0, v1, v2, v3, v4, v5], i ∈ S := fun i hi => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hi
  let p0 : ↥(S : Set V) := ⟨v0, hmem v0 (by simp)⟩
  let p1 : ↥(S : Set V) := ⟨v1, hmem v1 (by simp)⟩
  let p2 : ↥(S : Set V) := ⟨v2, hmem v2 (by simp)⟩
  let p3 : ↥(S : Set V) := ⟨v3, hmem v3 (by simp)⟩
  let p4 : ↥(S : Set V) := ⟨v4, hmem v4 (by simp)⟩
  let p5 : ↥(S : Set V) := ⟨v5, hmem v5 (by simp)⟩
  have hconn : H.Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨p0⟩ }
    have hreach : ∀ z : ↥(S : Set V), H.Reachable p0 z := fun z => by
      have hz := Finset.mem_coe.mp z.property
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h | h | h
      · rw [show z = p0 from Subtype.ext h]
      · rw [show z = p1 from Subtype.ext h]
        exact ⟨Walk.cons (show H.Adj p0 p1 from h01) Walk.nil⟩
      · rw [show z = p2 from Subtype.ext h]
        exact ⟨Walk.cons (show H.Adj p0 p1 from h01) (Walk.cons (show H.Adj p1 p2 from h12) Walk.nil)⟩
      · rw [show z = p3 from Subtype.ext h]
        exact ⟨Walk.cons (show H.Adj p0 p1 from h01)
          (Walk.cons (show H.Adj p1 p2 from h12)
            (Walk.cons (show H.Adj p2 p3 from h23) Walk.nil))⟩
      · rw [show z = p4 from Subtype.ext h]
        exact ⟨Walk.cons (show H.Adj p0 p1 from h01)
          (Walk.cons (show H.Adj p1 p2 from h12)
            (Walk.cons (show H.Adj p2 p3 from h23)
              (Walk.cons (show H.Adj p3 p4 from h34) Walk.nil)))⟩
      · rw [show z = p5 from Subtype.ext h]
        exact ⟨Walk.cons (show H.Adj p0 p1 from h01)
          (Walk.cons (show H.Adj p1 p2 from h12)
            (Walk.cons (show H.Adj p2 p3 from h23)
              (Walk.cons (show H.Adj p3 p4 from h34)
                (Walk.cons (show H.Adj p4 p5 from h45) Walk.nil))))⟩
    exact (hreach x).symm.trans (hreach y)
  have hacyc : H.IsAcyclic := by
    let idx : ↥(S : Set V) → ℕ := fun x =>
      if x.val = v0 then 0 else if x.val = v1 then 1 else if x.val = v2 then 2
      else if x.val = v3 then 3 else if x.val = v4 then 4 else 5
    have hnd_list : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧
        v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧
        v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      tauto
    obtain ⟨n01, n02, n03, n04, n05, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45⟩ := hnd_list
    have hadj_diff : ∀ a b : ↥(S : Set V), H.Adj a b →
        idx a + 1 = idx b ∨ idx b + 1 = idx a := fun a b hab => by
      change G.Adj a.val b.val at hab
      have ha := Finset.mem_coe.mp a.property
      have hb := Finset.mem_coe.mp b.property
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb | hb
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v0)
      · left; simp [idx, ha, hb, n01.symm]
      · rw [ha, hb] at hab; exact absurd hab hn02
      · rw [ha, hb] at hab; exact absurd hab hn03
      · rw [ha, hb] at hab; exact absurd hab hn04
      · rw [ha, hb] at hab; exact absurd hab hn05
      · right; simp [idx, ha, hb, n01.symm]
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v1)
      · left; simp [idx, ha, hb, n01.symm, n02.symm, n12.symm]
      · rw [ha, hb] at hab; exact absurd hab hn13
      · rw [ha, hb] at hab; exact absurd hab hn14
      · rw [ha, hb] at hab; exact absurd hab hn15
      · rw [ha, hb] at hab; exact absurd hab.symm hn02
      · right; simp [idx, ha, hb, n01.symm, n02.symm, n12.symm]
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v2)
      · left; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm]
      · rw [ha, hb] at hab; exact absurd hab hn24
      · rw [ha, hb] at hab; exact absurd hab hn25
      · rw [ha, hb] at hab; exact absurd hab.symm hn03
      · rw [ha, hb] at hab; exact absurd hab.symm hn13
      · right; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm]
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v3)
      · left; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n04.symm,
          n12.symm, n13.symm, n14.symm, n23.symm, n24.symm, n34.symm]
      · rw [ha, hb] at hab; exact absurd hab hn35
      · rw [ha, hb] at hab; exact absurd hab.symm hn04
      · rw [ha, hb] at hab; exact absurd hab.symm hn14
      · rw [ha, hb] at hab; exact absurd hab.symm hn24
      · right; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n04.symm,
          n12.symm, n13.symm, n14.symm, n23.symm, n24.symm, n34.symm]
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v4)
      · left; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n04.symm, n05.symm,
          n12.symm, n13.symm, n14.symm, n15.symm, n23.symm, n24.symm, n25.symm,
          n34.symm, n35.symm, n45.symm]
      · rw [ha, hb] at hab; exact absurd hab.symm hn05
      · rw [ha, hb] at hab; exact absurd hab.symm hn15
      · rw [ha, hb] at hab; exact absurd hab.symm hn25
      · rw [ha, hb] at hab; exact absurd hab.symm hn35
      · right; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n04.symm, n05.symm,
          n12.symm, n13.symm, n14.symm, n15.symm, n23.symm, n24.symm, n25.symm,
          n34.symm, n35.symm, n45.symm]
      · rw [ha, hb] at hab; exact absurd hab (G.loopless.irrefl v5)
    have hidx_inj : Function.Injective idx := fun a b hab => by
      have ha := Finset.mem_coe.mp a.property
      have hb := Finset.mem_coe.mp b.property
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb | hb <;>
        (try exact Subtype.ext (ha.trans hb.symm)) <;>
        (exfalso; simp [idx, ha, hb, n01.symm, n02.symm, n03.symm, n04.symm, n05.symm,
          n12.symm, n13.symm, n14.symm, n15.symm, n23.symm, n24.symm, n25.symm,
          n34.symm, n35.symm, n45.symm] at hab)
    -- Every nontrivial path moves monotonically along `idx`.
    have hmono : ∀ {a b : ↥(S : Set V)} (q : H.Walk a b), q.IsPath →
        (∀ x ∈ q.support, x ≠ a → idx a < idx x) ∨
        (∀ x ∈ q.support, x ≠ a → idx x < idx a) := by
      intro a b q hq
      induction q with
      | nil => left; intro x hx hne; simp at hx; exact absurd hx hne
      | @cons u w z huw rest ih =>
        have hstep := hadj_diff u w huw
        have hrest_path := hq.of_cons
        have hu_not_rest : u ∉ rest.support := (List.nodup_cons.mp hq.support_nodup).1
        rcases hstep with hup | hdn
        · left
          intro x hx hne
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact absurd rfl hne
          · by_cases hxw : x = w
            · subst hxw; omega
            · rcases ih hrest_path with hR | hL
              · have := hR x hx hxw; omega
              · cases rest with
                | nil => simp at hx; exact absurd hx hxw
                | @cons _ w2 _ hww2 rest2 =>
                  have hstep2 := hadj_diff w w2 hww2
                  rcases hstep2 with h2u | h2d
                  · exfalso
                    have := hL w2 (by simp) (H.ne_of_adj hww2).symm
                    omega
                  · have heq : w2 = u := hidx_inj (by omega)
                    exact absurd (heq ▸ (by simp : w2 ∈ (Walk.cons hww2 rest2).support)) hu_not_rest
        · right
          intro x hx hne
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact absurd rfl hne
          · by_cases hxw : x = w
            · subst hxw; omega
            · rcases ih hrest_path with hR | hL
              · cases rest with
                | nil => simp at hx; exact absurd hx hxw
                | @cons _ w2 _ hww2 rest2 =>
                  have hstep2 := hadj_diff w w2 hww2
                  rcases hstep2 with h2u | h2d
                  · have heq : w2 = u := hidx_inj (by omega)
                    exact absurd (heq ▸ (by simp : w2 ∈ (Walk.cons hww2 rest2).support)) hu_not_rest
                  · exfalso
                    have := hR w2 (by simp) (H.ne_of_adj hww2).symm
                    omega
              · have := hL x hx hxw; omega
    intro a c hc
    have hnd_sup : c.support.tail.Nodup := hc.support_nodup
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hab rest =>
      have hrest_path : rest.IsPath := by
        rw [Walk.isPath_def]
        exact hnd_sup
      have hstep := hadj_diff a b hab
      have hne_ba : a ≠ b := H.ne_of_adj hab
      rcases hmono rest hrest_path with hR | hL
      · cases rest with
        | nil => exact hne_ba rfl
        | @cons _ b2 _ hbb2 rest2 =>
          have hstep2 := hadj_diff b b2 hbb2
          have hlt_a := hR a (Walk.cons hbb2 rest2).end_mem_support hne_ba
          rcases hstep with hup | hdn
          · omega
          · rcases hstep2 with h2u | h2d
            · have hb2a : b2 = a := hidx_inj (by omega)
              subst hb2a
              have he := hc.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at he
              exact he.1 (Or.inl Sym2.eq_swap)
            · exfalso
              have := hR b2 (by simp) (H.ne_of_adj hbb2).symm
              omega
      · cases rest with
        | nil => exact hne_ba rfl
        | @cons _ b2 _ hbb2 rest2 =>
          have hstep2 := hadj_diff b b2 hbb2
          have hlt_a := hL a (Walk.cons hbb2 rest2).end_mem_support hne_ba
          rcases hstep with hup | hdn
          · rcases hstep2 with h2u | h2d
            · exfalso
              have := hL b2 (by simp) (H.ne_of_adj hbb2).symm
              omega
            · have hb2a : b2 = a := hidx_inj (by omega)
              subst hb2a
              have he := hc.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at he
              exact he.1 (Or.inl Sym2.eq_swap)
          · omega
  exact ⟨hconn, hacyc⟩

/-- **`P₆`-freeness under `TreeLe G 5` (Module #279).** -/
theorem no_induced_p6_of_tree_le_5 {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5)
    (hn02 : ¬ G.Adj v0 v2) (hn03 : ¬ G.Adj v0 v3) (hn04 : ¬ G.Adj v0 v4) (hn05 : ¬ G.Adj v0 v5)
    (hn13 : ¬ G.Adj v1 v3) (hn14 : ¬ G.Adj v1 v4) (hn15 : ¬ G.Adj v1 v5)
    (hn24 : ¬ G.Adj v2 v4) (hn25 : ¬ G.Adj v2 v5)
    (hn35 : ¬ G.Adj v3 v5)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    False := by
  have hT := p6_is_induced_tree h01 h12 h23 h34 h45
    hn02 hn03 hn04 hn05 hn13 hn14 hn15 hn24 hn25 hn35 hnd
  have hle := htree _ hT
  have hcard : ({v0, v1, v2, v3, v4, v5} : Finset V).card = 6 := by
    rw [show ({v0, v1, v2, v3, v4, v5} : Finset V) = [v0, v1, v2, v3, v4, v5].toFinset by simp,
        List.toFinset_card_of_nodup hnd]; rfl
  omega

/-- **`K_{1,5}`-freeness under `TreeLe G 5` (Module #279):**
No vertex has `5` pairwise non-adjacent neighbors. -/
theorem indep_nbrs_le_four_of_tree_le_5 {G : SimpleGraph V}
    (htree : TreeLe G 5) {c : V} {L : Finset V}
    (hc : c ∉ L) (hadj : ∀ x ∈ L, G.Adj c x)
    (hind : G.IsIndepSet (L : Set V)) :
    L.card ≤ 4 := by
  have := card_indep_nbrs_le_of_tree_le htree hc hind hadj
  omega

/-- **Double-star bound under `TreeLe G 5` (Module #279):**
For any edge `a ~ b` and disjoint private independent sets `A, B` (no cross edges,
`a` hits `A` only, `b` hits `B` only), **`A.card + B.card ≤ 3`**. -/
theorem double_star_priv_le_three_of_tree_le_5 {G : SimpleGraph V}
    (htree : TreeLe G 5) {a b : V} (hab : G.Adj a b)
    {A B : Finset V} (hAB : Disjoint A B)
    (haAB : a ∉ A ∪ B) (hbAB : b ∉ A ∪ B)
    (hA_adj : ∀ x ∈ A, G.Adj a x) (hA_nadj : ∀ x ∈ A, ¬ G.Adj b x)
    (hB_adj : ∀ y ∈ B, G.Adj b y) (hB_nadj : ∀ y ∈ B, ¬ G.Adj a y)
    (hA_ind : G.IsIndepSet (A : Set V))
    (hB_ind : G.IsIndepSet (B : Set V))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    A.card + B.card ≤ 3 := by
  have hAB_ind : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · exact hA_ind hxA hyA hxy
    · exact hcross x hxA y hyB
    · exact fun h => hcross y hyA x hxB h.symm
    · exact hB_ind hxB hyB hxy
  have hT := double_star_is_induced_tree hab hAB haAB hbAB
    hAB_ind hA_adj hA_nadj hB_adj hB_nadj
  have hle := htree _ hT
  have hcard : (insert a (insert b (A ∪ B))).card = A.card + B.card + 2 := by
    have ha_not : a ∉ insert b (A ∪ B) := by
      simp [G.ne_of_adj hab, haAB]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hbAB,
        Finset.card_union_of_disjoint hAB]
  omega

end ProofGen.Conjecture199.Kappa3Tree5Core
