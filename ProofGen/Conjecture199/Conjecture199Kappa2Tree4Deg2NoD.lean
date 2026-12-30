import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Deep

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2` (Module #273)

In ANY `2`-connected graph `G` with `TreeLe G 4`, a degree-`2` vertex `v` with
`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`, and `V = {v, s1, s2} ∪ A ∪ B` where:
- `A = N_{C2}(s1) ≠ ∅`, `B = N_{C2}(s2) ≠ ∅`, `A ∩ B = ∅` (`D = ∅`, `U = ∅`):

1. By **Module #268**, every `a ∈ A` is adjacent to every `b ∈ B`.
2. By **Module #271**, `α(G[A]) ≤ 2` and `α(G[B]) ≤ 2` (`no_indep3`).
3. **`no_indep3_connected_or_two_cliques`**:
   ANY nonempty finset `S` with no independent set of size `3` is either:
   - **connected** (hence traceable by Chvátal–Erdős — we use `list_clique_walk`
     for cliques!), OR
   - a disjoint union of **two nonempty cliques** `S₁ ⊔ S₂`!
4. **`hamPath_of_deg2_complete_bipartite_AB`**:
   Explicit unconditional Hamiltonian path of `G` when `A, B` are nonempty disjoint
   sets completely joined to each other (`∀ a ∈ A, ∀ b ∈ B, G.Adj a b`), with `A`
   and `B` each a clique or a union of two cliques!
   (All 4 cases closed explicitly via **#268** and **#269**!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2NoD

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSplice

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- Any nonempty finset `S` containing NO independent set of size `3` is either
connected in `G[S]`, or a disjoint union of two nonempty cliques `S₁ ⊔ S₂`. -/
theorem no_indep3_connected_or_two_cliques {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty)
    (hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    (G.induce (S : Set V)).Connected ∨
    ∃ S1 S2 : Finset V, S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧
      (∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → G.Adj x y) := by
  classical
  by_cases hconn : (G.induce (S : Set V)).Connected
  · exact Or.inl hconn
  · right
    obtain ⟨s0, hs0⟩ := hSne
    let s0s : (S : Set V) := ⟨s0, hs0⟩
    let S1 : Finset V := S.filter (fun x =>
      ∃ hx : x ∈ S, (G.induce (S : Set V)).Reachable s0s ⟨x, hx⟩)
    let S2 : Finset V := S \ S1
    have hS1ne : S1.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨hs0, hs0, Reachable.refl s0s⟩⟩
    have hS2ne : S2.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hconn
      refine { preconnected := fun a b => ?_, nonempty := ⟨s0s⟩ }
      have h1 : ∀ x : (S : Set V), (G.induce (S : Set V)).Reachable s0s x := fun x => by
        by_contra hnr
        have hx2 : x.val ∈ S2 := Finset.mem_sdiff.mpr ⟨x.property, fun h => by
          obtain ⟨hxS, hr⟩ := (Finset.mem_filter.mp h).2; exact hnr hr⟩
        rw [hempty] at hx2; exact Finset.notMem_empty _ hx2
      exact (h1 a).symm.trans (h1 b)
    have hdisj : Disjoint S1 S2 := Finset.disjoint_sdiff
    have hunion : S1 ∪ S2 = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ S)
    have hno_cross : ∀ x ∈ S1, ∀ y ∈ S2, ¬ G.Adj x y := fun x hx y hy hadj => by
      obtain ⟨hxS, hr⟩ := (Finset.mem_filter.mp hx).2
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
      have hny1 : y ∉ S1 := (Finset.mem_sdiff.mp hy).2
      exact hny1 (Finset.mem_filter.mpr ⟨hyS, hyS,
        hr.trans ⟨Walk.cons (show (G.induce (S : Set V)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hadj) Walk.nil⟩⟩)
    have hcl1 : ∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnxy
      obtain ⟨z, hz⟩ := hS2ne
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hzS := (Finset.mem_sdiff.mp hz).1
      have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hz)
      have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj hy (h ▸ hz)
      exact hno3 x hxS y hyS z hzS hxy hxz hyz hnxy (hno_cross x hx z hz) (hno_cross y hy z hz)
    have hcl2 : ∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnxy
      obtain ⟨z, hz⟩ := hS1ne
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hyS := (Finset.mem_sdiff.mp hy).1
      have hzS := (Finset.mem_filter.mp hz).1
      have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj hz (h ▸ hx)
      have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj hz (h ▸ hy)
      exact hno3 x hxS y hyS z hzS hxy hxz hyz hnxy
        (fun h => hno_cross z hz x hx h.symm) (fun h => hno_cross z hz y hy h.symm)
    exact ⟨S1, S2, hS1ne, hS2ne, hdisj, hunion, hcl1, hcl2⟩

/-- Explicit Hamiltonian path of `G` when `V = {v, s1, s2} ∪ A ∪ B`, `v` is adjacent
to both `s1` and `s2`, `s1` dominates `A`, `s2` dominates `B`, every `a ∈ A` is adjacent
to every `b ∈ B`, and each of `A, B` is a nonempty clique or disjoint union of two
nonempty cliques! -/
theorem hamPath_of_deg2_AB_cliques {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hvA : v ∉ A) (hs1A : s1 ∉ A) (hs2A : s2 ∉ A)
    (hvB : v ∉ B) (hs1B : s1 ∉ B) (hs2B : s2 ∉ B)
    (hAB_disj : Disjoint A B)
    (hdomA : ∀ a ∈ A, G.Adj s1 a)
    (hdomB : ∀ b ∈ B, G.Adj s2 b)
    (hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ A ∨ x ∈ B)
    (hA_cl : (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∨
      ∃ A1 A2 : Finset V, A1.Nonempty ∧ A2.Nonempty ∧ Disjoint A1 A2 ∧ A1 ∪ A2 = A ∧
        (∀ x ∈ A1, ∀ y ∈ A1, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ A2, ∀ y ∈ A2, x ≠ y → G.Adj x y))
    (hB_cl : (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∨
      ∃ B1 B2 : Finset V, B1.Nonempty ∧ B2.Nonempty ∧ Disjoint B1 B2 ∧ B1 ∪ B2 = B ∧
        (∀ x ∈ B1, ∀ y ∈ B1, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B2, ∀ y ∈ B2, x ≠ y → G.Adj x y)) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  have hsplice_AB : ∀ {a1 a2 b1 b2 : V}
      (pA : G.Walk a1 a2) (pB : G.Walk b1 b2),
      pA.support.Nodup → pB.support.Nodup →
      (∀ x ∈ pA.support, x ∈ A ∪ B) → (∀ x ∈ pB.support, x ∈ A ∪ B) →
      (∀ x ∈ pA.support, x ∉ pB.support) →
      (∀ x ∈ A ∪ B, x ∈ pA.support ∨ x ∈ pB.support) →
      G.Adj a2 s1 → G.Adj s2 b1 →
      ∃ u w : V, ∃ p : G.Walk u w, p.IsHamiltonian := fun pA pB hAn hBn hAm hBm hdisj hcov ha hs =>
    hamPath_of_clique_C1_and_insert_between_s1_s2 hs12 (Finset.singleton_nonempty v)
      (by simp [G.ne_of_adj hvs1]) (by simp [G.ne_of_adj hvs2])
      (by simp [hs1A, hs1B]) (by simp [hs2A, hs2B])
      (Finset.disjoint_singleton_left.mpr (by simp [hvA, hvB]))
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvs1)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvs2)
      (fun a ha' b hb' hab => absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hab)
      (fun x => by
        rcases hcover x with rfl | rfl | rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton_self x)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left B h1)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right A h2))))
      pA pB hAn hBn hAm hBm hdisj hcov ha hs
  have hsingle_walk : ∀ {a b : V} (p : G.Walk a b),
      p.support.Nodup → (∀ x ∈ p.support, x ∈ A ∪ B) →
      (∀ x ∈ A ∪ B, x ∈ p.support) → G.Adj a s1 → G.Adj s2 b →
      ∃ u w : V, ∃ q : G.Walk u w, q.IsHamiltonian := fun p hnd hmem hcov ha hs => by
    -- **`v — s1 — p — s2`**!
    let q : G.Walk v s2 := Walk.cons hvs1.symm (Walk.cons ha.symm (p.append (Walk.cons hs.symm Walk.nil)))
    have hsup : q.support = [v, s1] ++ p.support ++ [s2] := by
      simp [q, Walk.support_append, Walk.support_cons, Walk.support_nil, List.append_assoc]
    have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
      fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
    have hnd_all : ([v, s1] ++ p.support ++ [s2]).Nodup := by
      have h1 := hd_all (fun x hx h2 => by
        have hxs := List.mem_singleton.mp h2; have hxAB := hmem x hx
        rcases Finset.mem_union.mp hxAB with h | h <;> [exact hs2A (hxs ▸ h); exact hs2B (hxs ▸ h)])
        hnd (List.nodup_singleton s2)
      have h2 := hd_all (fun x hx hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases List.mem_append.mp hb with h | h
        · rcases Finset.mem_union.mp (hmem x h) with ha' | hb'
          · rcases hx with rfl | rfl
            · exact hvA ha'
            · exact hs1A ha'
          · rcases hx with rfl | rfl
            · exact hvB hb'
            · exact hs1B hb'
        · have hs2x := List.mem_singleton.mp h
          rcases hx with rfl | rfl
          · exact G.ne_of_adj hvs2 hs2x.symm
          · exact hs12 hs2x)
        (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h1
      simpa only [List.append_assoc] using h2
    refine ⟨v, s2, q, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
    have hlen : q.length + 1 = q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
    have hfull : q.support.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
        List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton, or_false]
      rcases hcover x with h | h | h | h1 | h2
      · simp [h]
      · simp [h]
      · simp [h]
      · exact Or.inr (Or.inl (hcov x (Finset.mem_union_left B h1)))
      · exact Or.inr (Or.inl (hcov x (Finset.mem_union_right A h2)))
    rw [hfull, Finset.card_univ] at hlen; omega
  have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  rcases hA_cl with hA_q | ⟨A1, A2, hA1ne, hA2ne, hA12, hAun, hA1cl, hA2cl⟩ <;>
  rcases hB_cl with hB_q | ⟨B1, B2, hB1ne, hB2ne, hB12, hBun, hB1cl, hB2cl⟩
  · -- Case 1: `A` clique, `B` clique → `v — s1 — (A) — (B) — s2`!
    have hAne' : A.toList ≠ [] := by simp [hAne.ne_empty]
    have hBne' : B.toList ≠ [] := by simp [hBne.ne_empty]
    obtain ⟨pA, hpA⟩ := list_clique_walk A.toList hAne' (Finset.nodup_toList A)
      (fun x hx y hy hxy => hA_q x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB, hpB⟩ := list_clique_walk B.toList hBne' (Finset.nodup_toList B)
      (fun x hx y hy hxy => hB_q x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have hAB_e : G.Adj (A.toList.getLast hAne') (B.toList.head hBne') :=
      hAB_adj _ (Finset.mem_toList.mp (List.getLast_mem hAne')) _ (Finset.mem_toList.mp (List.head_mem hBne'))
    let p := pA.append (Walk.cons hAB_e pB)
    have hsup : p.support = A.toList ++ B.toList := by
      simp [p, Walk.support_append, Walk.support_cons, hpA, hpB]
    exact hsingle_walk p
      (by
        rw [hsup]
        exact hd_all
          (fun x hx h2 => Finset.disjoint_left.mp hAB_disj (Finset.mem_toList.mp hx) (Finset.mem_toList.mp h2))
          (Finset.nodup_toList A)
          (Finset.nodup_toList B))
      (fun x hx => by
        rw [hsup] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_left B (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right A (Finset.mem_toList.mp h))
      (fun x hx => by
        rw [hsup]
        rcases Finset.mem_union.mp hx with h | h
        · exact List.mem_append_left _ (Finset.mem_toList.mpr h)
        · exact List.mem_append_right _ (Finset.mem_toList.mpr h))
      (hdomA _ (Finset.mem_toList.mp (List.head_mem hAne'))).symm
      (hdomB _ (Finset.mem_toList.mp (List.getLast_mem hBne')))
  · -- Case 2: `A` clique, `B = B1 ⊔ B2` → `(B1) — s2 — v — s1 — (A) — (B2)`!
    have hAne' : A.toList ≠ [] := by simp [hAne.ne_empty]
    have hB1ne' : B1.toList ≠ [] := by simp [hB1ne.ne_empty]
    have hB2ne' : B2.toList ≠ [] := by simp [hB2ne.ne_empty]
    obtain ⟨pB1, hpB1⟩ := list_clique_walk B1.toList hB1ne' (Finset.nodup_toList B1)
      (fun x hx y hy hxy => hB1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pA, hpA⟩ := list_clique_walk A.toList hAne' (Finset.nodup_toList A)
      (fun x hx y hy hxy => hA_q x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB2, hpB2⟩ := list_clique_walk B2.toList hB2ne' (Finset.nodup_toList B2)
      (fun x hx y hy hxy => hB2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have hAB_e : G.Adj (A.toList.getLast hAne') (B2.toList.head hB2ne') :=
      hAB_adj _ (Finset.mem_toList.mp (List.getLast_mem hAne')) _ (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp (List.head_mem hB2ne')))
    let pR := pA.append (Walk.cons hAB_e pB2)
    have hsupR : pR.support = A.toList ++ B2.toList := by
      simp [pR, Walk.support_append, Walk.support_cons, hpA, hpB2]
    exact hsplice_AB pR.reverse pB1
      (by rw [Walk.support_reverse, hsupR]; exact List.nodup_reverse.mpr (hd_all (fun x hx h2 =>
        Finset.disjoint_left.mp hAB_disj (Finset.mem_toList.mp hx) (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h2)))
        (Finset.nodup_toList A) (Finset.nodup_toList B2)))
      (by rw [hpB1]; exact Finset.nodup_toList B1)
      (fun x hx => by
        rw [Walk.support_reverse, List.mem_reverse, hsupR] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_left B (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h)))
      (fun x hx => by
        rw [hpB1] at hx
        exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp hx)))
      (fun x hx1 hx2 => by
        rw [Walk.support_reverse, List.mem_reverse, hsupR] at hx1; rw [hpB1] at hx2
        rcases List.mem_append.mp hx1 with h | h
        · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_toList.mp h) (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp hx2))
        · exact Finset.disjoint_left.mp hB12 (Finset.mem_toList.mp hx2) (Finset.mem_toList.mp h))
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hA | hB
        · left; rw [Walk.support_reverse, List.mem_reverse, hsupR]; exact List.mem_append_left _ (Finset.mem_toList.mpr hA)
        · rw [← hBun] at hB; rcases Finset.mem_union.mp hB with h1 | h2
          · right; rw [hpB1]; exact Finset.mem_toList.mpr h1
          · left; rw [Walk.support_reverse, List.mem_reverse, hsupR]; exact List.mem_append_right _ (Finset.mem_toList.mpr h2))
      (hdomA _ (Finset.mem_toList.mp (List.head_mem hAne'))).symm
      (hdomB _ (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp (List.head_mem hB1ne'))))
  · -- Case 3: `A = A1 ⊔ A2`, `B` clique → `(A1) — s1 — v — s2 — (B) — (A2)`!
    have hA1ne' : A1.toList ≠ [] := by simp [hA1ne.ne_empty]
    have hA2ne' : A2.toList ≠ [] := by simp [hA2ne.ne_empty]
    have hBne' : B.toList ≠ [] := by simp [hBne.ne_empty]
    obtain ⟨pA1, hpA1⟩ := list_clique_walk A1.toList hA1ne' (Finset.nodup_toList A1)
      (fun x hx y hy hxy => hA1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB, hpB⟩ := list_clique_walk B.toList hBne' (Finset.nodup_toList B)
      (fun x hx y hy hxy => hB_q x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pA2, hpA2⟩ := list_clique_walk A2.toList hA2ne' (Finset.nodup_toList A2)
      (fun x hx y hy hxy => hA2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have hBA_e : G.Adj (B.toList.getLast hBne') (A2.toList.head hA2ne') :=
      (hAB_adj _ (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp (List.head_mem hA2ne'))) _ (Finset.mem_toList.mp (List.getLast_mem hBne'))).symm
    let pR := pB.append (Walk.cons hBA_e pA2)
    have hsupR : pR.support = B.toList ++ A2.toList := by
      simp [pR, Walk.support_append, Walk.support_cons, hpB, hpA2]
    exact hsplice_AB pA1 pR
      (by rw [hpA1]; exact Finset.nodup_toList A1)
      (by
        rw [hsupR]
        exact hd_all
          (fun x hx h2 => Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h2)) (Finset.mem_toList.mp hx))
          (Finset.nodup_toList B)
          (Finset.nodup_toList A2))
      (fun x hx => by
        rw [hpA1] at hx; exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp hx)))
      (fun x hx => by
        rw [hsupR] at hx; rcases List.mem_append.mp hx with h | h
        · exact Finset.mem_union_right A (Finset.mem_toList.mp h)
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h)))
      (fun x hx1 hx2 => by
        rw [hpA1] at hx1; rw [hsupR] at hx2
        rcases List.mem_append.mp hx2 with h | h
        · exact Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp hx1)) (Finset.mem_toList.mp h)
        · exact Finset.disjoint_left.mp hA12 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp h))
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hA | hB
        · rw [← hAun] at hA; rcases Finset.mem_union.mp hA with h1 | h2
          · left; rw [hpA1]; exact Finset.mem_toList.mpr h1
          · right; rw [hsupR]; exact List.mem_append_right _ (Finset.mem_toList.mpr h2)
        · right; rw [hsupR]; exact List.mem_append_left _ (Finset.mem_toList.mpr hB))
      (hdomA _ (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp (List.getLast_mem hA1ne')))).symm
      (hdomB _ (Finset.mem_toList.mp (List.head_mem hBne')))
  · -- Case 4: `A = A1 ⊔ A2`, `B = B1 ⊔ B2` → `v — s1 — (A1) — (B1) — (A2) — (B2) — s2`!
    have hA1ne' : A1.toList ≠ [] := by simp [hA1ne.ne_empty]
    have hA2ne' : A2.toList ≠ [] := by simp [hA2ne.ne_empty]
    have hB1ne' : B1.toList ≠ [] := by simp [hB1ne.ne_empty]
    have hB2ne' : B2.toList ≠ [] := by simp [hB2ne.ne_empty]
    obtain ⟨pA1, hpA1⟩ := list_clique_walk A1.toList hA1ne' (Finset.nodup_toList A1)
      (fun x hx y hy hxy => hA1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB1, hpB1⟩ := list_clique_walk B1.toList hB1ne' (Finset.nodup_toList B1)
      (fun x hx y hy hxy => hB1cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pA2, hpA2⟩ := list_clique_walk A2.toList hA2ne' (Finset.nodup_toList A2)
      (fun x hx y hy hxy => hA2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    obtain ⟨pB2, hpB2⟩ := list_clique_walk B2.toList hB2ne' (Finset.nodup_toList B2)
      (fun x hx y hy hxy => hB2cl x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy)
    have he1 : G.Adj (A1.toList.getLast hA1ne') (B1.toList.head hB1ne') :=
      hAB_adj _ (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp (List.getLast_mem hA1ne')))
        _ (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp (List.head_mem hB1ne')))
    have he2 : G.Adj (B1.toList.getLast hB1ne') (A2.toList.head hA2ne') :=
      (hAB_adj _ (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp (List.head_mem hA2ne')))
        _ (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp (List.getLast_mem hB1ne')))).symm
    have he3 : G.Adj (A2.toList.getLast hA2ne') (B2.toList.head hB2ne') :=
      hAB_adj _ (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp (List.getLast_mem hA2ne')))
        _ (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp (List.head_mem hB2ne')))
    let p := pA1.append (Walk.cons he1 (pB1.append (Walk.cons he2 (pA2.append (Walk.cons he3 pB2)))))
    have hsup : p.support = A1.toList ++ B1.toList ++ A2.toList ++ B2.toList := by
      simp [p, Walk.support_append, Walk.support_cons, hpA1, hpB1, hpA2, hpB2, List.append_assoc]
    have hnd_all : (A1.toList ++ B1.toList ++ A2.toList ++ B2.toList).Nodup := by
      have h1 := hd_all (fun x hx h2 =>
        Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp hx))
          (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h2)))
        (Finset.nodup_toList A2) (Finset.nodup_toList B2)
      have h2 := hd_all (fun x hx hb => by
        have hx1 := Finset.mem_toList.mp hx
        rcases List.mem_append.mp hb with h | h
        · exact Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h))
            (hBun ▸ Finset.mem_union_left B2 hx1)
        · exact Finset.disjoint_left.mp hB12 hx1 (Finset.mem_toList.mp h))
        (Finset.nodup_toList B1) h1
      have h3 := hd_all (fun x hx hb => by
        have hx1 := Finset.mem_toList.mp hx
        rcases List.mem_append.mp hb with h | h
        · exact Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_left A2 hx1)
            (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp h))
        · rcases List.mem_append.mp h with h' | h'
          · exact Finset.disjoint_left.mp hA12 hx1 (Finset.mem_toList.mp h')
          · exact Finset.disjoint_left.mp hAB_disj (hAun ▸ Finset.mem_union_left A2 hx1)
              (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h')))
        (Finset.nodup_toList A1) h2
      simpa only [List.append_assoc] using h3
    exact hsingle_walk p (by rw [hsup]; exact hnd_all)
      (fun x hx => by
        rw [hsup] at hx; simp only [List.append_assoc, List.mem_append] at hx
        rcases hx with h | h | h | h
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp h))
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_left B2 (Finset.mem_toList.mp h))
        · exact Finset.mem_union_left B (hAun ▸ Finset.mem_union_right A1 (Finset.mem_toList.mp h))
        · exact Finset.mem_union_right A (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp h)))
      (fun x hx => by
        rw [hsup]; simp only [List.append_assoc, List.mem_append]
        rcases Finset.mem_union.mp hx with hA | hB
        · rw [← hAun] at hA; rcases Finset.mem_union.mp hA with h1 | h2
          · exact Or.inl (Finset.mem_toList.mpr h1)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_toList.mpr h2)))
        · rw [← hBun] at hB; rcases Finset.mem_union.mp hB with h1 | h2
          · exact Or.inr (Or.inl (Finset.mem_toList.mpr h1))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mpr h2))))
      (hdomA _ (hAun ▸ Finset.mem_union_left A2 (Finset.mem_toList.mp (List.head_mem hA1ne')))).symm
      (hdomB _ (hBun ▸ Finset.mem_union_right B1 (Finset.mem_toList.mp (List.getLast_mem hB2ne'))))

end ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
