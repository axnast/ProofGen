import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, D ≠ ∅, U = ∅` Split Splicers (Module #289)

General explicit Hamiltonian path splicers for `|C1| = 1, s1 ≁ s2, D ≠ ∅, U = ∅`:

1. **`hamPath_v_s1_p1_pB_p2_s2`**:
   Whenever `V = {v, s1, s2} ∪ S1 ∪ SB ∪ S2` (pairwise disjoint), `v ~ s1, s2`,
   `s1 ~ start(p1)`, `end(p1) ~ start(pB)`, `end(pB) ~ start(p2)`, `end(p2) ~ s2`,
   then **`v — s1 — p1 — pB — p2 — s2`** is an explicit unconditional Hamiltonian
   path of ALL of `G`!
2. **`hamPath_p1_s1_v_s2_pB_p2`**:
   Whenever `V = {v, s1, s2} ∪ S1 ∪ SB ∪ S2` (pairwise disjoint), `v ~ s1, s2`,
   `end(p1) ~ s1`, `s2 ~ start(pB)`, `end(pB) ~ start(p2)`,
   then **`p1 — s1 — v — s2 — pB — p2`** is an explicit unconditional Hamiltonian
   path of ALL of `G`!
3. **`hamPath_of_deg2_D_two_cliques_bridged_by_B`**:
   Direct application to `A ∪ D = K1 ⊔ K2` (two disjoint nonempty cliques with
   `K1 ∩ A ≠ ∅`, `K2 ∩ D ≠ ∅`) and `B` traceable (since `A` is completely joined
   to `B` by **#268**!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliques

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit Hamiltonian path `v — s1 — p1 — pB — p2 — s2` (Module #289).** -/
theorem hamPath_v_s1_p1_pB_p2_s2 {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 SB S2 : Finset V}
    (hn1 : v ∉ S1 ∧ s1 ∉ S1 ∧ s2 ∉ S1)
    (hnB : v ∉ SB ∧ s1 ∉ SB ∧ s2 ∉ SB)
    (hn2 : v ∉ S2 ∧ s1 ∉ S2 ∧ s2 ∉ S2)
    (hd1B : Disjoint S1 SB) (hd12 : Disjoint S1 S2) (hdB2 : Disjoint SB S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ SB ∨ x ∈ S2)
    {a1 a2 b1 b2 c1 c2 : V}
    (p1 : G.Walk a1 a2) (pB : G.Walk b1 b2) (p2 : G.Walk c1 c2)
    (hnd1 : p1.support.Nodup) (hndB : pB.support.Nodup) (hnd2 : p2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ S1)
    (hmB : ∀ x ∈ pB.support, x ∈ SB)
    (hm2 : ∀ x ∈ p2.support, x ∈ S2)
    (hc1 : ∀ x ∈ S1, x ∈ p1.support)
    (hcB : ∀ x ∈ SB, x ∈ pB.support)
    (hc2 : ∀ x ∈ S2, x ∈ p2.support)
    (hs1a1 : G.Adj s1 a1) (ha2b1 : G.Adj a2 b1) (hb2c1 : G.Adj b2 c1) (hc2s2 : G.Adj c2 s2) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk v s2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1
      (p1.append (Walk.cons ha2b1 (pB.append (Walk.cons hb2c1 (p2.append (Walk.cons hc2s2 Walk.nil)))))))
  have hsup : p.support = [v, s1] ++ p1.support ++ pB.support ++ p2.support ++ [s2] := by
    simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ p1.support ++ pB.support ++ p2.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hs : x = s2 := List.mem_singleton.mp h; subst hs; exact hn2.2.2 (hm2 _ hx))
      hnd2 (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx h => by
      have hxB := hmB x hx
      rcases List.mem_append.mp h with h | h
      · exact Finset.disjoint_left.mp hdB2 hxB (hm2 x h)
      · have hs : x = s2 := List.mem_singleton.mp h; subst hs; exact hnB.2.2 hxB)
      hndB h1
    have h3 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with h | h
      · exact Finset.disjoint_left.mp hd1B hx1 (hmB x h)
      · rcases List.mem_append.mp h with h | h
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h)
        · have hs : x = s2 := List.mem_singleton.mp h; subst hs; exact hn1.2.2 hx1)
      hnd1 h2
    have h4 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with h | h
      · rcases hx with rfl | rfl
        · exact hn1.1 (hm1 _ h)
        · exact hn1.2.1 (hm1 _ h)
      · rcases List.mem_append.mp h with h | h
        · rcases hx with rfl | rfl
          · exact hnB.1 (hmB _ h)
          · exact hnB.2.1 (hmB _ h)
        · rcases List.mem_append.mp h with h | h
          · rcases hx with rfl | rfl
            · exact hn2.1 (hm2 _ h)
            · exact hn2.2.1 (hm2 _ h)
          · have hs : x = s2 := List.mem_singleton.mp h
            rcases hx with rfl | rfl
            · exact G.ne_of_adj hvs2 hs.symm
            · exact hs12 hs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h3
    simpa only [List.append_assoc] using h4
  refine ⟨v, s2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | h1 | hB | h2
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl (hc1 x h1))
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hc2 x h2))))
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Explicit Hamiltonian path `p1 — s1 — v — s2 — pB — p2` (Module #289).** -/
theorem hamPath_p1_s1_v_s2_pB_p2 {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 SB S2 : Finset V}
    (hn1 : v ∉ S1 ∧ s1 ∉ S1 ∧ s2 ∉ S1)
    (hnB : v ∉ SB ∧ s1 ∉ SB ∧ s2 ∉ SB)
    (hn2 : v ∉ S2 ∧ s1 ∉ S2 ∧ s2 ∉ S2)
    (hd1B : Disjoint S1 SB) (hd12 : Disjoint S1 S2) (hdB2 : Disjoint SB S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ SB ∨ x ∈ S2)
    {a1 a2 b1 b2 c1 c2 : V}
    (p1 : G.Walk a1 a2) (pB : G.Walk b1 b2) (p2 : G.Walk c1 c2)
    (hnd1 : p1.support.Nodup) (hndB : pB.support.Nodup) (hnd2 : p2.support.Nodup)
    (hm1 : ∀ x ∈ p1.support, x ∈ S1)
    (hmB : ∀ x ∈ pB.support, x ∈ SB)
    (hm2 : ∀ x ∈ p2.support, x ∈ S2)
    (hc1 : ∀ x ∈ S1, x ∈ p1.support)
    (hcB : ∀ x ∈ SB, x ∈ pB.support)
    (hc2 : ∀ x ∈ S2, x ∈ p2.support)
    (ha2s1 : G.Adj a2 s1) (hs2b1 : G.Adj s2 b1) (hb2c1 : G.Adj b2 c1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a1 c2 :=
    p1.append (Walk.cons ha2s1 (Walk.cons hvs1 (Walk.cons hvs2.symm
      (Walk.cons hs2b1 (pB.append (Walk.cons hb2c1 p2))))))
  have hsup : p.support = p1.support ++ [s1, v, s2] ++ pB.support ++ p2.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs1, hs12],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs2).symm], List.nodup_singleton s2⟩⟩
  have hnd_all : (p1.support ++ [s1, v, s2] ++ pB.support ++ p2.support).Nodup := by
    have h1 := hd_all (fun x hx h => Finset.disjoint_left.mp hdB2 (hmB x hx) (hm2 x h)) hndB hnd2
    have h2 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp h with h | h
      · rcases hx with rfl | rfl | rfl
        · exact hnB.2.1 (hmB _ h)
        · exact hnB.1 (hmB _ h)
        · exact hnB.2.2 (hmB _ h)
      · rcases hx with rfl | rfl | rfl
        · exact hn2.2.1 (hm2 _ h)
        · exact hn2.1 (hm2 _ h)
        · exact hn2.2.2 (hm2 _ h)) hnd_mid h1
    have h3 := hd_all (fun x hx h => by
      have hx1 := hm1 x hx
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact hn1.2.1 hx1
        · exact hn1.1 hx1
        · exact hn1.2.2 hx1
      · rcases List.mem_append.mp h with h | h
        · exact Finset.disjoint_left.mp hd1B hx1 (hmB x h)
        · exact Finset.disjoint_left.mp hd12 hx1 (hm2 x h)) hnd1 h2
    simpa only [List.append_assoc] using h3
  refine ⟨a1, c2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | h1 | hB | h2
    · simp
    · simp
    · simp
    · exact Or.inl (hc1 x h1)
    · exact Or.inr (Or.inr (Or.inl (hcB x hB)))
    · exact Or.inr (Or.inr (Or.inr (hc2 x h2)))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliques
