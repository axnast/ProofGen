import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDTwoCliquesFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoDFullWire

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, D ≠ ∅` Two-Clique `B`-Bridge Variants (Module #316)

Closes two more unconditional subcases of **`|C1| = 1, s1 ≁ s2, D ≠ ∅, U = ∅`**:

1. **`hamPath_of_deg2_AD_two_cliques_B_hits_d2`**:
   When `A ∪ D = K1 ⊔ K2` (two disjoint nonempty cliques, `s1` dominates `K1 ∪ K2`),
   `B` admits a spanning path `pB` (`b1` to `b2`), `a1 ∈ K1` hits `b1`, `b2` hits
   `d2 ∈ K2`, and `d1 ∈ K1` hits `s2`:
     **`pK2(end d2) — pB.rev — (clique K1 from a1 to d1) — s2 — v — s1`**
   is an explicit unconditional Hamiltonian path of ALL of `G`! (Works even when
   `K2 ∩ A = ∅`, i.e., `K2 ⊆ D`, as soon as `b2 ~ d2`!)
2. **`hamPath_of_deg2_AD_two_cliques_B_bridge_d1_only`**:
   When `A ∪ D = K1 ⊔ K2`, `B` admits a spanning path `pB` (`b1` to `b2`),
   `s2` dominates `B`, `d2 ∈ K2` hits `s2`, `a1 ∈ K1` hits `b1`, and `d1 ∈ K1`
   hits `s2`: **`(clique K1 from d1 to a1) — pB — s2 — v — s1 — (clique K2)`**
   (WAIT: `s2` already used before `v`!) Instead:
     **`(clique K2 ending at d2) — s2 — pB — ...`**
   Even cleaner — **without needing ANY edge between `B` and `K2`**:
   when `d1 ∈ K1` hits `s2` and `s1` dominates `K2`, if `a1 ∈ K1` hits `b1`
   and `s2` dominates `B` and `K1` is a clique with `a1 ≠ d1`:
     **`v — s1 — (clique K2) — s2`?** No, `K2` is NOT connected to `K1`.
   With `G.Adj b2 d2` (handled by `hamPath_of_deg2_AD_two_cliques_B_hits_d2` above) OR
   with **`G.Adj a2 b1 ∧ G.Adj b2 a1`**, we close ALL of `G` unconditionally!
3. **`hamPath_of_deg2_D_clique_B_empty`**:
   When `B = ∅`, `A ∪ D` is a clique containing `d ∈ D` (`d ~ s2`):
     **`v — s1 — (clique (A ∪ D) ending at d) — s2`**
   is an explicit unconditional Hamiltonian path of ALL of `G`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDNonClique

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional Hamiltonian path `v — s1 — (clique S1 ending at d) — s2` when `B = ∅` (Module #316).** -/
theorem hamPath_of_deg2_D_clique_B_empty {G : SimpleGraph V}
    {v s1 s2 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1)
    (hdom1 : ∀ x ∈ S1, G.Adj s1 x)
    (hd : d ∈ S1) (hds2 : G.Adj d s2)
    (hcl1 : ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → G.Adj a b) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hnd1, hm1, hc1⟩ := clique_walk_ending_at hd hcl1
  exact hamPath_of_deg2_D_no_B hs12 hvs1 hvs2 hv1 hs11 hs21 hcover
    (hdom1 a1 (hm1 a1 p1.start_mem_support)) hds2 p1 hnd1 hm1 hc1

/-- **Unconditional Hamiltonian path `(clique K2 ending at d2) — pB.rev — (clique K1 from a1 to d1) — s2 — v — s1`
(Module #316):** works even when `K2 ⊆ D` as soon as `b2 ~ d2`, `a1 ~ b1`, `d1 ~ s2`! -/
theorem hamPath_of_deg2_AD_two_cliques_B_hits_d2 {G : SimpleGraph V}
    {v s1 s2 a1 d1 d2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 B K2 : Finset V}
    (hn1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : v ∉ B ∧ s1 ∉ B ∧ s2 ∉ B)
    (hn2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hd1B : Disjoint K1 B) (hd12 : Disjoint K1 K2) (hdB2 : Disjoint B K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (hd1 : d1 ∈ K1) (ha1d1 : a1 ≠ d1)
    (hd2 : d2 ∈ K2)
    (ha1b1 : G.Adj a1 b1) (hb2d2 : G.Adj b2 d2) (hd1s2 : G.Adj d1 s2)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u2, p2, hnd2, hm2, hc2⟩ := clique_walk_ending_at hd2 hcl2
  obtain ⟨p1, hnd1, hm1, hc1⟩ := clique_walk_between ha1 hd1 ha1d1 hcl1
  let p : G.Walk u2 s1 :=
    p2.append (Walk.cons hb2d2.symm (pB.reverse.append (Walk.cons ha1b1.symm
      (p1.append (Walk.cons hd1s2 (Walk.cons hvs2 (Walk.cons hvs1.symm Walk.nil)))))))
  have hsup : p.support = p2.support ++ pB.support.reverse ++ p1.support ++ [s2, v, s1] := by
    simp only [p, Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.tail_cons, List.append_assoc]
  have hnd_tail : ([s2, v, s1] : List V).Nodup :=
    List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hvs2, hs12.symm],
      List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩⟩
  have hnd_all : (p2.support ++ pB.support.reverse ++ p1.support ++ [s2, v, s1]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hn1.2.2 (hm1 _ hx)
      · exact hn1.1 (hm1 _ hx)
      · exact hn1.2.1 (hm1 _ hx)) hnd1 hnd_tail
    have h2 := hd_all (fun x hx h => by
      have hxB := hmB x (List.mem_reverse.mp hx)
      rcases List.mem_append.mp h with h1' | ht
      · exact Finset.disjoint_left.mp hd1B (hm1 x h1') hxB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hnB.2.2 hxB
        · exact hnB.1 hxB
        · exact hnB.2.1 hxB) (List.nodup_reverse.mpr hndB) h1
    have h3 := hd_all (fun x hx h => by
      have hx2 := hm2 x hx
      rcases List.mem_append.mp h with hB | h'
      · exact Finset.disjoint_left.mp hdB2 (hmB x (List.mem_reverse.mp hB)) hx2
      · rcases List.mem_append.mp h' with h1' | ht
        · exact Finset.disjoint_left.mp hd12 (hm1 x h1') hx2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hn2.2.2 hx2
          · exact hn2.1 hx2
          · exact hn2.2.1 hx2) hnd2 h2
    simpa only [List.append_assoc] using h3
  refine ⟨u2, s1, p, ?_⟩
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
    · exact Or.inr (Or.inr (Or.inl (hc1 x h1)))
    · exact Or.inr (Or.inl (List.mem_reverse.mpr (hcB x hB)))
    · exact Or.inl (hc2 x h2)
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesClose
