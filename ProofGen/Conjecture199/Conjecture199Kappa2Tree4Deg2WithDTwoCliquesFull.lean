import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDNonClique
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoD

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, U = ∅, D ≠ ∅, B = ∅` Two-Clique Splice (Module #295)

1. **`hamPath_of_deg2_B_empty_two_cliques`**:
   When `V = {v, s1, s2} ∪ K1 ∪ K2` (pairwise disjoint), `v ~ s1, s2`, `s1`
   dominates `K2`, `K1` is a nonempty clique containing `d1 ~ s2`, and `K2` is a
   nonempty clique:
     **`(clique K1 ending at d1) — s2 — v — s1 — (clique K2)`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`** (NO edges
   between `K1` and `K2` needed!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithD
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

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

/-- **`(clique K1 ending at d1) — s2 — v — s1 — (clique K2)` (Module #295):**
No edges between `K1` and `K2` are required! -/
theorem hamPath_of_deg2_B_empty_two_cliques {G : SimpleGraph V}
    {v s1 s2 d1 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 K2 : Finset V} (hK2ne : K2.Nonempty)
    (hn1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1)
    (hn2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hd12 : Disjoint K1 K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ K1 ∨ x ∈ K2)
    (hd1 : d1 ∈ K1) (hd1s2 : G.Adj d1 s2)
    (hdom2 : ∀ x ∈ K2, G.Adj s1 x)
    (hcl1 : ∀ a ∈ K1, ∀ b ∈ K1, a ≠ b → G.Adj a b)
    (hcl2 : ∀ a ∈ K2, ∀ b ∈ K2, a ≠ b → G.Adj a b) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hnd1, hm1, hc1⟩ := clique_walk_ending_at hd1 hcl1
  have hL2 : K2.toList ≠ [] := by simp [hK2ne.ne_empty]
  obtain ⟨p2, hp2⟩ := list_clique_walk K2.toList hL2 (Finset.nodup_toList K2)
    (fun a ha b hb hab => hcl2 a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  exact hamPath_p1_s1_v_s2_p2 hs12.symm hvs2 hvs1
    hn1.1 hn1.2.2 hn1.2.1 hn2.1 hn2.2.2 hn2.2.1
    hd12
    (fun x => by
      rcases hcover x with rfl | rfl | rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h2))))
    p1 p2 hnd1 (by rw [hp2]; exact Finset.nodup_toList K2)
    hm1 (fun x hx => Finset.mem_toList.mp (hp2 ▸ hx))
    hc1 (fun x hx => by rw [hp2]; exact Finset.mem_toList.mpr hx)
    hd1s2 (hdom2 _ (Finset.mem_toList.mp (List.head_mem hL2)))

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesFull
