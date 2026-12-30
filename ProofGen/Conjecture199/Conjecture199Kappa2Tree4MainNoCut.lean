import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4R4

/-!
# WOWII Conjecture 199 — A.1: `2`-Cut vs `3`-Connected Dichotomy (Module #277)

Connects the `2`-connectivity definition directly to either:
1. **`3 ≤ vertexConnectivity G`** (`3`-connected case), OR
2. An explicit **`2`-cut `{s1, s2}`** (`s1 ≠ s2`, `¬ (G.induce ({s1, s2} : Set V)ᶜ).Connected`)!

Also provides the clean wrapper **`hamPath_of_deg2_two_cut_no_U_no_D`** which
derives complete-bipartiteness `∀ a ∈ A, ∀ b ∈ B, G.Adj a b` directly from
**Module #268** (`two_cut_two_comps_priv_adj_of_nonadj`) and closes the entire
`|C1| = 1, U = ∅, D = ∅, s1 ≁ s2` case in one call to **Module #276**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4MainNoCut

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `2`-connected graph on `≥ 4` vertices is either `3`-connected or has an
explicit `2`-vertex cut `{s1, s2}` with `s1 ≠ s2`. -/
theorem three_connected_or_two_cut {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hn4 : 4 ≤ Fintype.card V) :
    3 ≤ vertexConnectivity G ∨
    ∃ s1 s2 : V, s1 ≠ s2 ∧ ¬ (G.induce ({s1, s2} : Set V)ᶜ).Connected := by
  by_cases hκ3 : 3 ≤ vertexConnectivity G
  · exact Or.inl hκ3
  · right
    have hκ_eq : vertexConnectivity G = 2 := by omega
    have hnonempty : ({k : ℕ | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce (S : Set V)ᶜ).Connected ∨ S.card = Fintype.card V - 1)}).Nonempty := by
      refine ⟨Fintype.card V - 1, ?_⟩
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
        (show Fintype.card V - 1 ≤ (Finset.univ : Finset V).card by simp [Finset.card_univ])
      exact ⟨S, hS, Or.inr hS⟩
    have hmem : 2 ∈ {k : ℕ | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce (S : Set V)ᶜ).Connected ∨ S.card = Fintype.card V - 1)} := by
      rw [← hκ_eq]
      unfold vertexConnectivity at *
      rw [ite_eq_left hG] at *
      exact Nat.sInf_mem hnonempty
    obtain ⟨S, hScard, hsep⟩ := hmem
    have hnc : ¬ (G.induce (S : Set V)ᶜ).Connected := by
      rcases hsep with h | h
      · exact h
      · omega
    obtain ⟨s1, s2, hs12, hSeq⟩ := Finset.card_eq_two.mp hScard
    refine ⟨s1, s2, hs12, ?_⟩
    have hset : ({s1, s2} : Set V) = (S : Set V) := by
      rw [hSeq]; simp
    rw [hset]; exact hnc

/-- Direct wrapper: given a `2`-cut `{s1, s2}` with `s1 ≁ s2`, `C1 = {v}`, and
`C2 = A ⊔ B` (`A = N_{C2}(s1)`, `B = N_{C2}(s2)`, disjoint, nonempty),
derives `A`–`B` completeness via **#268** and closes unconditionally via **#276**. -/
theorem hamPath_of_deg2_two_cut_no_U_no_D {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 v : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hvA : v ∉ A) (hs1A : s1 ∉ A) (hs2A : s2 ∉ A)
    (hvB : v ∉ B) (hs1B : s1 ∉ B) (hs2B : s2 ∉ B)
    (hAB_disj : Disjoint A B)
    (hdomA : ∀ a ∈ A, G.Adj s1 a)
    (hdomB : ∀ b ∈ B, G.Adj s2 b)
    (hns2A : ∀ a ∈ A, ¬ G.Adj s2 a)
    (hns1B : ∀ b ∈ B, ¬ G.Adj s1 b)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ A ∨ x ∈ B) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb =>
    two_cut_two_comps_priv_adj_of_nonadj htree hs12 hns12
      (C1 := {v}) (C2 := A ∪ B)
      (by simp [(G.ne_of_adj hvs1)]) (by simp [(G.ne_of_adj hvs2)])
      (by simp [hs1A, hs1B]) (by simp [hs2A, hs2B])
      (Finset.disjoint_singleton_left.mpr (by simp [hvA, hvB]))
      (fun x hx y _ hxy => by rw [Finset.mem_singleton.mp hx] at hxy; exact hv_nbr y hxy)
      (Finset.mem_singleton_self v) hvs1 hvs2
      (Finset.mem_union_left B ha) (hdomA a ha) (hns2A a ha)
      (Finset.mem_union_right A hb) (hdomB b hb) (hns1B b hb)
  exact hamPath_of_deg2_no_U_no_D_full htree hs12 hns12 hvs1 hvs2 hv_nbr
    hAne hBne hvA hs1A hs2A hvB hs1B hs2B hAB_disj hdomA hdomB hAB_adj hcover

end ProofGen.Conjecture199.Kappa2Tree4MainNoCut
