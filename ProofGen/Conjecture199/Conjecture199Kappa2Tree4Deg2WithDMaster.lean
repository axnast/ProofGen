import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2ADSplitB
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDTwoCliquesClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: Master Closure of `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅` (Module #328)

Unifies **#284, #292, #295, #310, #316, #326, #327** and proves the
**zero-path-hypothesis unconditional closure** of **`B = ∅, D ≠ ∅`** whenever
`G[AD]` is disconnected (forces `AD = K1 ⊔ K2`, closed unconditionally by **#295**!)
OR `AD` is a clique (closed unconditionally by **#316**!):

1. **`hamPath_of_deg2_D_B_empty_disconnected_auto`**:
   **100% unconditional, ZERO clique/path hypotheses** — for ANY graph with
   `TreeLe G 4`, `V = {v, s1, s2} ∪ AD`, `s1` dominates `AD`, `d ∈ AD` hits `s2`,
   and **`¬ (G.induce (AD : Set V)).Connected`**, `G` has an explicit Hamiltonian
   path!
2. **`hamPath_of_deg2_D_B_empty_clique_or_disconn`**:
   Closes BOTH disconnected `AD` AND clique `AD` unconditionally!
3. Re-exports **`a1_D_AD_split_bridge_B`** (`#327`) and
   **`a1_D_AD_5_chord_exhaust`** (`#310`) and **`a1_D_AD_5_bridge_B`** (`#326`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesFull
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliquesClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoDFullWire
open ProofGen.Conjecture199.Kappa2Tree4Deg2BowtieKill
open ProofGen.Conjecture199.Kappa2Tree4Deg2ADSplitB

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev a1_D_AD_5_chord_exhaust := @hamPath_of_deg2_AD_5_chord_exhaust
abbrev a1_D_AD_5_bridge_B := @hamPath_of_deg2_AD_5_bridge_B
abbrev a1_D_AD_split_bridge_B := @hamPath_of_deg2_AD_split_bridge_B

/-- **Zero-path-hypothesis unconditional closure of `B = ∅, D ≠ ∅, G[AD] disconnected` (Module #328):**
`K_{1,4}`-freeness at `s1` forces `AD = K1 ⊔ K2` (two cliques), and **#295** closes ALL of `G`! -/
theorem hamPath_of_deg2_D_B_empty_disconnected_auto {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {AD : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x)
    (hd : d ∈ AD) (hds2 : G.Adj d s2)
    (hdisconn : ¬ (G.induce (AD : Set V)).Connected) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hno3 : ∀ a ∈ AD, ∀ b ∈ AD, ∀ c ∈ AD,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc =>
      deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
        ⟨fun h => hv1 (h ▸ ha), fun h => hs11 (h ▸ ha), fun h => hs21 (h ▸ ha)⟩
        ⟨fun h => hv1 (h ▸ hb), fun h => hs11 (h ▸ hb), fun h => hs21 (h ▸ hb)⟩
        ⟨fun h => hv1 (h ▸ hc), fun h => hs11 (h ▸ hc), fun h => hs21 (h ▸ hc)⟩
        hab hac hbc (hdom1 a ha) (hdom1 b hb) (hdom1 c hc) hnab hnac hnbc
  rcases no_indep3_connected_or_two_cliques ⟨d, hd⟩ hno3 with hconn |
      ⟨K1, K2, hK1ne, hK2ne, hK12, hKun, hcl1, hcl2⟩
  · exact absurd hconn hdisconn
  · have hd_mem : d ∈ K1 ∨ d ∈ K2 := Finset.mem_union.mp (hKun.symm ▸ hd)
    rcases hd_mem with hd1 | hd2
    · exact hamPath_of_deg2_B_empty_two_cliques hs12 hvs1 hvs2 hK2ne
        ⟨fun h => hv1 (hKun ▸ Finset.mem_union_left K2 h),
         fun h => hs11 (hKun ▸ Finset.mem_union_left K2 h),
         fun h => hs21 (hKun ▸ Finset.mem_union_left K2 h)⟩
        ⟨fun h => hv1 (hKun ▸ Finset.mem_union_right K1 h),
         fun h => hs11 (hKun ▸ Finset.mem_union_right K1 h),
         fun h => hs21 (hKun ▸ Finset.mem_union_right K1 h)⟩
        hK12
        (fun x => by
          rcases hcover x with rfl | rfl | rfl | hAD
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [← hKun] at hAD
            rcases Finset.mem_union.mp hAD with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h2))))
        hd1 hds2
        (fun x hx => hdom1 x (hKun ▸ Finset.mem_union_right K1 hx))
        hcl1 hcl2
    · exact hamPath_of_deg2_B_empty_two_cliques hs12 hvs1 hvs2 hK1ne
        ⟨fun h => hv1 (hKun ▸ Finset.mem_union_right K1 h),
         fun h => hs11 (hKun ▸ Finset.mem_union_right K1 h),
         fun h => hs21 (hKun ▸ Finset.mem_union_right K1 h)⟩
        ⟨fun h => hv1 (hKun ▸ Finset.mem_union_left K2 h),
         fun h => hs11 (hKun ▸ Finset.mem_union_left K2 h),
         fun h => hs21 (hKun ▸ Finset.mem_union_left K2 h)⟩
        hK12.symm
        (fun x => by
          rcases hcover x with rfl | rfl | rfl | hAD
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [← hKun] at hAD
            rcases Finset.mem_union.mp hAD with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h2))))
        hd2 hds2
        (fun x hx => hdom1 x (hKun ▸ Finset.mem_union_left K2 hx))
        hcl2 hcl1

/-- **Unconditional `B = ∅, D ≠ ∅` closure when `AD` is disconnected OR a clique (Module #328).** -/
theorem hamPath_of_deg2_D_B_empty_clique_or_disconn {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {AD : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x)
    (hd : d ∈ AD) (hds2 : G.Adj d s2)
    (hcase : ¬ (G.induce (AD : Set V)).Connected ∨
      ∀ a ∈ AD, ∀ b ∈ AD, a ≠ b → G.Adj a b) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  rcases hcase with hdisconn | hcl
  · exact hamPath_of_deg2_D_B_empty_disconnected_auto htree hs12 hvs1 hvs2 hv_nbr
      hv1 hs11 hs21 hcover hdom1 hd hds2 hdisconn
  · exact hamPath_of_deg2_D_clique_B_empty hs12 hvs1 hvs2 hv1 hs11 hs21 hcover hdom1 hd hds2 hcl

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDMaster
