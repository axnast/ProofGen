import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameP5

/-!
# WOWII Conjecture 199 — A.1: Zero-Path-Hypothesis Closure of `|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}` (Module #324)

**100% Unconditional, ZERO-path-hypothesis closure** of the entire
`|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}, A ≠ ∅, B ≠ ∅` branch of A.1!

Automatically derives:
- `d1 — pK — d2` from **#317** (`deg2_U_component_two_D_dom_path`)
- `A`–`B` completeness from **#268** (`two_cut_two_comps_priv_adj_of_nonadj`)
- `A`'s traceable-or-2-clique decomposition from **#273** + **#276**
- `B`'s traceable-or-2-clique decomposition from **#273** + **#276**
- And feeds EVERYTHING directly into **#323** (`hamPath_of_deg2_U_master_all_four`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UAutoDecomp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2UClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2UMaster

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

private lemma clique_to_walk {G : SimpleGraph V} {C : Finset V}
    (hCne : C.Nonempty) (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ C) ∧ (∀ x ∈ C, x ∈ p.support) := by
  have hL : C.toList ≠ [] := by simp [hCne.ne_empty]
  obtain ⟨p, hp⟩ := list_clique_walk C.toList hL (Finset.nodup_toList C)
    (fun a ha b hb hab => hcl a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
  exact ⟨_, _, p, by rw [hp]; exact Finset.nodup_toList C,
    fun x hx => Finset.mem_toList.mp (hp ▸ hx),
    fun x hx => by rw [hp]; exact Finset.mem_toList.mpr hx⟩

private lemma decomp_of_no_indep3 {G : SimpleGraph V} {S : Finset V}
    (hSne : S.Nonempty)
    (hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    (∃ a1 a2 : V, ∃ p : G.Walk a1 a2,
        p.support.Nodup ∧ (∀ x ∈ p.support, x ∈ S) ∧ (∀ x ∈ S, x ∈ p.support)) ∨
    (∃ (S1 S2 : Finset V) (a11 a12 a21 a22 : V) (p1 : G.Walk a11 a12) (p2 : G.Walk a21 a22),
      Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧ p1.support.Nodup ∧ p2.support.Nodup ∧
      (∀ x ∈ p1.support, x ∈ S1) ∧ (∀ x ∈ S1, x ∈ p1.support) ∧
      (∀ x ∈ p2.support, x ∈ S2) ∧ (∀ x ∈ S2, x ∈ p2.support)) := by
  rcases no_indep3_connected_or_two_cliques hSne hno3 with hconn |
      ⟨S1, S2, hS1ne, hS2ne, hS12, hSun, hcl1, hcl2⟩
  · exact Or.inl (traceable_of_indep_le_two_connected hSne hconn hno3)
  · obtain ⟨a11, a12, p1, hn1, hm1, hc1⟩ := clique_to_walk hS1ne hcl1
    obtain ⟨a21, a22, p2, hn2, hm2, hc2⟩ := clique_to_walk hS2ne hcl2
    exact Or.inr ⟨S1, S2, a11, a12, a21, a22, p1, p2, hS12, hSun,
      hn1, hn2, hm1, hc1, hm2, hc2⟩

/-- **ZERO-PATH-HYPOTHESIS unconditional closure of `|C1| = 1, s1 ≁ s2, U = K, D = {d1, d2}, A ≠ ∅, B ≠ ∅`
(Module #324)!** -/
theorem hamPath_of_deg2_U_auto_full {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 y1 y2 : V}
    (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2) (hd12 : d1 ≠ d2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    (hs1d2 : G.Adj s1 d2) (hs2d2 : G.Adj s2 d2)
    {A B K : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty) (hKne : K.Nonempty)
    (hK_conn : (G.induce (K : Set V)).Connected)
    (hA_sub : ∀ x ∈ A, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hB_sub : ∀ x ∈ B, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ G.Adj s2 x ∧ ¬ G.Adj s1 x)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x ∧ ¬ G.Adj s2 x)
    (hAB_disj : Disjoint A B) (hAK_disj : Disjoint A K) (hBK_disj : Disjoint B K)
    (hd1_not : d1 ∉ A ∧ d1 ∉ B ∧ d1 ∉ K) (hd2_not : d2 ∉ A ∧ d2 ∉ B ∧ d2 ∉ K)
    (hcover : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨ x = d1 ∨ x = d2 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ K)
    (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let C2 : Finset V := A ∪ B ∪ K ∪ {d1, d2}
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb => by
    have ha_p := hA_sub a ha
    have hb_p := hB_sub b hb
    exact two_cut_two_comps_priv_adj_of_nonadj htree hs12 hns12
      (C1 := {v}) (C2 := C2)
      (by simp [(G.ne_of_adj hvs1)]) (by simp [(G.ne_of_adj hvs2)])
      (by simp [C2, hd1_ne.2.1.symm, hd2_ne.2.1.symm,
        show s1 ∉ A from fun h => (hA_sub s1 h).2.1 rfl,
        show s1 ∉ B from fun h => (hB_sub s1 h).2.1 rfl,
        show s1 ∉ K from fun h => (hK_sub s1 h).2.1 rfl])
      (by simp [C2, hd1_ne.2.2.symm, hd2_ne.2.2.symm,
        show s2 ∉ A from fun h => (hA_sub s2 h).2.2.1 rfl,
        show s2 ∉ B from fun h => (hB_sub s2 h).2.2.1 rfl,
        show s2 ∉ K from fun h => (hK_sub s2 h).2.2.1 rfl])
      (Finset.disjoint_singleton_left.mpr (by
        simp [C2, hd1_ne.1.symm, hd2_ne.1.symm,
          show v ∉ A from fun h => (hA_sub v h).1 rfl,
          show v ∉ B from fun h => (hB_sub v h).1 rfl,
          show v ∉ K from fun h => (hK_sub v h).1 rfl]))
      (fun x hx y _ hxy => by rw [Finset.mem_singleton.mp hx] at hxy; exact hv_nbr y hxy)
      (Finset.mem_singleton_self v) hvs1 hvs2
      (by simp [C2, ha]) ha_p.2.2.2.1 ha_p.2.2.2.2
      (by simp [C2, hb]) hb_p.2.2.2.1 hb_p.2.2.2.2
  have hA_no3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      have ha' := hA_sub a ha; have hb' := hA_sub b hb; have hc' := hA_sub c hc
      exact deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
        ⟨ha'.1, ha'.2.1, ha'.2.2.1⟩ ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩ ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩
        hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
  have hB_no3 : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
      have ha' := hB_sub a ha; have hb' := hB_sub b hb; have hc' := hB_sub c hc
      exact deg2_no_indep3_in_s1_nbrs htree (fun w hw => (hv_nbr w hw).symm) hvs2
        ⟨ha'.1, ha'.2.2.1, ha'.2.1⟩ ⟨hb'.1, hb'.2.2.1, hb'.2.1⟩ ⟨hc'.1, hc'.2.2.1, hc'.2.1⟩
        hab hac hbc ha'.2.2.2.1 hb'.2.2.2.1 hc'.2.2.2.1 hnab hnac hnbc
  obtain ⟨pM, hnM, hM_sub, hM_cov⟩ :=
    deg2_U_component_two_D_dom_path htree hv_nbr hvs1 hd12 hd1_ne hd2_ne hs1d1 hs1d2
      hKne hd1_not.2.2 hd2_not.2.2
      (fun x hx => ⟨(hK_sub x hx).1, (hK_sub x hx).2.1, (hK_sub x hx).2.2.1, (hK_sub x hx).2.2.2.1⟩)
      hK_conn hy1 hd1y1 hy2 hd2y2
  exact hamPath_of_deg2_U_master_all_four htree hs12 hns12 hvs1 hvs2 hv_nbr
    hd1_ne hd2_ne hs1d1 hs2d1 hs1d2 hs2d2 hA_sub hB_sub hK_sub
    hAB_adj hAB_disj hAK_disj hBK_disj hd1_not hd2_not hcover
    hy1 hd1y1 hy2 hd2y2 pM hnM hM_sub hM_cov
    (decomp_of_no_indep3 hAne hA_no3)
    (decomp_of_no_indep3 hBne hB_no3)

end ProofGen.Conjecture199.Kappa2Tree4Deg2UAutoDecomp
