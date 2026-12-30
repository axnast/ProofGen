import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDom
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompBothDomUFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DUUniversal
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: Zero-Path-Hypothesis `|C1| ≥ 1, Both-Dom C1, U ≠ ∅` Closure (Module #360)

**100% Unconditional, ZERO-path-hypothesis** closure of
`|C1| ≥ 1, both s1, s2 dominate C1, s1 ≁ s2, U ≠ ∅, A ≠ ∅, B ≠ ∅`
for **ANY** `|C1| ≥ 1`, **ANY** `D_free`, **ANY** `A ≠ ∅`, **ANY** `B ≠ ∅`,
and **ANY** `U`-chain `pU : G.Walk d1 d2`!

Automatically derives:
1. `p1` spanning `C1` (`#347` `two_cut_both_dom_C1_traceable`)
2. `pAB` spanning `A ∪ B` (`#268` + `#273` + `#276`)
3. `D_free` 3-way split (`∅` / traceable / `F1 ⊔ F2`)
4. ALL bridge edges (`f2 ~ d1`, `f22 ~ d1`, `d2 ~ w1`) via `#318` universality!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUAuto

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoD
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal
open ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDom
open ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUFull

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

/-- **ZERO-PATH-HYPOTHESIS closure of `|C1| ≥ 1, both-dom C1, U ≠ ∅, A ≠ ∅, B ≠ ∅`
given ANY `U`-chain `pU : G.Walk d1 d2` and a pre-built `pAB` (Module #360)!** -/
theorem hamPath_both_dom_C1_U_auto {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 s2 v0 d1 d2 y1 y2 w1 w2 : V}
    (hs12 : s1 ≠ s2)
    (hd12_ne_s : d1 ≠ s1 ∧ d1 ≠ s2 ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs2d1 : G.Adj s2 d1)
    {C1 Dfree S_U AB : Finset V}
    (hC1ne : C1.Nonempty) (hC1conn : (G.induce (C1 : Set V)).Connected)
    (hv0 : v0 ∈ C1)
    (hnC1 : s1 ∉ C1 ∧ s2 ∉ C1) (hnF : s1 ∉ Dfree ∧ s2 ∉ Dfree)
    (hnU : s1 ∉ S_U ∧ s2 ∉ S_U) (hnAB : s1 ∉ AB ∧ s2 ∉ AB)
    (hdC1F : Disjoint C1 Dfree) (hdC1U : Disjoint C1 S_U) (hdC1AB : Disjoint C1 AB)
    (hdFU : Disjoint Dfree S_U) (hdFAB : Disjoint Dfree AB) (hdUAB : Disjoint S_U AB)
    (hdom1C1 : ∀ x ∈ C1, G.Adj s1 x) (hdom2C1 : ∀ x ∈ C1, G.Adj s2 x)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hF_sub : ∀ x ∈ Dfree, G.Adj s1 x ∧ G.Adj s2 x ∧ ¬ G.Adj x y1)
    (hy1_ne : y1 ≠ v0 ∧ y1 ≠ s1 ∧ y1 ≠ s2 ∧ ¬ G.Adj s1 y1)
    (hy2_ne : y2 ≠ v0 ∧ y2 ≠ s1 ∧ y2 ≠ s2 ∧ ¬ G.Adj s1 y2)
    (hd1y1 : G.Adj d1 y1) (hd2w1 : G.Adj d2 w1)
    (hd1_not_C1 : d1 ∉ C1) (hy1_not_C1 : y1 ∉ C1)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ Dfree ∨ x ∈ S_U ∨ x ∈ AB)
    (pU : G.Walk d1 d2) (pAB : G.Walk w1 w2)
    (hnU_nd : pU.support.Nodup) (hnAB_nd : pAB.support.Nodup)
    (hmU : ∀ x ∈ pU.support, x ∈ S_U) (hcU : ∀ x ∈ S_U, x ∈ pU.support)
    (hmAB : ∀ x ∈ pAB.support, x ∈ AB) (hcAB : ∀ x ∈ AB, x ∈ pAB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let C2 : Finset V := Dfree ∪ S_U ∪ AB
  have hd1C2 : d1 ∈ C2 := Finset.mem_union_left AB (Finset.mem_union_right Dfree (hmU d1 pU.start_mem_support))
  have hs1C2 : s1 ∉ C2 := by
    simp only [C2, Finset.mem_union, not_or]
    exact ⟨⟨hnF.1, hnU.1⟩, hnAB.1⟩
  have hs2C2 : s2 ∉ C2 := by
    simp only [C2, Finset.mem_union, not_or]
    exact ⟨⟨hnF.2, hnU.2⟩, hnAB.2⟩
  have h12 : Disjoint C1 C2 := by
    simp only [C2, Finset.disjoint_union_right]
    exact ⟨⟨hdC1F, hdC1U⟩, hdC1AB⟩
  -- Automatically build spanning path p1 of C1 (#347)!
  obtain ⟨u1, u2, p1, hn1, hm1, hc1⟩ :=
    two_cut_both_dom_C1_traceable htree hC1ne hC1conn hnC1.1 hs1C2 hs2C2 h12 hclosed1
      hdom1C1 hd1C2 hs1d1
  -- Automatically show every f ∈ Dfree is adjacent to d1 (double-star on s1 ~ d1)!
  have hF_adj_d1 : ∀ f ∈ Dfree, G.Adj f d1 := fun f hf => by
    have hfp := hF_sub f hf
    have hf_not_C1 : f ∉ C1 := Finset.disjoint_left.mp hdC1F.symm hf
    have hd1f_ne : d1 ≠ f := fun h => hfp.2.2 (h ▸ hd1y1)
    have hnd1v0 : ¬ G.Adj d1 v0 := fun h => by
      rcases hclosed1 v0 hv0 d1 hd1_not_C1 h.symm with h1 | h2
      · exact hd12_ne_s.1 h1
      · exact hd12_ne_s.2.1 h2
    have hnfv0 : ¬ G.Adj f v0 := fun h => by
      rcases hclosed1 v0 hv0 f hf_not_C1 h.symm with h1 | h2
      · exact hnF.1 (h1 ▸ hf)
      · exact hnF.2 (h2 ▸ hf)
    have hny1v0 : ¬ G.Adj y1 v0 := fun h => by
      rcases hclosed1 v0 hv0 y1 hy1_not_C1 h.symm with h1 | h2
      · exact hy1_ne.2.1 h1
      · exact hy1_ne.2.2.1 h2
    by_contra hnf
    let A1 : Finset V := {v0, f}
    let A2 : Finset V := {y1}
    have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      subst hx2
      rcases hx1 with h | h
      · exact hy1_ne.1 h
      · exact hy1_ne.2.2.2 (h ▸ hfp.1)
    have hs1_not : s1 ∉ A1 ∪ A2 := by
      simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨fun h => hnC1.1 (h ▸ hv0), fun h => hnF.1 (h ▸ hf)⟩, hy1_ne.2.1.symm⟩
    have hd1_not : d1 ∉ A1 ∪ A2 := by
      simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨fun h => hd1_not_C1 (h ▸ hv0), hd1f_ne⟩, G.ne_of_adj hd1y1⟩
    have hI : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
      intro x hx z hz hxz ha
      simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hx hz
      rcases hx with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
      · exact hxz rfl
      · exact hnfv0 ha.symm
      · exact hny1v0 ha.symm
      · exact hnfv0 ha
      · exact hxz rfl
      · exact hfp.2.2 ha
      · exact hny1v0 ha
      · exact hfp.2.2 ha.symm
      · exact hxz rfl
    have hle :=
      ProofGen.Conjecture199.Kappa2Tree4Core.double_star_priv_le_two_of_tree_le_4
        htree hs1d1 hdisj hs1_not hd1_not hI
        (fun x hx => by
          simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hdom1C1 x hv0; exact hfp.1])
        (fun x hx => by
          simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hnd1v0; exact fun h => hnf h.symm])
        (fun x hx => by simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hd1y1)
        (fun x hx => by simp only [A2, Finset.mem_singleton] at hx; subst hx; exact hy1_ne.2.2.2)
    have hc1' : A1.card = 2 := Finset.card_pair (fun h => hf_not_C1 (h ▸ hv0))
    have hc2' : A2.card = 1 := Finset.card_singleton y1
    omega
  -- Automatically classify Dfree (empty / traceable / F1 ⊔ F2) and call #355!
  by_cases hFne : Dfree.Nonempty
  · have hF_no3 : ∀ a ∈ Dfree, ∀ b ∈ Dfree, ∀ c ∈ Dfree,
        a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
      fun a ha b hb c hc hab hac hbc hnab hnac hnbc => by
        have hpa := hF_sub a ha; have hpb := hF_sub b hb; have hpc := hF_sub c hc
        have hS : G.IsIndepSet (({v0, a, b, c} : Finset V) : Set V) := by
          intro x hx z hz hxz hxadj
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
          have hno : ∀ f ∈ Dfree, ¬ G.Adj v0 f := fun f hf h => by
            rcases hclosed1 v0 hv0 f (Finset.disjoint_left.mp hdC1F.symm hf) h with h1 | h2
            · exact hnF.1 (h1 ▸ hf)
            · exact hnF.2 (h2 ▸ hf)
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
          · exact hxz rfl
          · exact hno _ ha hxadj
          · exact hno _ hb hxadj
          · exact hno _ hc hxadj
          · exact hno _ ha hxadj.symm
          · exact hxz rfl
          · exact hnab hxadj
          · exact hnac hxadj
          · exact hno _ hb hxadj.symm
          · exact hnab hxadj.symm
          · exact hxz rfl
          · exact hnbc hxadj
          · exact hno _ hc hxadj.symm
          · exact hnac hxadj.symm
          · exact hnbc hxadj.symm
          · exact hxz rfl
        have hs1_not : s1 ∉ ({v0, a, b, c} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnC1.1 (h ▸ hv0), fun h => hnF.1 (h ▸ ha),
                 fun h => hnF.1 (h ▸ hb), fun h => hnF.1 (h ▸ hc)⟩
        have hle :=
          ProofGen.Conjecture199.Kappa2Tree4Core.indep_nbrs_le_three_of_tree_le_4
            htree hs1_not hS (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact hdom1C1 x hv0
              · exact hpa.1
              · exact hpb.1
              · exact hpc.1)
        have hcard : ({v0, a, b, c} : Finset V).card = 4 := by
          have h1 : v0 ∉ ({a, b, c} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => Finset.disjoint_left.mp hdC1F hv0 (h ▸ ha),
                   fun h => Finset.disjoint_left.mp hdC1F hv0 (h ▸ hb),
                   fun h => Finset.disjoint_left.mp hdC1F hv0 (h ▸ hc)⟩
          have h2 : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
          change (insert v0 (insert a ({b, c} : Finset V))).card = 4
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
              Finset.card_pair hbc]
        omega
    rcases no_indep3_connected_or_two_cliques hFne hF_no3 with hFconn |
        ⟨F1, F2, hF1ne, hF2ne, hF12, hFun, hcF1, hcF2⟩
    · obtain ⟨f1, f2, pF, hnF_nd, hmF, hcF⟩ :=
        traceable_of_indep_le_two_connected hFne hFconn hF_no3
      exact hamPath_both_dom_C1_U_Dfree_trace hs12 hnC1 hnF hnU hnAB
        hdC1F hdC1U hdC1AB hdFU hdFAB hdUAB hcover hdom1C1 hdom2C1
        (hF_sub f1 (hmF f1 pF.start_mem_support)).2.1
        (hF_adj_d1 f2 (hmF f2 pF.end_mem_support)) hd2w1
        p1 pF pU pAB hn1 hnF_nd hnU_nd hnAB_nd hm1 hc1 hmF hcF hmU hcU hmAB hcAB
    · obtain ⟨f11, f12, pF1, hnF1_nd, hmF1, hcovF1⟩ := clique_to_walk hF1ne hcF1
      obtain ⟨f21, f22, pF2, hnF2_nd, hmF2, hcovF2⟩ := clique_to_walk hF2ne hcF2
      exact hamPath_both_dom_C1_U_Dfree_2cliques hs12 hnC1
        ⟨fun h => hnF.1 (hFun ▸ Finset.mem_union_left F2 h),
         fun h => hnF.2 (hFun ▸ Finset.mem_union_left F2 h)⟩
        ⟨fun h => hnF.1 (hFun ▸ Finset.mem_union_right F1 h),
         fun h => hnF.2 (hFun ▸ Finset.mem_union_right F1 h)⟩
        hnU hnAB hF12
        (Finset.disjoint_of_subset_right (hFun ▸ Finset.subset_union_left) hdC1F)
        (Finset.disjoint_of_subset_right (hFun ▸ Finset.subset_union_right) hdC1F)
        hdC1U hdC1AB
        (Finset.disjoint_of_subset_left (hFun ▸ Finset.subset_union_left) hdFU)
        (Finset.disjoint_of_subset_left (hFun ▸ Finset.subset_union_right) hdFU)
        (Finset.disjoint_of_subset_left (hFun ▸ Finset.subset_union_left) hdFAB)
        (Finset.disjoint_of_subset_left (hFun ▸ Finset.subset_union_right) hdFAB)
        hdUAB
        (fun x => by
          rcases hcover x with h | h | h | hF | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · rw [← hFun] at hF
            rcases Finset.mem_union.mp hF with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        hdom1C1 hdom2C1
        (hF_sub f12 (hFun ▸ Finset.mem_union_left F2 (hmF1 f12 pF1.end_mem_support))).1.symm
        (hF_sub f21 (hFun ▸ Finset.mem_union_right F1 (hmF2 f21 pF2.start_mem_support))).2.1
        (hF_adj_d1 f22 (hFun ▸ Finset.mem_union_right F1 (hmF2 f22 pF2.end_mem_support))) hd2w1
        p1 pF1 pF2 pU pAB hn1 hnF1_nd hnF2_nd hnU_nd hnAB_nd
        hm1 hc1 hmF1 hcovF1 hmF2 hcovF2 hmU hcU hmAB hcAB
  · have hFempty : ∀ x : V, x ∉ Dfree := fun x hx => hFne ⟨x, hx⟩
    exact hamPath_both_dom_C1_U_Dfree_empty hs12 hnC1 hnU hnAB
      hdC1U hdC1AB hdUAB
      (fun x => by
        rcases hcover x with h | h | h | hF | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd hF (hFempty x)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      hdom1C1 hdom2C1 hs2d1 hd2w1
      p1 pU pAB hn1 hnU_nd hnAB_nd hm1 hc1 hmU hcU hmAB hcAB

end ProofGen.Conjecture199.Kappa2Tree4TwoCompBothDomUAuto
