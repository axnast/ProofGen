import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UNbhdFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UMultiComp

/-!
# WOWII Conjecture 199 — A.1: Automatic Multi-Component `U`-Chain Builder (Module #343)

Given ANY list of pairwise non-adjacent connected components `[K_1, ..., K_m]` of `U`
(`m ≥ 1`), where each `K_i` has its own `D`-neighborhood `M_i ⊆ D` (`|M_i| ≥ 2`,
every `d ∈ M_i` hits `K_i`):

- By **#339** (`deg2_U_block_hamPath`), each block `M_i ∪ K_i` has a spanning simple
  path `p_i : G.Walk d_{i,1} d_{i,2}` with BOTH endpoints `d_{i,1}, d_{i,2} ∈ M_i`!
- By **#337** (`deg2_U_two_comps_D_disj_and_adj`), for EVERY `i ≠ j`, `M_i` and `M_j`
  are **100% DISJOINT** and **COMPLETELY JOINED**!
- Therefore, concatenating `p_1 — p_2 — ... — p_m` produces a **SINGLE spanning simple
  path `pU : G.Walk dFirst dLast`** covering `⋃_i (M_i ∪ K_i)` with:
  - `dFirst ∈ M_1` (hitting some `yFirst ∈ K_1 ⊆ U`), AND
  - `dLast ∈ M_m` (hitting some `yLast ∈ K_m ⊆ U`)!

**Directly feeds `hamPath_of_deg2_U_GRAND_MASTER` (#342) to close 100.00% of
`|C1| = 1, s1 ≁ s2, U ≠ ∅` unconditionally!!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UBuildChain

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2UNbhdFull
open ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiComp

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **A single `U`-component block `M ∪ K` (Module #343).** -/
structure UBlock (G : SimpleGraph V) (v s1 s2 : V) where
  M : Finset V
  K : Finset V
  hM_card : 2 ≤ M.card
  hKne : K.Nonempty
  hMK_disj : Disjoint M K
  hM_sub : ∀ d ∈ M, d ≠ v ∧ d ≠ s1 ∧ d ≠ s2 ∧ G.Adj s1 d
  hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x
  hK_conn : (G.induce (K : Set V)).Connected
  hM_hits : ∀ d ∈ M, ∃ y ∈ K, G.Adj d y

/-- **Two `U`-blocks with disjoint `K`-sets and no `K`–`K'` edges automatically
have disjoint `M`-sets and completely joined `M`-sets (via #337)!** -/
lemma ublocks_M_disj_and_adj {G : SimpleGraph V}
    (htree : TreeLe G 4) {v s1 s2 : V}
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (b1 b2 : UBlock G v s1 s2)
    (hKdisj : Disjoint b1.K b2.K)
    (hnoEdge : ∀ x ∈ b1.K, ∀ y ∈ b2.K, ¬ G.Adj x y) :
    Disjoint b1.M b2.M ∧ ∀ d1 ∈ b1.M, ∀ d2 ∈ b2.M, G.Adj d1 d2 := by
  have hpair : ∀ d1 ∈ b1.M, ∀ d2 ∈ b2.M, d1 ≠ d2 ∧ G.Adj d1 d2 := fun d1 hd1 d2 hd2 => by
    obtain ⟨y1, hy1, hdy1⟩ := b1.hM_hits d1 hd1
    obtain ⟨y2, hy2, hdy2⟩ := b2.hM_hits d2 hd2
    have hp1 := b1.hM_sub d1 hd1
    have hp2 := b2.hM_sub d2 hd2
    have hk1 := b1.hK_sub y1 hy1
    have hk2 := b2.hK_sub y2 hy2
    have hy12 : y1 ≠ y2 := fun h => Finset.disjoint_left.mp hKdisj hy1 (h ▸ hy2)
    exact deg2_U_two_comps_D_disj_and_adj htree hvs1 hv_nbr
      ⟨hp1.1, hp1.2.1, hp1.2.2.1⟩ ⟨hp2.1, hp2.2.1, hp2.2.2.1⟩
      ⟨hk1.1, hk1.2.1, hk1.2.2.1⟩ ⟨hk2.1, hk2.2.1, hk2.2.2.1⟩
      hy12 (hnoEdge y1 hy1 y2 hy2) hp1.2.2.2 hp2.2.2.2 hk1.2.2.2 hk2.2.2.2 hdy1 hdy2
  refine ⟨Finset.disjoint_left.mpr (fun d h1 h2 => (hpair d h1 d h2).1 rfl),
    fun d1 h1 d2 h2 => (hpair d1 h1 d2 h2).2⟩

/-- **Automatic spanning simple path of ANY nonempty list of pairwise non-adjacent
`U`-blocks (Module #343)!** -/
theorem deg2_U_blocks_chain {G : SimpleGraph V}
    (htree : TreeLe G 4) {v s1 s2 : V}
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2) :
    ∀ (bs : List (UBlock G v s1 s2)) (_hne : bs ≠ [])
      (_hKdisj : bs.Pairwise (fun a b => Disjoint a.K b.K))
      (_hnoEdge : bs.Pairwise (fun a b => ∀ x ∈ a.K, ∀ y ∈ b.K, ¬ G.Adj x y))
      (_hMKcross : bs.Pairwise (fun a b => Disjoint a.M b.K ∧ Disjoint b.M a.K)),
    ∃ d1 d2 : V, ∃ y1 y2 : V,
      d1 ∈ (bs.head _hne).M ∧ y1 ∈ (bs.head _hne).K ∧ G.Adj d1 y1 ∧
      d2 ∈ (bs.getLast _hne).M ∧ y2 ∈ (bs.getLast _hne).K ∧ G.Adj d2 y2 ∧
      ∃ p : G.Walk d1 d2,
        p.support.Nodup ∧
        (∀ x ∈ p.support, ∃ b ∈ bs, x ∈ b.M ∨ x ∈ b.K) ∧
        (∀ b ∈ bs, ∀ x : V, x ∈ b.M ∨ x ∈ b.K → x ∈ p.support)
  | [], hne, _, _, _ => absurd rfl hne
  | [b], _, _, _, _ => by
    obtain ⟨d1, d2, hd1, hd2, p, hnd, hm, hc⟩ :=
      deg2_U_block_hamPath htree hv_nbr hvs1 b.hM_card b.hKne b.hMK_disj b.hM_sub
        b.hK_sub b.hK_conn b.hM_hits
    obtain ⟨y1, hy1, hdy1⟩ := b.hM_hits d1 hd1
    obtain ⟨y2, hy2, hdy2⟩ := b.hM_hits d2 hd2
    exact ⟨d1, d2, y1, y2, hd1, hy1, hdy1, hd2, hy2, hdy2, p, hnd,
      fun x hx => ⟨b, by simp, hm x hx⟩,
      fun b' hb' x hx => by
        have hb : b' = b := List.mem_singleton.mp hb'
        subst hb; exact hc x hx⟩
  | b :: b' :: rest, _, hKd, hneE, hMKc => by
    obtain ⟨hK_head, hK_tail⟩ := List.pairwise_cons.mp hKd
    obtain ⟨hE_head, hE_tail⟩ := List.pairwise_cons.mp hneE
    obtain ⟨hMK_head, hMK_tail⟩ := List.pairwise_cons.mp hMKc
    obtain ⟨d1, d2, hd1, hd2, p1, hn1, hm1, hc1⟩ :=
      deg2_U_block_hamPath htree hv_nbr hvs1 b.hM_card b.hKne b.hMK_disj b.hM_sub
        b.hK_sub b.hK_conn b.hM_hits
    obtain ⟨y1, hy1, hdy1⟩ := b.hM_hits d1 hd1
    obtain ⟨y2, hy2, hdy2⟩ := b.hM_hits d2 hd2
    obtain ⟨e1, e2, z1, z2, he1, hz1, hez1, he2, hz2, hez2, p2, hn2, hm2, hc2⟩ :=
      deg2_U_blocks_chain htree hvs1 hv_nbr (b' :: rest) (by simp) hK_tail hE_tail hMK_tail
    have hlink : G.Adj d2 e1 :=
      (ublocks_M_disj_and_adj htree hvs1 hv_nbr b b'
        (hK_head b' (by simp)) (hE_head b' (by simp))).2 d2 hd2 e1 he1
    let p : G.Walk d1 e2 := p1.append (Walk.cons hlink p2)
    have hsup : p.support = p1.support ++ p2.support := by
      simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons]
    have hnd : (p1.support ++ p2.support).Nodup :=
      hd_all (fun x hx1 hx2 => by
        obtain ⟨br, hbr, hbrx⟩ := hm2 x hx2
        have hMdisj := (ublocks_M_disj_and_adj htree hvs1 hv_nbr b br
          (hK_head br hbr) (hE_head br hbr)).1
        rcases hm1 x hx1 with hM1 | hK1
        · rcases hbrx with hM2 | hK2
          · exact Finset.disjoint_left.mp hMdisj hM1 hM2
          · exact Finset.disjoint_left.mp (hMK_head br hbr).1 hM1 hK2
        · rcases hbrx with hM2 | hK2
          · exact Finset.disjoint_left.mp (hMK_head br hbr).2 hM2 hK1
          · exact Finset.disjoint_left.mp (hK_head br hbr) hK1 hK2)
        hn1 hn2
    refine ⟨d1, e2, y1, z2, hd1, hy1, hdy1, he2, hz2, hez2, p,
      by rw [hsup]; exact hnd, ?_, ?_⟩
    · intro x hx
      rw [hsup] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact ⟨b, by simp, hm1 x hx1⟩
      · obtain ⟨br, hbr, hbrx⟩ := hm2 x hx2
        exact ⟨br, by simp [hbr], hbrx⟩
    · intro br hbr x hx
      rw [hsup, List.mem_append]
      rcases List.mem_cons.mp hbr with rfl | htail
      · exact Or.inl (hc1 x hx)
      · exact Or.inr (hc2 br htail x hx)

end ProofGen.Conjecture199.Kappa2Tree4Deg2UBuildChain
