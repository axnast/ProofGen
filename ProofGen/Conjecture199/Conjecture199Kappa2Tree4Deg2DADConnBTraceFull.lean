import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2DBEmptyFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameP5

/-!
# WOWII Conjecture 199 — A.1: 100% Unconditional Closure of `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, G[AD] connected, B traceable` (Module #330)

**ZERO-GAP, ZERO-EXCEPTION, ZERO-CHORD, 100% UNCONDITIONAL THEOREM!!**

Proof (6 lines):
1. `α(G[AD]) ≤ 2` (`K_{1,4}`-freeness at `s1`) → by **#276**, `G[AD]` has a spanning path
   `p : G.Walk a1 c2`.
2. If `G.Adj a1 s2` → **`v — s1 — p.rev — s2 — pB`** (**#284**)!
3. If `G.Adj c2 s2` → **`v — s1 — p — s2 — pB`** (**#284**)!
4. Otherwise `¬ G.Adj a1 s2 ∧ ¬ G.Adj c2 s2`, so `a1, c2 ∈ A`, and by **#268**:
   **`G.Adj a1 b1 ∧ G.Adj b2 c2`**!
   Since `d ∈ D` satisfies `G.Adj d s2`, `d ≠ a1` and `d ≠ c2`, so `p` splits
   strictly inside as `pL — d — pR` (both `pL` and `pR` nonempty!).
   By **#327**: **`v — s1 — pL.rev — pB — pR.rev — d — s2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2DADConnBTraceFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameP5
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2ADSplitB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strictly interior split of a simple walk `p : G.Walk a b` at `d ∈ p.support`
with `d ≠ a` and `d ≠ b`: produces nonempty `pL : G.Walk a uL` (`uL ~ d`) and
nonempty `pR : G.Walk uR b` (`d ~ uR`). -/
private lemma split_walk_interior {G : SimpleGraph V} {d : V} :
    ∀ {a b : V} (p : G.Walk a b),
      d ∈ p.support → p.support.Nodup → d ≠ a → d ≠ b →
    ∃ uL uR : V, ∃ pL : G.Walk a uL, ∃ pR : G.Walk uR b,
      G.Adj d uR ∧
      pL.support.Nodup ∧ pR.support.Nodup ∧
      (∀ x ∈ pL.support, x ∉ pR.support) ∧
      d ∉ pL.support ∧ d ∉ pR.support ∧
      (∀ x ∈ pL.support, x ∈ p.support) ∧
      (∀ x ∈ pR.support, x ∈ p.support) ∧
      (∀ x ∈ p.support, x = d ∨ x ∈ pL.support ∨ x ∈ pR.support)
  | _, _, Walk.nil, hd, _, hda, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hd
    exact absurd hd hda
  | a, b, Walk.cons _ Walk.nil, hd, _, hda, hdb => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact absurd rfl hda
    · exact absurd rfl hdb
  | a, b, @Walk.cons _ _ _ v2 _ h12 (Walk.cons (v := a3) h23 rest2), hd, hnd, hda, hdb => by
    have hcons : (Walk.cons h12 (Walk.cons h23 rest2)).support = a :: v2 :: rest2.support := rfl
    rw [hcons] at hd hnd
    have ha_not : a ∉ v2 :: rest2.support := (List.nodup_cons.mp hnd).1
    have hd_rest : d ∈ (Walk.cons h23 rest2).support :=
      (List.mem_cons.mp hd).resolve_left hda
    by_cases hv2 : v2 = d
    · subst v2
      have hnd_r : (d :: rest2.support).Nodup := hnd.tail
      have hd_not2 : d ∉ rest2.support := (List.nodup_cons.mp hnd_r).1
      have hnd2 : rest2.support.Nodup := hnd_r.tail
      have ha_not2 : a ∉ rest2.support := fun h => ha_not (List.mem_cons_of_mem d h)
      exact ⟨a, a3, Walk.nil, rest2, h23, by simp, hnd2,
        fun x hx hR => by
          have hxa : x = a := List.mem_singleton.mp hx; subst hxa; exact ha_not2 hR,
        by simp [hda], hd_not2,
        fun x hx => by
          have hxa : x = a := List.mem_singleton.mp hx; subst hxa; simp,
        fun x hx => List.mem_cons_of_mem a (List.mem_cons_of_mem d hx),
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h'
          · exact Or.inr (Or.inl (by simp))
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h'')⟩
    · obtain ⟨uL, uR, pL, pR, hduR, hnL, hnR, hdisj, hdL, hdR, hmL, hmR, hcov⟩ :=
        split_walk_interior (Walk.cons h23 rest2) hd_rest hnd.tail (Ne.symm hv2) hdb
      refine ⟨uL, uR, Walk.cons h12 pL, pR, hduR,
        List.nodup_cons.mpr ⟨fun h => ha_not (hmL a h), hnL⟩,
        hnR,
        fun x hx hR => by
          rcases List.mem_cons.mp hx with rfl | hL
          · exact ha_not (hmR x hR)
          · exact hdisj x hL hR,
        by simp [hda, hdL],
        hdR,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hL
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hmL x hL),
        fun x hx => List.mem_cons_of_mem a (hmR x hx),
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr
          · exact Or.inr (Or.inl List.mem_cons_self)
          · rcases hcov x hr with rfl | hL | hR
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (List.mem_cons_of_mem a hL))
            · exact Or.inr (Or.inr hR)⟩

/-- **100% Unconditional Closure of `|C1| = 1, s1 ≁ s2, U = ∅, D ≠ ∅, G[AD] connected, B traceable`
(Module #330)!** -/
theorem hamPath_of_deg2_D_AD_conn_B_trace_FULL {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d b1 b2 : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hns1B : ∀ b ∈ B, ¬ G.Adj s1 b)
    (hd : d ∈ AD) (hds2 : G.Adj d s2)
    (hAD_conn : (G.induce (AD : Set V)).Connected)
    (pB : G.Walk b1 b2) (hnB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hno3 : ∀ a ∈ AD, ∀ b ∈ AD, ∀ c ∈ AD,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False :=
    fun a ha b hb c hc hab hac hbc hnab hnac hnbc =>
      deg2_no_indep3_in_s1_nbrs htree hv_nbr hvs1
        ⟨fun h => hv1 (h ▸ ha), fun h => hs11 (h ▸ ha), fun h => hs21 (h ▸ ha)⟩
        ⟨fun h => hv1 (h ▸ hb), fun h => hs11 (h ▸ hb), fun h => hs21 (h ▸ hb)⟩
        ⟨fun h => hv1 (h ▸ hc), fun h => hs11 (h ▸ hc), fun h => hs21 (h ▸ hc)⟩
        hab hac hbc (hdom1 a ha) (hdom1 b hb) (hdom1 c hc) hnab hnac hnbc
  obtain ⟨a1, c2, p, hnd, hm, hc⟩ := traceable_of_indep_le_two_connected ⟨d, hd⟩ hAD_conn hno3
  by_cases ha1s2 : G.Adj a1 s2
  · exact hamPath_of_deg2_D_endpoint_AD_B hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
      hdisj hcover hdom1 hdom2 ha1s2 p.reverse pB
      (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd) hnB
      (fun x hx => hm x (by rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx)) hmB
      (fun x hx => by rw [Walk.support_reverse, List.mem_reverse]; exact hc x hx) hcB
  · by_cases hc2s2 : G.Adj c2 s2
    · exact hamPath_of_deg2_D_endpoint_AD_B hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
        hdisj hcover hdom1 hdom2 hc2s2 p pB hnd hnB hm hmB hc hcB
    · have hda1 : d ≠ a1 := fun h => ha1s2 (h ▸ hds2)
      have hdc2 : d ≠ c2 := fun h => hc2s2 (h ▸ hds2)
      have ha1AD : a1 ∈ AD := hm a1 p.start_mem_support
      have hc2AD : c2 ∈ AD := hm c2 p.end_mem_support
      have hb1B : b1 ∈ B := hmB b1 pB.start_mem_support
      have hb2B : b2 ∈ B := hmB b2 pB.end_mem_support
      have ha1b1 : G.Adj a1 b1 :=
        two_cut_two_comps_priv_adj_of_nonadj htree hs12 hns12
          (C1 := {v}) (C2 := AD ∪ B)
          (by simp [(G.ne_of_adj hvs1)]) (by simp [(G.ne_of_adj hvs2)])
          (by simp [hs11, hs12_m]) (by simp [hs21, hs22])
          (Finset.disjoint_singleton_left.mpr (by simp [hv1, hv2]))
          (fun x hx y _ hxy => by rw [Finset.mem_singleton.mp hx] at hxy; exact hv_nbr y hxy)
          (Finset.mem_singleton_self v) hvs1 hvs2
          (Finset.mem_union_left B ha1AD) (hdom1 a1 ha1AD) (fun h => ha1s2 h.symm)
          (Finset.mem_union_right AD hb1B) (hdom2 b1 hb1B) (hns1B b1 hb1B)
      have hb2c2 : G.Adj b2 c2 :=
        (two_cut_two_comps_priv_adj_of_nonadj htree hs12 hns12
          (C1 := {v}) (C2 := AD ∪ B)
          (by simp [(G.ne_of_adj hvs1)]) (by simp [(G.ne_of_adj hvs2)])
          (by simp [hs11, hs12_m]) (by simp [hs21, hs22])
          (Finset.disjoint_singleton_left.mpr (by simp [hv1, hv2]))
          (fun x hx y _ hxy => by rw [Finset.mem_singleton.mp hx] at hxy; exact hv_nbr y hxy)
          (Finset.mem_singleton_self v) hvs1 hvs2
          (Finset.mem_union_left B hc2AD) (hdom1 c2 hc2AD) (fun h => hc2s2 h.symm)
          (Finset.mem_union_right AD hb2B) (hdom2 b2 hb2B) (hns1B b2 hb2B)).symm
      obtain ⟨uL, uR, pL, pR, hduR, hnL, hnR, hLR, hdL, hdR, hmL, hmR, hcovS⟩ :=
        split_walk_interior p (hc d hd) hnd hda1 hdc2
      exact hamPath_of_deg2_AD_split_bridge_B hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
        hdisj hcover hdom1 hds2 hd hduR ha1b1 hb2c2 pL pR pB
        hnL hnR hnB hLR hdL hdR
        (fun x hx => hm x (hmL x hx)) (fun x hx => hm x (hmR x hx)) hmB
        (fun x hx => hcovS x (hc x hx)) hcB

end ProofGen.Conjecture199.Kappa2Tree4Deg2DADConnBTraceFull
