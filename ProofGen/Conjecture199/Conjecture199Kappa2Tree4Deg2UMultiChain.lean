import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2UMultiComp

/-!
# WOWII Conjecture 199 — A.1: Every `U`-Component is a Clique & Multi-Component `U`-Chain (Module #338)

Corollaries of **#317** + **#318** + **#337** for `|C1| = 1, s1 ≁ s2` under `TreeLe G 4`:

1. **`deg2_U_component_is_clique`**:
   Every connected component `K` of `U` that has at least one neighbor `d ∈ D`
   is a **CLIQUE**!
   (Proof: by `#317` `deg2_U_component_dominated_by_D`, `d` is adjacent to ALL of `K`;
   if `y1 ≠ y2 ∈ K` were non-adjacent, `#337` `deg2_U_no_D_hits_two_nonadj` gives `False`!)
2. **`deg2_U_chain_concat`**:
   Given an existing spanning path `pPrev : G.Walk dStart dPrevEnd` covering a set `SPrev`
   (whose end `dPrevEnd ∈ D` hits some `yPrev ∈ U`), and a new `U`-component `K`
   with NO edges to `yPrev` and two distinct neighbors `e1, e2 ∈ D` hitting `K`,
   **`dPrevEnd` is distinct from and adjacent to `e1`**, so `pPrev` and
   `e1 — pK — e2` (`#317`) concatenate into a single spanning simple path
   `pNew : G.Walk dStart e2` covering `SPrev ∪ {e1, e2} ∪ K`!
3. **`deg2_U_d_adj_free_d`**:
   Every `d ∈ D` hitting `y ∈ U` is adjacent to every `d' ∈ D` that hits NO `y ∈ U`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiChain

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU
open ProofGen.Conjecture199.Kappa2Tree4Deg2UClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2DUUniversal
open ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiComp

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Every connected `U`-component `K` hit by some `d ∈ D` is a CLIQUE (Module #338)!** -/
theorem deg2_U_component_is_clique {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hs1d : G.Adj s1 d)
    {K : Finset V}
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    {y0 : V} (hy0 : y0 ∈ K) (hdy0 : G.Adj d y0) :
    ∀ y1 ∈ K, ∀ y2 ∈ K, y1 ≠ y2 → G.Adj y1 y2 := by
  intro y1 hy1 y2 hy2 hy12
  by_contra hn12
  have hdy1 : G.Adj d y1 :=
    deg2_U_component_dominated_by_D htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0 hy1
  have hdy2 : G.Adj d y2 :=
    deg2_U_component_dominated_by_D htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0 hy2
  have h1 := hK_sub y1 hy1
  have h2 := hK_sub y2 hy2
  exact deg2_U_no_D_hits_two_nonadj htree hs1v hv_nbr hd_ne
    ⟨h1.1, h1.2.1, h1.2.2.1⟩ ⟨h2.1, h2.2.1, h2.2.2.1⟩
    hy12 hn12 hs1d h1.2.2.2 h2.2.2.2 hdy1 hdy2

/-- **Concatenating a new `U`-component path `e1 — pK — e2` onto an existing
`U`-chain ending at `dPrevEnd ∈ D` (Module #338)!** -/
theorem deg2_U_chain_concat {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 dStart dPrevEnd yPrev e1 e2 y1 y2 : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hdP_ne : dPrevEnd ≠ v ∧ dPrevEnd ≠ s1 ∧ dPrevEnd ≠ s2)
    (hs1dP : G.Adj s1 dPrevEnd)
    (hyP_ne : yPrev ≠ v ∧ yPrev ≠ s1 ∧ yPrev ≠ s2 ∧ ¬ G.Adj s1 yPrev)
    (hdPyP : G.Adj dPrevEnd yPrev)
    (he12 : e1 ≠ e2)
    (he1_ne : e1 ≠ v ∧ e1 ≠ s1 ∧ e1 ≠ s2)
    (he2_ne : e2 ≠ v ∧ e2 ≠ s1 ∧ e2 ≠ s2)
    (hs1e1 : G.Adj s1 e1) (hs1e2 : G.Adj s1 e2)
    {K : Finset V} (hKne : K.Nonempty)
    (he1K : e1 ∉ K) (he2K : e2 ∉ K)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    (hy1 : y1 ∈ K) (he1y1 : G.Adj e1 y1)
    (hy2 : y2 ∈ K) (he2y2 : G.Adj e2 y2)
    (hyP_notK : yPrev ∉ K)
    (hyP_noK : ∀ x ∈ K, ¬ G.Adj yPrev x)
    {SPrev : Finset V}
    (pPrev : G.Walk dStart dPrevEnd)
    (hndPrev : pPrev.support.Nodup)
    (hPrev_sub : ∀ x ∈ pPrev.support, x ∈ SPrev)
    (hPrev_cov : ∀ x ∈ SPrev, x ∈ pPrev.support)
    (hdisj_e1 : e1 ∉ SPrev) (hdisj_e2 : e2 ∉ SPrev)
    (hdisj_K : ∀ x ∈ K, x ∉ SPrev) :
    ∃ pNew : G.Walk dStart e2,
      pNew.support.Nodup ∧
      (∀ x ∈ pNew.support, x ∈ SPrev ∪ K ∪ {e1, e2}) ∧
      (∀ x ∈ SPrev ∪ K ∪ {e1, e2}, x ∈ pNew.support) := by
  have h1 := hK_sub y1 hy1
  have hyPy1_ne : yPrev ≠ y1 := fun h => hyP_notK (h ▸ hy1)
  have hlink : G.Adj dPrevEnd e1 :=
    (deg2_U_two_comps_D_disj_and_adj htree hs1v hv_nbr
      hdP_ne he1_ne ⟨hyP_ne.1, hyP_ne.2.1, hyP_ne.2.2.1⟩ ⟨h1.1, h1.2.1, h1.2.2.1⟩
      hyPy1_ne (hyP_noK y1 hy1) hs1dP hs1e1 hyP_ne.2.2.2 h1.2.2.2 hdPyP he1y1).2
  obtain ⟨pK, hndK, hK_mem, hK_cov⟩ :=
    deg2_U_component_two_D_dom_path htree hv_nbr hs1v he12 he1_ne he2_ne hs1e1 hs1e2
      hKne he1K he2K hK_sub hK_conn hy1 he1y1 hy2 he2y2
  let pNew : G.Walk dStart e2 := pPrev.append (Walk.cons hlink pK)
  have hsup : pNew.support = pPrev.support ++ pK.support := by
    simp only [pNew, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hndNew : (pPrev.support ++ pK.support).Nodup :=
    hd_all (fun x hxP hxK => by
      have hS := hPrev_sub x hxP
      rcases hK_mem x hxK with rfl | rfl | hK'
      · exact hdisj_e1 hS
      · exact hdisj_e2 hS
      · exact hdisj_K x hK' hS)
      hndPrev hndK
  refine ⟨pNew, by rw [hsup]; exact hndNew, ?_, ?_⟩
  · intro x hx
    rw [hsup] at hx
    rcases List.mem_append.mp hx with hP | hK'
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hPrev_sub x hP))))
    · rcases hK_mem x hK' with rfl | rfl | hKm
      · exact Finset.mem_union.mpr (Or.inr (by simp))
      · exact Finset.mem_union.mpr (Or.inr (by simp))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hKm)))
  · intro x hx
    rw [hsup, List.mem_append]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hS | hKm) | (rfl | rfl)
    · exact Or.inl (hPrev_cov x hS)
    · exact Or.inr (hK_cov x hKm)
    · exact Or.inr pK.start_mem_support
    · exact Or.inr pK.end_mem_support

/-- **Every `d ∈ D` hitting `y ∈ U` is adjacent to every `d' ∈ D` that hits NO `y ∈ U`
(Module #338).** Direct corollary of `#318` `deg2_D_hitting_U_adj_or_both_hit`. -/
theorem deg2_U_d_adj_free_d {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d d' y : V} (hdd' : d ≠ d')
    (hvs1 : G.Adj s1 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hd'_ne : d' ≠ v ∧ d' ≠ s1 ∧ d' ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hs1d : G.Adj s1 d) (hs1d' : G.Adj s1 d')
    (hn1y : ¬ G.Adj s1 y)
    (hdy : G.Adj d y) (hnd'y : ¬ G.Adj d' y) :
    G.Adj d d' :=
  (deg2_D_hitting_U_adj_or_both_hit htree hdd' hvs1 hv_nbr hd_ne hd'_ne hy_ne
    hs1d hs1d' hn1y hdy).resolve_right hnd'y

end ProofGen.Conjecture199.Kappa2Tree4Deg2UMultiChain
