import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoCutU

/-!
# WOWII Conjecture 199 — A.1: Complete `d1 — pK — d2` Absorption of `U`-Components (Module #317)

When `v` is a degree-`2` vertex (`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`)
under `TreeLe G 4` and `K` is a connected component of `U`:

1. **`deg2_U_component_two_D_dom_path`**:
   Given two distinct `d1, d2 ∈ D` (`d1 ≠ d2`, both outside `{v, s1, s2}` and
   adjacent to `s1`) each hitting `K`, **BOTH `d1` and `d2` dominate ALL of `K`**,
   and there is an explicit spanning simple path **`d1 — pK — d2`** of
   `{d1, d2} ∪ K` starting at `d1` and ending at `d2`!
2. **`hamPath_deg2_insert_U_between_d1_d2`**:
   Given ANY spanning path `pL — d1 — d2 — pR` of `G - K`, replacing the edge
   `d1 — d2` by **`d1 — pK — d2`** produces an **explicit unconditional Hamiltonian
   path of ALL of `G`!**
3. **`deg2_U_implies_two_D_nbrs`**:
   By `2`-connectivity (`2 ≤ vertexConnectivity G`), ANY nonempty subset `K ⊆ U`
   whose external neighbors all lie in `D` has **at least TWO distinct neighbors
   `d1, d2 ∈ D`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2UClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Unconditional `d1 — pK — d2` spanning path of `{d1, d2} ∪ K` (Module #317).** -/
theorem deg2_U_component_two_D_dom_path {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d1 d2 : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd12 : d1 ≠ d2)
    (hd1_ne : d1 ≠ v ∧ d1 ≠ s1 ∧ d1 ≠ s2)
    (hd2_ne : d2 ≠ v ∧ d2 ≠ s1 ∧ d2 ≠ s2)
    (hs1d1 : G.Adj s1 d1) (hs1d2 : G.Adj s1 d2)
    {K : Finset V} (hKne : K.Nonempty)
    (hd1K : d1 ∉ K) (hd2K : d2 ∉ K)
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    {y1 y2 : V} (hy1 : y1 ∈ K) (hd1y1 : G.Adj d1 y1)
    (hy2 : y2 ∈ K) (hd2y2 : G.Adj d2 y2) :
    ∃ p : G.Walk d1 d2,
      p.support.Nodup ∧
      (∀ x ∈ p.support, x = d1 ∨ x = d2 ∨ x ∈ K) ∧
      (∀ x ∈ K, x ∈ p.support) := by
  obtain ⟨u1, u2, pK, hndK, hmK, hcK⟩ :=
    deg2_U_component_traceable htree hv_nbr hs1v hd1_ne hs1d1 hKne hK_sub hK_conn hy1 hd1y1
  have hd1u1 : G.Adj d1 u1 :=
    deg2_U_component_dominated_by_D htree hv_nbr hs1v hd1_ne hs1d1
      hK_sub hK_conn hy1 hd1y1 (hmK u1 pK.start_mem_support)
  have hu2d2 : G.Adj u2 d2 :=
    (deg2_U_component_dominated_by_D htree hv_nbr hs1v hd2_ne hs1d2
      hK_sub hK_conn hy2 hd2y2 (hmK u2 pK.end_mem_support)).symm
  let p : G.Walk d1 d2 := Walk.cons hd1u1 (pK.append (Walk.cons hu2d2 Walk.nil))
  have hsup : p.support = [d1] ++ pK.support ++ [d2] := by
    simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.append_assoc]
    simp
  have hnd : ([d1] ++ pK.support ++ [d2]).Nodup := by
    have h1 := hd_all (fun x hx h => by
      have hd : x = d2 := List.mem_singleton.mp h; subst hd; exact hd2K (hmK _ hx))
      hndK (List.nodup_singleton d2)
    have h2 := hd_all (fun x hx h => by
      have hd : x = d1 := List.mem_singleton.mp hx; subst hd
      rcases List.mem_append.mp h with hK | h2
      · exact hd1K (hmK _ hK)
      · exact hd12 (List.mem_singleton.mp h2))
      (List.nodup_singleton d1) h1
    simpa only [List.append_assoc] using h2
  refine ⟨p, by rw [hsup]; exact hnd, ?_, ?_⟩
  · intro x hx
    rw [hsup] at hx
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hK | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hmK x hK))
    · exact Or.inr (Or.inl rfl)
  · intro x hx
    rw [hsup]
    simp only [List.append_assoc, List.mem_append, List.mem_singleton]
    exact Or.inr (Or.inl (hcK x hx))

/-- **Splicing `d1 — pK — d2` directly into ANY spanning path `pL — d1 — d2 — pR` of `G - K` (Module #317).** -/
theorem hamPath_deg2_insert_U_between_d1_d2 {G : SimpleGraph V}
    {a b d1 d2 : V} {K : Finset V}
    (pL : G.Walk a d1) (pM : G.Walk d1 d2) (pR : G.Walk d2 b)
    (hndL : pL.support.Nodup) (hndM : pM.support.Nodup) (hndR : pR.support.Nodup)
    (hdisjLR : ∀ x ∈ pL.support, x ∉ pR.support)
    (hLK : ∀ x ∈ pL.support, x ∉ K) (hRK : ∀ x ∈ pR.support, x ∉ K)
    (hM_sub : ∀ x ∈ pM.support, x = d1 ∨ x = d2 ∨ x ∈ K)
    (hM_cov : ∀ x ∈ K, x ∈ pM.support)
    (hcov : ∀ x : V, x ∈ pL.support ∨ x ∈ K ∨ x ∈ pR.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  have hconsM : pM.support = d1 :: pM.support.tail := by cases pM <;> rfl
  have hconsR : pR.support = d2 :: pR.support.tail := by cases pR <;> rfl
  let q : G.Walk a b := pL.append (pM.append pR)
  have hsup : q.support = pL.support ++ pM.support.tail ++ pR.support.tail := by
    simp only [q, Walk.support_append, List.append_assoc]
    rw [hconsM]; rfl
  have hd1_not_tailM : d1 ∉ pM.support.tail := by
    rw [hconsM] at hndM
    exact (List.nodup_cons.mp hndM).1
  have hd2_not_tailR : d2 ∉ pR.support.tail := by
    rw [hconsR] at hndR
    exact (List.nodup_cons.mp hndR).1
  have hd2_not_L : d2 ∉ pL.support := fun h => hdisjLR d2 h pR.start_mem_support
  have hnd_all : (pL.support ++ pM.support.tail ++ pR.support.tail).Nodup := by
    have h1 := hd_all (fun x hx hR => by
      have hxM := List.mem_of_mem_tail hx
      have hxR := List.mem_of_mem_tail hR
      rcases hM_sub x hxM with rfl | rfl | hK
      · exact hdisjLR _ pL.end_mem_support hxR
      · exact hd2_not_tailR hR
      · exact hRK x hxR hK)
      hndM.tail hndR.tail
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hM | hR
      · have hxM := List.mem_of_mem_tail hM
        rcases hM_sub x hxM with rfl | rfl | hK
        · exact hd1_not_tailM hM
        · exact hd2_not_L hx
        · exact hLK x hx hK
      · exact hdisjLR x hx (List.mem_of_mem_tail hR))
      hndL h1
    simpa only [List.append_assoc] using h2
  refine ⟨a, b, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append]
    rcases hcov x with hL | hK | hR
    · exact Or.inl hL
    · have hM := hM_cov x hK
      rw [hconsM] at hM
      rcases List.mem_cons.mp hM with rfl | ht
      · exact Or.inl pL.end_mem_support
      · exact Or.inr (Or.inl ht)
    · rw [hconsR] at hR
      rcases List.mem_cons.mp hR with rfl | ht
      · have hd2M := pM.end_mem_support
        rw [hconsM] at hd2M
        rcases List.mem_cons.mp hd2M with he | htM
        · exact Or.inl (he ▸ pL.end_mem_support)
        · exact Or.inr (Or.inl htM)
      · exact Or.inr (Or.inr ht)
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **By `2`-connectivity, any nonempty `K ⊆ U` whose external neighbors all lie
in `D` has at least two distinct neighbors `d1 ≠ d2` in `D` (Module #317).** -/
theorem deg2_U_implies_two_D_nbrs {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    {K D : Finset V} (hKne : K.Nonempty)
    (hKD_disj : Disjoint K D)
    {w0 : V} (hw0K : w0 ∉ K) (hw0D : w0 ∉ D)
    (hclosed : ∀ x ∈ K, ∀ y : V, y ∉ K → G.Adj x y → y ∈ D) :
    ∃ d1 d2 : V, d1 ∈ D ∧ d2 ∈ D ∧ d1 ≠ d2 ∧
      (∃ y1 ∈ K, G.Adj d1 y1) ∧ (∃ y2 ∈ K, G.Adj d2 y2) := by
  classical
  let N := D.filter (fun d => ∃ y ∈ K, G.Adj d y)
  have hN_ge2 : 2 ≤ N.card := by
    by_contra hlt
    have hle1 : N.card ≤ 1 := by omega
    have hnc : ¬ (G.induce (N : Set V)ᶜ).Connected := by
      intro hconn
      obtain ⟨k0, hk0⟩ := hKne
      have hk0N : k0 ∉ N := fun h =>
        Finset.disjoint_left.mp hKD_disj hk0 (Finset.mem_filter.mp h).1
      have hw0N : w0 ∉ N := fun h => hw0D (Finset.mem_filter.mp h).1
      obtain ⟨p⟩ := hconn.preconnected ⟨k0, hk0N⟩ ⟨w0, hw0N⟩
      have hwalk : ∀ {a b : ↥(N : Set V)ᶜ} (q : (G.induce (N : Set V)ᶜ).Walk a b),
          a.val ∈ K → b.val ∉ K → False := by
        intro a b q
        induction q with
        | nil => intro ha hna; exact hna ha
        | @cons a1 a2 _ h12 _ ih =>
          intro ha1 hna3
          by_cases ha2 : a2.val ∈ K
          · exact ih ha2 hna3
          · have hD := hclosed a1.val ha1 a2.val ha2 h12
            exact a2.property (Finset.mem_filter.mpr ⟨hD, a1.val, ha1, h12.symm⟩)
      exact hwalk p hk0 hw0K
    have hκ_le : vertexConnectivity G ≤ N.card := by
      unfold vertexConnectivity
      rw [ite_eq_left hG]
      exact Nat.sInf_le ⟨N, rfl, Or.inl hnc⟩
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hN_ge2
  obtain ⟨d1, d2, hd12, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hd1N : d1 ∈ N := hSsub (by rw [hSeq]; simp)
  have hd2N : d2 ∈ N := hSsub (by rw [hSeq]; simp)
  exact ⟨d1, d2, (Finset.mem_filter.mp hd1N).1, (Finset.mem_filter.mp hd2N).1, hd12,
    (Finset.mem_filter.mp hd1N).2, (Finset.mem_filter.mp hd2N).2⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2UClose
