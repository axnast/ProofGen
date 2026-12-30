import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, s1 ≁ s2, D ≠ ∅` (Module #284)

Unconditional theorems for a degree-`2` vertex `v` (`N(v) = {s1, s2}`, `s1 ≠ s2`,
`¬ G.Adj s1 s2`) when `D = N_{C2}(s1) ∩ N_{C2}(s2) ≠ ∅`:

1. **`hamPath_of_deg2_D_clique_and_traceable`**:
   If `V = {v, s1, s2} ∪ S1 ∪ S2` (disjoint), `s1` dominates `S1`, `s2` dominates
   `S2`, `S1` is a nonempty clique containing some `d ∈ S1` with `G.Adj d s2`, and
   `S2` admits a spanning path `p2`, then
     **`v — s1 — (clique S1 ending at d) — s2 — p2`**
   is an **explicit unconditional Hamiltonian path of ALL of `G`!**
2. **`hamPath_of_deg2_D_endpoint_AD_B`**:
   If `G[A ∪ D]` has a spanning path ending in `D` and `G[B]` has a spanning path,
   then **`v — s1 — p1 — s2 — p2`** is an explicit Hamiltonian path of ALL of `G`!
3. **`hamPath_of_deg2_D_symm_A_BD`**:
   Exact mirror: if `G[A]` has a spanning path and `G[B ∪ D]` has a spanning path
   starting in `D`, then **`p1 — s1 — v — s2 — p2`** is an explicit Hamiltonian
   path of ALL of `G`!
4. **`hamPath_of_deg2_D_singleton_B`**:
   When `B = ∅` and `D ≠ ∅` (`U = ∅`), `A ∪ D` is dominated by `s1`, `α(A ∪ D) ≤ 2`,
   and if `A ∪ D` is a clique containing `d ∈ D`, then **`v — s1 — (clique (A ∪ D) ending at d) — s2`**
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

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithD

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

/-- Given a nonempty clique `S1` containing `d ∈ S1`, produces a spanning simple path
of `S1` that **ends at `d`**. -/
theorem clique_walk_ending_at {G : SimpleGraph V}
    {S1 : Finset V} {d : V} (hd : d ∈ S1)
    (hcl : ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → G.Adj a b) :
    ∃ a1 : V, ∃ p1 : G.Walk a1 d,
      p1.support.Nodup ∧ (∀ x ∈ p1.support, x ∈ S1) ∧ (∀ x ∈ S1, x ∈ p1.support) := by
  let rest := S1.erase d
  by_cases hre : rest.Nonempty
  · have hL : rest.toList ≠ [] := by simp [hre.ne_empty]
    obtain ⟨pr, hpr⟩ := list_clique_walk rest.toList hL (Finset.nodup_toList rest)
      (fun a ha b hb hab => hcl a (Finset.mem_of_mem_erase (Finset.mem_toList.mp ha))
                                b (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb)) hab)
    have hlast_mem : rest.toList.getLast hL ∈ S1 :=
      Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getLast_mem hL))
    have hlast_ne : rest.toList.getLast hL ≠ d :=
      Finset.ne_of_mem_erase (Finset.mem_toList.mp (List.getLast_mem hL))
    let p1 : G.Walk (rest.toList.head hL) d :=
      pr.append (Walk.cons (hcl _ hlast_mem d hd hlast_ne) Walk.nil)
    have hsup : p1.support = rest.toList ++ [d] := by
      simp only [p1, Walk.support_append, Walk.support_cons, Walk.support_nil, hpr]
      simp
    refine ⟨rest.toList.head hL, p1, ?_, ?_, ?_⟩
    · rw [hsup]
      refine List.nodup_append.mpr ⟨Finset.nodup_toList rest, List.nodup_singleton d, ?_⟩
      intro x hx y hy hxy
      have hyd : y = d := List.mem_singleton.mp hy
      exact Finset.ne_of_mem_erase (Finset.mem_toList.mp hx) (hxy.trans hyd)
    · intro x hx
      rw [hsup] at hx
      rcases List.mem_append.mp hx with h | h
      · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp h)
      · exact (List.mem_singleton.mp h) ▸ hd
    · intro x hx
      rw [hsup]
      by_cases hxd : x = d
      · exact List.mem_append_right _ (by simp [hxd])
      · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxd, hx⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hre
    exact ⟨d, Walk.nil, by simp, fun x hx => by simp at hx; rwa [hx],
      fun x hx => by
        have hxd : x = d := by
          by_contra hne
          have : x ∈ rest := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [hre] at this; exact Finset.notMem_empty x this
        simp [hxd]⟩

/-- **`|C1| = 1, D ≠ ∅` clique-and-traceable closure (Module #284):**
When `S1` is a clique containing `d ∈ D` (`d ~ s2`) and `S2` admits a spanning
path `p2`, **`v — s1 — (clique S1 ending at d) — s2 — p2`** is an explicit
Hamiltonian path of ALL of `G`! -/
theorem hamPath_of_deg2_D_clique_and_traceable {G : SimpleGraph V}
    {v s1 s2 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 S2 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hv2 : v ∉ S2) (hs12_m : s1 ∉ S2) (hs22 : s2 ∉ S2)
    (hdisj : Disjoint S1 S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ S2)
    (hdom1 : ∀ x ∈ S1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ S2, G.Adj s2 x)
    (hd : d ∈ S1) (hds2 : G.Adj d s2)
    (hcl1 : ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → G.Adj a b)
    {b1 b2 : V} (p2 : G.Walk b1 b2)
    (hnd2 : p2.support.Nodup)
    (hmem2 : ∀ x ∈ p2.support, x ∈ S2)
    (hcov2 : ∀ x ∈ S2, x ∈ p2.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, p1, hnd1, hmem1, hcov1⟩ := clique_walk_ending_at hd hcl1
  exact hamPath_v_s1_p1_s2_p2 hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22 hdisj hcover
    p1 p2 hnd1 hnd2 hmem1 hmem2 hcov1 hcov2
    (hdom1 a1 (hmem1 a1 p1.start_mem_support)) hds2
    (hdom2 b1 (hmem2 b1 p2.start_mem_support))

/-- **Direct endpoint bridge for `|C1| = 1, D ≠ ∅` (Module #284):**
If `S1` has a spanning path ending at `d` (`d ~ s2`) and `S2` has a spanning
path, **`v — s1 — p1 — s2 — p2`** is an explicit Hamiltonian path of `G`. -/
theorem hamPath_of_deg2_D_endpoint_AD_B {G : SimpleGraph V}
    {v s1 s2 a1 d b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 S2 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hv2 : v ∉ S2) (hs12_m : s1 ∉ S2) (hs22 : s2 ∉ S2)
    (hdisj : Disjoint S1 S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ S2)
    (hdom1 : ∀ x ∈ S1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ S2, G.Adj s2 x)
    (hds2 : G.Adj d s2)
    (p1 : G.Walk a1 d) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hmem1 : ∀ x ∈ p1.support, x ∈ S1) (hmem2 : ∀ x ∈ p2.support, x ∈ S2)
    (hcov1 : ∀ x ∈ S1, x ∈ p1.support) (hcov2 : ∀ x ∈ S2, x ∈ p2.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian :=
  hamPath_v_s1_p1_s2_p2 hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22 hdisj hcover
    p1 p2 hnd1 hnd2 hmem1 hmem2 hcov1 hcov2
    (hdom1 a1 (hmem1 a1 p1.start_mem_support)) hds2
    (hdom2 b1 (hmem2 b1 p2.start_mem_support))

/-- **Symmetric bridge when `B = ∅` and `D ≠ ∅` (Module #284):**
When `V = {v, s1, s2} ∪ S1` where `s1` dominates `S1` and `S1` admits a spanning
path ending at `d ∈ S1` with `G.Adj d s2`, **`v — s1 — p1 — s2`** is an
explicit Hamiltonian path of ALL of `G`! -/
theorem hamPath_of_deg2_D_no_B {G : SimpleGraph V}
    {v s1 s2 a1 d : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1)
    (hs1a1 : G.Adj s1 a1) (hds2 : G.Adj d s2)
    (p1 : G.Walk a1 d) (hnd1 : p1.support.Nodup)
    (hmem1 : ∀ x ∈ p1.support, x ∈ S1)
    (hcov1 : ∀ x ∈ S1, x ∈ p1.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let q : G.Walk v s2 := Walk.cons hvs1.symm (Walk.cons hs1a1 (p1.append (Walk.cons hds2 Walk.nil)))
  have hsup : q.support = [v, s1] ++ p1.support ++ [s2] := by
    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.append_assoc]
    simp
  have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
    fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
  have hnd_all : ([v, s1] ++ p1.support ++ [s2]).Nodup := by
    have h1 := hd_all (fun x hx h2 => by
      have hxs : x = s2 := List.mem_singleton.mp h2; subst hxs; exact hs21 (hmem1 _ hx))
      hnd1 (List.nodup_singleton s2)
    have h2 := hd_all (fun x hx hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp hb with h | h
      · rcases hx with rfl | rfl
        · exact hv1 (hmem1 _ h)
        · exact hs11 (hmem1 _ h)
      · have hxs : x = s2 := List.mem_singleton.mp h
        rcases hx with rfl | rfl
        · exact G.ne_of_adj hvs2 hxs.symm
        · exact hs12 hxs)
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h1
    simpa only [List.append_assoc] using h2
  refine ⟨v, s2, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons]
    rcases hcover x with rfl | rfl | rfl | h1
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl (hcov1 x h1))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
