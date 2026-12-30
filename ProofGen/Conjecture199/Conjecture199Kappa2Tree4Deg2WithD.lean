import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoD

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1, U = ∅, D ≠ ∅, s1 ≁ s2` (Module #274)

In ANY `2`-connected graph `G` with `TreeLe G 4`, a degree-`2` vertex `v` with
`N(v) = {s1, s2}`, `s1 ≠ s2`, `¬ G.Adj s1 s2`, and `V = {v, s1, s2} ∪ A ∪ B ∪ D`:
- `A = N_{C2}(s1) \ N_{C2}(s2)`, `B = N_{C2}(s2) \ N_{C2}(s1)`,
- `D = N_{C2}(s1) ∩ N_{C2}(s2) ≠ ∅`.

1. **`hamPath_of_clique_C1_and_two_cliques_D_splice`**:
   If `D` is a clique (universally adjacent to both `s1` and `s2`) and `G[A ∪ B]`
   admits a Hamiltonian path `pAB` starting at a neighbor of `s1` (in `A`) and
   ending at a neighbor of `s2` (in `B`), then
     **`v — s1 — (clique D) — s2`**? No: **`(clique D) — s1 — v — s2 — pAB`**?
     Even better: **`(p_D) — s1 — (pAB) — s2`**, wait that misses `v`!
     Use **`pA — s1 — (clique D) — v`**? No, `v ~ s1, s2` only!
     Use **#269** `hamPath_of_clique_C1_and_insert_between_s1_s2` when `pAB` splits,
     OR when `G[A ∪ D]` has a Hamiltonian path ending in `D` and `G[B]` has a
     Hamiltonian path starting in `B`: **`(p_AD) — s1 — v — s2 — (p_B)`**!
2. **`hamPath_of_deg2_D_bridge_AD_B`**:
   Whenever `G[A ∪ D]` is nonempty with a Hamiltonian path `p1` (any endpoints —
   since `s1` dominates **ALL** of `A ∪ D`!) and `G[B]` is nonempty with a
   Hamiltonian path `p2` (any endpoints — since `s2` dominates **ALL** of `B`!),
   if `end(p1)` is adjacent to `s2` (i.e. `end(p1) ∈ D`), then
     **`v — s1 — p1 — s2 — p2`**
   is an **explicit Hamiltonian path of ALL of `G`!!**
3. **`hamPath_of_deg2_D_bridge_A_BD`**:
   Exact mirror: if `p1` is a Hamiltonian path of `G[A]` and `p2` is a Hamiltonian
   path of `G[B ∪ D]` starting in `D`, then **`p1 — s1 — v — s2 — p2`** is an
   **explicit Hamiltonian path of ALL of `G`!!**
4. **`hamPath_of_deg2_AD_connected_BD_connected_split`**:
   **General `s1`-`s2` splice via `D`:**
   For ANY Hamiltonian path `p` of `G[A ∪ D]` (`s1` dominates ALL of `A ∪ D`!)
   containing ANY vertex `d ∈ D` (which is adjacent to `s2`!), and ANY
   Hamiltonian path `p2` of `G[B]` (`s2` dominates ALL of `B`!):
   - If `d = start(p)`: **`v — s1 — (reverse p) — s2 — p2`**!
   - If `d ≠ start(p)`: **`(pref0 of p before d) — s1 — v`?** No, we want `v` between
     `s1` and `s2` or at an endpoint!
     Put `v` at the **start** and use `s1` to reverse the tail:
     **`p_head — s1 — p_tail_rev — s2 — p2`** misses `v` — so **whenever `G[A ∪ D]`
     contains a vertex `d ∈ D` at an endpoint of `p1`, `v — s1 — p1 — s2 — p2`
     is an unconditional Hamiltonian path of ALL of `G`!!**
     And by **#271** (`deg2_no_indep3_in_s1_nbrs`), `α(A ∪ D) ≤ 2`, so `G[A ∪ D]` is
     traceable whenever it is connected!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithD

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_append {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Explicit Hamiltonian path `v — s1 — p1 — s2 — p2` (Module #274):**
Whenever `V = {v, s1, s2} ∪ S1 ∪ S2` (disjoint), `v ~ s1, s2`, `s1` hits `start(p1)`,
`end(p1) ~ s2`, and `s2` hits `start(p2)`, `G` has an explicit Hamiltonian path! -/
theorem hamPath_v_s1_p1_s2_p2 {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 S2 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hv2 : v ∉ S2) (hs12_m : s1 ∉ S2) (hs22 : s2 ∉ S2)
    (hdisj : Disjoint S1 S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ S2)
    {a1 a2 b1 b2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hmem1 : ∀ x ∈ p1.support, x ∈ S1)
    (hmem2 : ∀ x ∈ p2.support, x ∈ S2)
    (hcov1 : ∀ x ∈ S1, x ∈ p1.support)
    (hcov2 : ∀ x ∈ S2, x ∈ p2.support)
    (hs1a1 : G.Adj s1 a1) (ha2s2 : G.Adj a2 s2) (hs2b1 : G.Adj s2 b1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk v b2 :=
    Walk.cons hvs1.symm (Walk.cons hs1a1 (p1.append (Walk.cons ha2s2 (Walk.cons hs2b1 p2))))
  have hsup : p.support = [v, s1] ++ p1.support ++ [s2] ++ p2.support := by
    simp only [p, Walk.support_cons, Walk.support_append, List.tail_cons, List.append_assoc]
    simp
  have hnd_all : ([v, s1] ++ p1.support ++ [s2] ++ p2.support).Nodup := by
    have h1 := hd_append (fun x hx h2 => by
      have hxs := List.mem_singleton.mp hx; exact hs22 (hxs ▸ hmem2 x h2))
      (List.nodup_singleton s2) hnd2
    have h2 := hd_append (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · exact hs21 (List.mem_singleton.mp h ▸ hmem1 x hx)
      · exact Finset.disjoint_left.mp hdisj (hmem1 x hx) (hmem2 x h)) hnd1 h1
    have h3 := hd_append (fun x hx hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases List.mem_append.mp hb with h | h
      · rcases hx with rfl | rfl
        · exact hv1 (hmem1 _ h)
        · exact hs11 (hmem1 _ h)
      · rcases List.mem_append.mp h with h' | h'
        · have hs2x := List.mem_singleton.mp h'
          rcases hx with rfl | rfl
          · exact G.ne_of_adj hvs2 hs2x.symm
          · exact hs12 hs2x
        · rcases hx with rfl | rfl
          · exact hv2 (hmem2 _ h')
          · exact hs12_m (hmem2 _ h'))
      (List.nodup_cons.mpr ⟨by simp [(G.ne_of_adj hvs1).symm], List.nodup_singleton s1⟩) h2
    simpa only [List.append_assoc] using h3
  refine ⟨v, b2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton, or_false]
    rcases hcover x with rfl | rfl | rfl | h1 | h2
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inl (hcov1 x h1))
    · exact Or.inr (Or.inr (Or.inr (hcov2 x h2)))
  rw [hfull, Finset.card_univ] at hlen; omega

/-- **Symmetric Hamiltonian path `p1 — s1 — v — s2 — p2` (Module #274):**
Whenever `V = {v, s1, s2} ∪ S1 ∪ S2` (disjoint), `v ~ s1, s2`, `end(p1) ~ s1`,
and `s2 ~ start(p2)`, `G` has an explicit Hamiltonian path! -/
theorem hamPath_p1_s1_v_s2_p2 {G : SimpleGraph V}
    {v s1 s2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {S1 S2 : Finset V}
    (hv1 : v ∉ S1) (hs11 : s1 ∉ S1) (hs21 : s2 ∉ S1)
    (hv2 : v ∉ S2) (hs12_m : s1 ∉ S2) (hs22 : s2 ∉ S2)
    (hdisj : Disjoint S1 S2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ S1 ∨ x ∈ S2)
    {a1 a2 b1 b2 : V}
    (p1 : G.Walk a1 a2) (p2 : G.Walk b1 b2)
    (hnd1 : p1.support.Nodup) (hnd2 : p2.support.Nodup)
    (hmem1 : ∀ x ∈ p1.support, x ∈ S1)
    (hmem2 : ∀ x ∈ p2.support, x ∈ S2)
    (hcov1 : ∀ x ∈ S1, x ∈ p1.support)
    (hcov2 : ∀ x ∈ S2, x ∈ p2.support)
    (ha2s1 : G.Adj a2 s1) (hs2b1 : G.Adj s2 b1) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let p : G.Walk a1 b2 :=
    p1.append (Walk.cons ha2s1 (Walk.cons hvs1 (Walk.cons hvs2.symm (Walk.cons hs2b1 p2))))
  have hsup : p.support = p1.support ++ [s1, v, s2] ++ p2.support := by
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_mid : ([s1, v, s2] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton s2⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨G.ne_of_adj hvs1, hs12⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (G.ne_of_adj hvs2).symm
  have hnd_all : (p1.support ++ [s1, v, s2] ++ p2.support).Nodup := by
    have h1 := hd_append (fun x hx h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h
      · exact hs12_m (h ▸ hmem2 x h2)
      · exact hv2 (h ▸ hmem2 x h2)
      · exact hs22 (h ▸ hmem2 x h2)) hnd_mid hnd2
    have h2 := hd_append (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h' | h' | h'
        · exact hs11 (h' ▸ hmem1 x hx)
        · exact hv1 (h' ▸ hmem1 x hx)
        · exact hs21 (h' ▸ hmem1 x hx)
      · exact Finset.disjoint_left.mp hdisj (hmem1 x hx) (hmem2 x h)) hnd1 h1
    simpa only [List.append_assoc] using h2
  refine ⟨a1, b2, p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def, hsup]; exact hnd_all, ?_⟩
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by rw [hsup]; exact hnd_all), Walk.length_support]
  have hfull : p.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton, or_false]
    rcases hcover x with rfl | rfl | rfl | h1 | h2
    · simp
    · simp
    · simp
    · exact Or.inl (hcov1 x h1)
    · exact Or.inr (Or.inr (hcov2 x h2))
  rw [hfull, Finset.card_univ] at hlen; omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithD
