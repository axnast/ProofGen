import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithD

/-!
# WOWII Conjecture 199 — A.1: Closing `|C1| = 1` When `s1 ~ s2` or `U ≠ ∅` (Module #275)

When `v` is a degree-2 vertex with `N(v) = {s1, s2}` (`s1 ≠ s2`) in a `2`-connected
graph `G` with `TreeLe G 4`:

1. **`hamPath_of_deg2_adj_s1_s2_and_s1_end`**:
   If `G - {v}` has a Hamiltonian path `p` starting at `s1` (or `s2`), then
   prepending `v — s1` yields an explicit Hamiltonian path of ALL of `G`!
2. **`hamPath_of_deg2_adj_s1_s2_and_adj_on_path`**:
   If `G - {v}` has a Hamiltonian path `p` where `s1` and `s2` are adjacent on `p`
   (`p = pA — s1 — s2 — pB`), inserting `v` between `s1` and `s2` yields an explicit
   Hamiltonian path of ALL of `G`!
3. **`deg2_U_component_dominated_by_D`**:
   Direct consequence of **Module #272** (`deg2_common_nbr_dominates_step_in_U`):
   for ANY `d ∈ D = N_{C2}(s1) ∩ N_{C2}(s2)` and ANY connected component `K` of
   `U = C2 \ (N(s1) ∪ N(s2))`, if `d` has a neighbor in `K`, then **`d` dominates
   ALL of `K`**!
4. **`deg2_U_component_alpha_le_two`**:
   By **Module #272** (`deg2_common_nbr_no_indep3_in_U`), any component `K` of `U`
   adjacent to some `d ∈ D` has **NO independent set of size `3`** (`α(G[K]) ≤ 2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Deep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Prepending `v` to a Hamiltonian path of `G - {v}` starting at `s1` gives a
Hamiltonian path of `G`. -/
theorem hamPath_of_deg2_start_s1 {G : SimpleGraph V}
    {v s1 b : V} (hvs1 : G.Adj v s1)
    (p : G.Walk s1 b) (hnd : p.support.Nodup)
    (hv_not : v ∉ p.support)
    (hcov : ∀ x : V, x = v ∨ x ∈ p.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk v b := Walk.cons hvs1 p
  have hnd_q : q.support.Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
  refine ⟨v, b, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def]; exact hnd_q, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_q, Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, q, Walk.support_cons, List.mem_cons]
    exact hcov x
  rw [hfull, Finset.card_univ] at hlen; omega

/-- Inserting `v` between adjacent `s1, s2` on a spanning path `pA — s1 — s2 — pB`
of `G - {v}` gives a Hamiltonian path of `G`. -/
theorem hamPath_of_deg2_insert_s1_s2 {G : SimpleGraph V}
    {v s1 s2 a b : V} (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (pA : G.Walk a s1) (pB : G.Walk s2 b)
    (hndA : pA.support.Nodup) (hndB : pB.support.Nodup)
    (hdisj : ∀ x ∈ pA.support, x ∉ pB.support)
    (hvA : v ∉ pA.support) (hvB : v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x ∈ pA.support ∨ x ∈ pB.support) :
    ∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian := by
  let q : G.Walk a b := pA.append (Walk.cons hvs1 (Walk.cons hvs2 pB))
  have hsup : q.support = pA.support ++ [v] ++ pB.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, List.append_assoc]
    simp
  have hnd_q : q.support.Nodup := by
    rw [hsup]
    have hd_all : ∀ {X Y : List V}, (∀ x ∈ X, x ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
      fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩
    have h1 := hd_all (fun x hx hB => by
      have hxv : x = v := List.mem_singleton.mp hx
      subst hxv; exact hvB hB)
      (List.nodup_singleton v) hndB
    have h2 := hd_all (fun x hx hb => by
      rcases List.mem_append.mp hb with h | h
      · have hxv : x = v := List.mem_singleton.mp h
        subst hxv; exact hvA hx
      · exact hdisj x hx h) hndA h1
    simpa only [List.append_assoc] using h2
  refine ⟨a, b, q, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨by rw [Walk.isPath_def]; exact hnd_q, ?_⟩
  have hlen : q.length + 1 = q.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_q, Walk.length_support]
  have hfull : q.support.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, hsup,
      List.append_assoc, List.mem_append, List.mem_singleton]
    rcases hcov x with rfl | hA | hB
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hA
    · exact Or.inr (Or.inr hB)
  rw [hfull, Finset.card_univ] at hlen; omega

/-- For any degree-2 vertex `v` (`N(v) = {s1, s2}`) under `TreeLe G 4`, any common
neighbor `d ∈ N(s1)` outside `{v, s1, s2}` that hits a connected component `K` of
`U` (vertices outside `{v, s1, s2}` non-adjacent to `s1`) dominates **ALL** of `K`! -/
theorem deg2_U_component_dominated_by_D {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hs1d : G.Adj s1 d)
    {K : Finset V}
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    {y0 : V} (hy0 : y0 ∈ K) (hdy0 : G.Adj d y0)
    {x : V} (hx : x ∈ K) :
    G.Adj d x := by
  obtain ⟨p⟩ := hK_conn.preconnected ⟨y0, hy0⟩ ⟨x, hx⟩
  have hwalk : ∀ {u w : ↥(K : Set V)} (q : (G.induce (K : Set V)).Walk u w),
      G.Adj d u.val → G.Adj d w.val := by
    intro u w q hdu
    induction q with
    | nil => exact hdu
    | @cons a b _ hab _ ih =>
      apply ih
      have ha := hK_sub a.val a.property
      have hb := hK_sub b.val b.property
      exact deg2_common_nbr_dominates_step_in_U htree hv_nbr hs1v hd_ne
        ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩
        hs1d ha.2.2.2 hb.2.2.2 hdu hab
  exact hwalk p hdy0

/-- Every component `K` of `U` dominated by `d ∈ N(s1)` under `TreeLe G 4` contains
NO independent set of size `3` (`α(G[K]) ≤ 2`). -/
theorem deg2_U_component_no_indep3 {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hs1d : G.Adj s1 d)
    {K : Finset V}
    (hK_sub : ∀ x ∈ K, x ≠ v ∧ x ≠ s1 ∧ x ≠ s2 ∧ ¬ G.Adj s1 x)
    (hK_conn : (G.induce (K : Set V)).Connected)
    {y0 : V} (hy0 : y0 ∈ K) (hdy0 : G.Adj d y0)
    {a b c : V} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    False := by
  have hda := deg2_U_component_dominated_by_D htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0 ha
  have hdb := deg2_U_component_dominated_by_D htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0 hb
  have hdc := deg2_U_component_dominated_by_D htree hv_nbr hs1v hd_ne hs1d hK_sub hK_conn hy0 hdy0 hc
  have ha' := hK_sub a ha; have hb' := hK_sub b hb; have hc' := hK_sub c hc
  exact deg2_common_nbr_no_indep3_in_U htree hs1d
    ⟨ha'.2.1, (G.ne_of_adj hda).symm⟩
    ⟨hb'.2.1, (G.ne_of_adj hdb).symm⟩
    ⟨hc'.2.1, (G.ne_of_adj hdc).symm⟩
    hab hac hbc hda hdb hdc ha'.2.2.2 hb'.2.2.2 hc'.2.2.2 hnab hnac hnbc

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAndU
