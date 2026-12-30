import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Vertex

/-!
# WOWII Conjecture 199 — A.1: Degree-2 Common-Separator Structure (Module #272)

For ANY degree-2 vertex `v` (`N(v) = {s1, s2}`, `s1 ≠ s2`) in a graph `G` with
`TreeLe G 4`, letting `D := N_{C2}(s1) ∩ N_{C2}(s2)` and `U := C2 \ (N(s1) ∪ N(s2))`:

1. **`deg2_common_nbr_adj_iff_of_nonadj`**:
   For ANY non-adjacent `d ≠ d'` in `D` and ANY `y ∈ U`, **`G.Adj d y ↔ G.Adj d' y`**!
   (Else `double_star` on `(d, s1)` with `{y}` and `{v, d'}` is an induced `5`-vertex
   tree — contradicting `TreeLe G 4`!)
2. **`deg2_common_nbr_dominates_step_in_U`**:
   For ANY `d ∈ D` and ANY edge `y — x` in `U`, **`G.Adj d y → G.Adj d x`**!
   (Direct corollary of **Module #271** `deg2_no_dist3_from_cut`: else `v — s1 — d — y — x`
   is an induced `P₅`!)
3. **`deg2_common_nbr_no_indep3_in_U`**:
   For ANY `d ∈ D`, `N_U(d)` contains **NO independent set of size `3`** (`α(N_U(d)) ≤ 2`)!
   (Else `{s1, a, b, c}` is an independent set of size `4` in `N(d)`, giving an induced
   `K₁,₄` centered at `d` — contradicting `TreeLe G 4`!)

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2Deep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Sep
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For non-adjacent `d ≠ d'` both adjacent to `s1` (outside `{v, s1, s2}`) and any
`y` non-adjacent to `s1` (outside `{v, s1, s2}`), `d ~ y ↔ d' ~ y` under `TreeLe G 4`. -/
theorem deg2_common_nbr_adj_iff_of_nonadj {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d d' y : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hd'_ne : d' ≠ v ∧ d' ≠ s1 ∧ d' ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hdd' : d ≠ d') (hn_dd' : ¬ G.Adj d d')
    (hs1d : G.Adj s1 d) (hs1d' : G.Adj s1 d')
    (hn_s1y : ¬ G.Adj s1 y) :
    G.Adj d y ↔ G.Adj d' y := by
  have hnv : ∀ w : V, w ≠ s1 → w ≠ s2 → ¬ G.Adj v w := fun w h1 h2 ha =>
    (hv_nbr w ha).elim h1 h2
  have hdir : ∀ {a b : V},
      a ≠ v ∧ a ≠ s1 ∧ a ≠ s2 → b ≠ v ∧ b ≠ s1 ∧ b ≠ s2 →
      a ≠ b → ¬ G.Adj a b → G.Adj s1 a → G.Adj s1 b →
      G.Adj a y → ¬ G.Adj b y → False := by
    intro a b ha hb hab hnab hsa hsb hay hnby
    let A : Finset V := {y}
    let B : Finset V := {v, b}
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB => by
      have hw := Finset.mem_singleton.mp hwA
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
      rcases hwB with h | h
      · exact hy_ne.1 (hw.symm.trans h)
      · exact hnab ((hw.symm.trans h) ▸ hay)
    have hvb : v ≠ b := hb.1.symm
    have has : a ≠ s1 := ha.2.1
    have haAB : a ∉ A ∪ B := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact G.ne_of_adj hay (Finset.mem_singleton.mp h1)
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h' | h' <;> [exact ha.1 h'; exact hab h']
    have hsAB : s1 ∉ A ∪ B := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hy_ne.2.1 (Finset.mem_singleton.mp h1).symm
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h' | h' <;> [exact G.ne_of_adj hs1v h'; exact hb.2.1 h'.symm]
    have hindep : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
      intro p hp q hq hpq hadj
      simp only [Finset.mem_coe, Finset.mem_union, A, B, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with hp1 | hp2 | hp3 <;> rcases hq with hq1 | hq2 | hq3
      · exact hpq (hp1.trans hq1.symm)
      · exact hnv y hy_ne.2.1 hy_ne.2.2 (hp1 ▸ hq2 ▸ hadj.symm)
      · exact hnby (hp1 ▸ hq3 ▸ hadj.symm)
      · exact hnv y hy_ne.2.1 hy_ne.2.2 (hp2 ▸ hq1 ▸ hadj)
      · exact hpq (hp2.trans hq2.symm)
      · exact hnv b hb.2.1 hb.2.2 (hp2 ▸ hq3 ▸ hadj)
      · exact hnby (hp3 ▸ hq1 ▸ hadj)
      · exact hnv b hb.2.1 hb.2.2 (hp3 ▸ hq2 ▸ hadj.symm)
      · exact hpq (hp3.trans hq3.symm)
    have hTtree := double_star_is_induced_tree hsa.symm hAB haAB hsAB hindep
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hay)
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hn_s1y)
      (fun u hu => by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h <;> [exact h ▸ hs1v; exact h ▸ hsb])
      (fun u hu => by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h <;> [exact h ▸ fun hd => hnv a ha.2.1 ha.2.2 hd.symm;
                                   exact h ▸ hnab])
    have hT5 : (insert a (insert s1 (A ∪ B)) : Finset V).card = 5 := by
      have hdisj : Disjoint ({a, s1} : Finset V) (A ∪ B) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
        rcases hw1 with rfl | rfl <;> [exact haAB hw2; exact hsAB hw2]
      have hcard_eq : insert a (insert s1 (A ∪ B)) = ({a, s1} : Finset V) ∪ (A ∪ B) := by
        ext w; simp [Finset.mem_union, Finset.mem_insert]
      rw [hcard_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair has,
          Finset.card_union_of_disjoint hAB, Finset.card_singleton, Finset.card_pair hvb]
    have hle := htree (insert a (insert s1 (A ∪ B))) (by convert hTtree using 2)
    omega
  constructor
  · intro hdy; by_contra hnd'y; exact hdir hd_ne hd'_ne hdd' hn_dd' hs1d hs1d' hdy hnd'y
  · intro hd'y; by_contra hndy; exact hdir hd'_ne hd_ne hdd'.symm (fun h => hn_dd' h.symm) hs1d' hs1d hd'y hndy

/-- For any `d` adjacent to `s1` (outside `{v, s1, s2}`) and any edge `y — x` of
non-neighbors of `s1` (outside `{v, s1, s2}`), `d ~ y → d ~ x` under `TreeLe G 4`. -/
theorem deg2_common_nbr_dominates_step_in_U {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 d y x : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (hd_ne : d ≠ v ∧ d ≠ s1 ∧ d ≠ s2)
    (hy_ne : y ≠ v ∧ y ≠ s1 ∧ y ≠ s2)
    (hx_ne : x ≠ v ∧ x ≠ s1 ∧ x ≠ s2)
    (hs1d : G.Adj s1 d)
    (hn_s1y : ¬ G.Adj s1 y) (hn_s1x : ¬ G.Adj s1 x)
    (hdy : G.Adj d y) (hyx : G.Adj y x) :
    G.Adj d x := by
  by_contra hndx
  have hdx_ne : d ≠ x := fun he => by
    subst he; exact hn_s1x hs1d
  exact deg2_no_dist3_from_cut htree hv_nbr hs1v hd_ne hy_ne hx_ne
    hs1d hn_s1y hn_s1x hdy hyx hdx_ne hndx

/-- For any `d` adjacent to `s1`, no `3` pairwise non-adjacent non-neighbors of `s1`
can all be adjacent to `d` under `TreeLe G 4` (direct `K₁,₄` centered at `d`). -/
theorem deg2_common_nbr_no_indep3_in_U {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s1 d a b c : V}
    (hs1d : G.Adj s1 d)
    (ha_ne : a ≠ s1 ∧ a ≠ d) (hb_ne : b ≠ s1 ∧ b ≠ d) (hc_ne : c ≠ s1 ∧ c ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hdc : G.Adj d c)
    (hn_s1a : ¬ G.Adj s1 a) (hn_s1b : ¬ G.Adj s1 b) (hn_s1c : ¬ G.Adj s1 c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    False := by
  have hnd : ([s1, a, b, c] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ha_ne.1.symm, hb_ne.1.symm, hc_ne.1.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hab, hac⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hbc
  have hd_not : d ∉ ({s1, a, b, c} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(G.ne_of_adj hs1d).symm, ha_ne.2.symm, hb_ne.2.symm, hc_ne.2.symm⟩
  exact no_four_sep_vertices_of_tree_le_4 htree hnd hd_not
    hs1d.symm hda hdb hdc hn_s1a hn_s1b hn_s1c hnab hnac hnbc

end ProofGen.Conjecture199.Kappa2Tree4Deg2Deep
