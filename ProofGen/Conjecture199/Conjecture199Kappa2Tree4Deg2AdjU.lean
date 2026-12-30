import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase4

/-!
# WOWII Conjecture 199 — A.1: Complete-Join Law for `U`-Components Under `G.Adj s1 s2` (Module #373)

Even when **`G.Adj s1 s2`** (where `#337–#343` assumed `¬ G.Adj s1 s2`), the exact
induced-`P₅` argument **`u2 — u1 — x — s — v`** (never mentioning `s1 ~ s2`!) proves:

1. **`deg2_adj_U_same_nbr`**:
   For ANY `u1, u2 ∈ U` (`¬ G.Adj u_i s1 ∧ ¬ G.Adj u_i s2 ∧ ¬ G.Adj u_i v`) with `G.Adj u1 u2`,
   and ANY `x ∈ A ∪ B ∪ D` (i.e. `G.Adj x s1 ∨ G.Adj x s2`, `¬ G.Adj x v`):
   **`G.Adj u1 x ↔ G.Adj u2 x`**!
2. **`deg2_adj_U_walk_same_nbr`**:
   For ANY walk `p` from `u1` to `u2` staying inside `U`,
   **`G.Adj u1 x ↔ G.Adj u2 x`**!
   Hence every connected component `K` of `G[U]` is **completely joined** to its
   entire neighborhood `N(K) ⊆ A ∪ B ∪ D`!
3. **`deg2_adj_A_indep_le_two`**:
   Because `s1 ~ v` and `v` has NO neighbors in `C2`, any independent subset `S ⊆ N_{C2}(s1)`
   has **`S.card ≤ 2`** (else `insert v S` is an independent set of size `≥ 4` in `N(s1)`,
   contradicting `K_{1,4}`-freeness)!
4. **`deg2_adj_B_indep_le_two`**:
   Symmetric: any independent subset `S ⊆ N_{C2}(s2)` has **`S.card ≤ 2`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjU

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma same_nbr_one {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s x u1 u2 : V}
    (hsv : G.Adj s v) (hxs : G.Adj x s) (hu12 : G.Adj u1 u2)
    (hu1x : G.Adj u1 x)
    (hxv : ¬ G.Adj x v)
    (hu1s : ¬ G.Adj u1 s) (hu1v : ¬ G.Adj u1 v)
    (hu2s : ¬ G.Adj u2 s) (hu2v : ¬ G.Adj u2 v)
    (hxs_ne : x ≠ s) (hxu1 : x ≠ u1) (hxu2 : x ≠ u2)
    (hsu1 : s ≠ u1) (hsu2 : s ≠ u2)
    (hvu1 : v ≠ u1) (hvu2 : v ≠ u2) (hvx : v ≠ x) :
    G.Adj u2 x := by
  by_contra hnu2x
  have hvs : v ≠ s := (G.ne_of_adj hsv).symm
  have hu12_ne : u1 ≠ u2 := G.ne_of_adj hu12
  exact no_induced_p5_of_tree_le_4 htree
    (v0 := u2) (v1 := u1) (v2 := x) (v3 := s) (v4 := v)
    hu12.symm hu1x hxs hsv
    hnu2x hu2s hu2v
    hu1s hu1v
    hxv
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨hu12_ne.symm, hxu2.symm, hsu2.symm, hvu2.symm⟩,
             ⟨hxu1.symm, hsu1.symm, hvu1.symm⟩,
             ⟨hxs_ne, hvx.symm⟩,
             ⟨hvs.symm, not_false⟩⟩)

/-- **1. Adjacent vertices in `U` have identical neighborhoods in `A ∪ B ∪ D`
(even when `G.Adj s1 s2`!) (Module #373).** -/
theorem deg2_adj_U_same_nbr {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x u1 u2 : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hx_s : G.Adj x s1 ∨ G.Adj x s2)
    (hxv : ¬ G.Adj x v)
    (hu12 : G.Adj u1 u2)
    (hu1 : ¬ G.Adj u1 s1 ∧ ¬ G.Adj u1 s2 ∧ ¬ G.Adj u1 v)
    (hu2 : ¬ G.Adj u2 s1 ∧ ¬ G.Adj u2 s2 ∧ ¬ G.Adj u2 v)
    (hx_ne : x ≠ s1 ∧ x ≠ s2 ∧ x ≠ v ∧ x ≠ u1 ∧ x ≠ u2)
    (hu1_ne : u1 ≠ s1 ∧ u1 ≠ s2 ∧ u1 ≠ v)
    (hu2_ne : u2 ≠ s1 ∧ u2 ≠ s2 ∧ u2 ≠ v) :
    G.Adj u1 x ↔ G.Adj u2 x := by
  constructor
  · intro h
    rcases hx_s with hxs | hxs
    · exact same_nbr_one htree hvs1 hxs hu12 h hxv hu1.1 hu1.2.2 hu2.1 hu2.2.2
        hx_ne.1 hx_ne.2.2.2.1 hx_ne.2.2.2.2 hu1_ne.1.symm hu2_ne.1.symm
        hu1_ne.2.2.symm hu2_ne.2.2.symm hx_ne.2.2.1.symm
    · exact same_nbr_one htree hvs2 hxs hu12 h hxv hu1.2.1 hu1.2.2 hu2.2.1 hu2.2.2
        hx_ne.2.1 hx_ne.2.2.2.1 hx_ne.2.2.2.2 hu1_ne.2.1.symm hu2_ne.2.1.symm
        hu1_ne.2.2.symm hu2_ne.2.2.symm hx_ne.2.2.1.symm
  · intro h
    rcases hx_s with hxs | hxs
    · exact same_nbr_one htree hvs1 hxs hu12.symm h hxv hu2.1 hu2.2.2 hu1.1 hu1.2.2
        hx_ne.1 hx_ne.2.2.2.2 hx_ne.2.2.2.1 hu2_ne.1.symm hu1_ne.1.symm
        hu2_ne.2.2.symm hu1_ne.2.2.symm hx_ne.2.2.1.symm
    · exact same_nbr_one htree hvs2 hxs hu12.symm h hxv hu2.2.1 hu2.2.2 hu1.2.1 hu1.2.2
        hx_ne.2.1 hx_ne.2.2.2.2 hx_ne.2.2.2.1 hu2_ne.2.1.symm hu1_ne.2.1.symm
        hu2_ne.2.2.symm hu1_ne.2.2.symm hx_ne.2.2.1.symm

/-- **2. Complete-join propagation along ANY walk inside `U` (Module #373).** -/
theorem deg2_adj_U_walk_same_nbr {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hx_s : G.Adj x s1 ∨ G.Adj x s2)
    (hxv : ¬ G.Adj x v)
    (hx_sv : x ≠ s1 ∧ x ≠ s2 ∧ x ≠ v)
    (U : Set V)
    (hU : ∀ u ∈ U, ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 ∧ ¬ G.Adj u v ∧
      u ≠ s1 ∧ u ≠ s2 ∧ u ≠ v ∧ u ≠ x)
    {u1 u2 : V} (p : G.Walk u1 u2) (hp : ∀ u ∈ p.support, u ∈ U) :
    G.Adj u1 x ↔ G.Adj u2 x := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b c hab q ih =>
    have ha := hU a (hp a (by simp))
    have hb := hU b (hp b (by simp))
    have h1 : G.Adj a x ↔ G.Adj b x :=
      deg2_adj_U_same_nbr htree hvs1 hvs2 hx_s hxv hab
        ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩
        ⟨hx_sv.1, hx_sv.2.1, hx_sv.2.2, ha.2.2.2.2.2.2.symm, hb.2.2.2.2.2.2.symm⟩
        ⟨ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩
        ⟨hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
    exact h1.trans (ih (fun u hu => hp u (by simp [hu])))

/-- **3. `N_{C2}(s1)` has independence number `≤ 2` (Module #373):**
Because `s1 ~ v` and `v` has NO neighbors in `C2`, any independent `S ⊆ N_{C2}(s1)`
gives independent `insert v S ⊆ N(s1)` of size `S.card + 1 ≤ 3`! -/
theorem deg2_adj_indep_nbrs_le_two {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {s v : V} (hsv : G.Adj s v)
    {S : Finset V} (hsS : s ∉ S) (hvS : v ∉ S)
    (hI : G.IsIndepSet (S : Set V))
    (hS_adj : ∀ x ∈ S, G.Adj s x)
    (hv_no : ∀ x ∈ S, ¬ G.Adj v x) :
    S.card ≤ 2 := by
  let T : Finset V := insert v S
  have hsT : s ∉ T := by
    simp only [T, Finset.mem_insert, not_or]
    exact ⟨G.ne_of_adj hsv, hsS⟩
  have hIT : G.IsIndepSet (T : Set V) := by
    intro x hx z hz hxz ha
    simp only [Finset.mem_coe, T, Finset.mem_insert] at hx hz
    rcases hx with rfl | hxS <;> rcases hz with rfl | hzS
    · exact hxz rfl
    · exact hv_no z hzS ha
    · exact hv_no x hxS ha.symm
    · exact hI hxS hzS hxz ha
  have hle : T.card ≤ 3 :=
    indep_nbrs_le_three_of_tree_le_4 htree hsT hIT (fun x hx => by
      simp only [T, Finset.mem_insert] at hx
      rcases hx with rfl | hxS <;> [exact hsv; exact hS_adj x hxS])
  have hc : T.card = S.card + 1 := Finset.card_insert_of_notMem hvS
  omega

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjU
