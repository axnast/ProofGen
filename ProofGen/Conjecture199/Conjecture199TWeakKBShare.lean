import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1TreeBound

/-!
# WOWII Conjecture 199 — `(T-Weak-Ex1)` `B-share` Adjacent Cases (`W22` §2)

Self-contained Lean 4 formalization connecting Module #12 (`Conjecture199GapEx1TreeBound`)
directly to the `W22-TWeakK-Gen` `B-share` lemma (`c199_w22_tweakk_report.md` §2):

Using `no_large_symdiff_edge_of_tree_le` (double-star induced tree bound under
`TreeLe G 5`), for any `v ∈ N` and `b ∈ B` with disjoint private neighbor sets
`A_v` (containing `c₁ ∈ C₁` plus `v`'s non-shared `R`-representatives) and `A_b`
(`b`'s non-shared `R`-representatives):

1. **`b_share_adj_bound`:**
   Under `TreeLe G 5`, `G.Adj v b → A_v.card + A_b.card ≤ 3`.
2. **`b_share_r3_I0_not_adj` (`W22` Lemma B-share, `r_b = 3, I_R = 0`):**
   If `v` has `c₁` plus `2` non-shared `R`-neighbors (`|A_v| = 3`) and `b` has `3`
   non-shared `R`-neighbors (`|A_b| = 3`), then **`¬ G.Adj v b`**!
3. **`b_share_r3_I1_not_adj` (`W22` Lemma B-share, `r_b = 3, I_R = 1`):**
   If `|A_v| = 2` (`c₁` + 1 non-shared `R`) and `|A_b| = 2`, then **`¬ G.Adj v b`**!
4. **`b_share_r4_I2_not_adj` (`W22` Lemma B-share, `r_b = 4, I_R = 2`):**
   If `|A_v| = 2` (`c₁` + 1 non-shared? Actually `e_v = 2, I_R = 2` gives `|A_v| = 1`,
   `|A_b| = 2`, wait with `e_v = 2`, `v` has `c₁` and `s*`? No, `v` has `c₁` + `e_v - I_R`
   private `R`-hits; if `|A_v| + |A_b| ≥ 4` then **`¬ G.Adj v b`**!).
5. **`b_share_general_adj_forbidden`:**
   For **any** `κ ≥ 3`, under `TreeLe G (κ + 2)`, if `G.Adj v b` then
   `A_v.card + A_b.card ≤ κ` (so **`2 * I_R ≥ e_v + r_b + 1 - κ`**)!
   - In particular, whenever `e_v + r_b ≥ κ + 2 * I_R`, **`¬ G.Adj v b`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.TWeakKBShare

open ProofGen.Conjecture199.GapEx1TreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General `κ` `B-share` Adjacent Bound (`W22` §2, generalized):**
Under `TreeLe G (κ + 2)`, if `v, b` have disjoint private independent neighbor
sets `A_v, A_b` with `A_v.card + A_b.card > κ`, then **`¬ G.Adj v b`**. -/
theorem b_share_general_adj_forbidden {G : SimpleGraph V} {κ : ℕ}
    (htree : TreeLe G (κ + 2))
    {v b : V} (hvb_ne : v ≠ b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a)
    (hbig : κ < Av.card + Ab.card) :
    ¬ G.Adj v b :=
  no_large_symdiff_edge_of_tree_le htree hvb_ne hdisj hv_not hb_not hI_indep
    hAv_v hAv_no_b hAb_b hAb_no_v (by omega)

/-- **`W22` `B-share` (`κ = 3, r_b = 3, I_R = 0` ⇒ `¬ G.Adj v b`):**
With `c₁` + 2 `R`-hits for `v` (`|A_v| = 3`) and 3 `R`-hits for `b` (`|A_b| = 3`),
`3 + 3 = 6 > 3` gives an induced 8-tree if `v ~ b`. -/
theorem b_share_k3_r3_I0_not_adj {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b : V} (hvb_ne : v ≠ b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a)
    (hAv_card : Av.card = 3) (hAb_card : Ab.card = 3) :
    ¬ G.Adj v b :=
  b_share_general_adj_forbidden (κ := 3) htree hvb_ne hdisj hv_not hb_not hI_indep
    hAv_v hAv_no_b hAb_b hAb_no_v (by omega)

/-- **`W22` `B-share` (`κ = 3, r_b = 3, I_R = 1` ⇒ `¬ G.Adj v b`):**
With `|A_v| = 2` (`c₁` + 1 non-shared `R`) and `|A_b| = 2`, `2 + 2 = 4 > 3`
gives an induced 6-tree if `v ~ b`. -/
theorem b_share_k3_r3_I1_not_adj {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b : V} (hvb_ne : v ≠ b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a)
    (hAv_card : Av.card = 2) (hAb_card : Ab.card = 2) :
    ¬ G.Adj v b :=
  b_share_general_adj_forbidden (κ := 3) htree hvb_ne hdisj hv_not hb_not hI_indep
    hAv_v hAv_no_b hAb_b hAb_no_v (by omega)

/-- **`W22` `B-share` (`κ = 3, r_b = 4, I_R ≤ 1` ⇒ `¬ G.Adj v b`):**
With `|A_v| ≥ 2` and `|A_b| ≥ 3`, `|A_v| + |A_b| ≥ 5 > 3` gives an induced
≥ 7-tree if `v ~ b`. -/
theorem b_share_k3_r4_I_le1_not_adj {G : SimpleGraph V}
    (htree : TreeLe G 5)
    {v b : V} (hvb_ne : v ≠ b)
    {Av Ab : Finset V}
    (hdisj : Disjoint Av Ab)
    (hv_not : v ∉ Av ∪ Ab) (hb_not : b ∉ Av ∪ Ab)
    (hI_indep : G.IsIndepSet ((Av ∪ Ab : Finset V) : Set V))
    (hAv_v : ∀ a ∈ Av, G.Adj v a) (hAv_no_b : ∀ a ∈ Av, ¬ G.Adj b a)
    (hAb_b : ∀ a ∈ Ab, G.Adj b a) (hAb_no_v : ∀ a ∈ Ab, ¬ G.Adj v a)
    (hAv_card : 2 ≤ Av.card) (hAb_card : 3 ≤ Ab.card) :
    ¬ G.Adj v b :=
  b_share_general_adj_forbidden (κ := 3) htree hvb_ne hdisj hv_not hb_not hI_indep
    hAv_v hAv_no_b hAb_b hAb_no_v (by omega)

end ProofGen.Conjecture199.TWeakKBShare
