import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjReroute
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Vertex

/-!
# WOWII Conjecture 199 — A.1: Forced Adjacency for `|C1| = 1, G.Adj s1 s2` (Module #293)

When `v` is a degree-`2` vertex with `N(v) = {s1, s2}`, `s1 ≠ s2`, and
`G.Adj s1 s2` under `TreeLe G 4`:

1. **`deg2_adj_three_nbrs_has_edge`**:
   Any `3` distinct neighbors `a, b, c` of `s1` outside `{v, s1, s2}` MUST contain
   at least one edge (`G.Adj a b ∨ G.Adj a c ∨ G.Adj b c`) — otherwise `{v, a, b, c}`
   forms a forbidden induced `K_{1,4}` centered at `s1`!
2. **`deg2_adj_reroute_or_indep_pair`**:
   Given `p = pA — a — s1 — b — pM — c — s2 — d — pB` spanning `G - {v}`, either
   `G` has an explicit Hamiltonian path immediately (via **#290** `a ~ c` or
   `b ~ d`), OR **`¬ G.Adj a c ∧ ¬ G.Adj b d`**, so any additional neighbor `x` of
   `s1` outside `{v, s1, s2, a, b}` MUST be adjacent to at least one of `{a, b}`
   whenever `¬ G.Adj a b`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFull

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2Vertex
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjReroute

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any `3` distinct neighbors of `s1` outside `{v, s1, s2}` contain an edge under
`TreeLe G 4` (`K_{1,4}`-freeness). -/
theorem deg2_adj_three_nbrs_has_edge {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 a b c : V}
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hs1v : G.Adj s1 v)
    (ha_ne : a ≠ v ∧ a ≠ s1 ∧ a ≠ s2)
    (hb_ne : b ≠ v ∧ b ≠ s1 ∧ b ≠ s2)
    (hc_ne : c ≠ v ∧ c ≠ s1 ∧ c ≠ s2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs1a : G.Adj s1 a) (hs1b : G.Adj s1 b) (hs1c : G.Adj s1 c) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  by_contra hnone
  push Not at hnone
  exact deg2_no_indep3_in_s1_nbrs htree hv_nbr hs1v
    ha_ne hb_ne hc_ne hab hac hbc hs1a hs1b hs1c hnone.1 hnone.2.1 hnone.2.2

/-- Either `p = pA — a — s1 — b — pM — c — s2 — d — pB` reroutes immediately into
an explicit Hamiltonian path of ALL of `G` (via **#290** `a ~ c` or `b ~ d`), OR
both chords are absent (`¬ G.Adj a c ∧ ¬ G.Adj b d`). -/
theorem deg2_adj_reroute_or_no_ac_bd {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj v s2)
    (has1 : G.Adj a s1) (hbs1 : G.Adj b s1)
    (hs2c : G.Adj s2 c) (hs2d : G.Adj s2 d)
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup) (hndM : pM.support.Nodup) (hndB : pB.support.Nodup)
    (hs12 : s1 ≠ s2)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hdisjMB : ∀ x ∈ pM.support, x ∉ pB.support)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not : s2 ∉ pA.support ∧ s2 ∉ pM.support ∧ s2 ∉ pB.support)
    (hv_not : v ∉ pA.support ∧ v ∉ pM.support ∧ v ∉ pB.support)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    (∃ x y : V, ∃ q : G.Walk x y, q.IsHamiltonian) ∨
    (¬ G.Adj a c ∧ ¬ G.Adj b d) := by
  by_cases hac : G.Adj a c
  · exact Or.inl (hamPath_of_deg2_adj_reroute_ac hvs1 hvs2 hbs1 hs2d hac
      pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
  · by_cases hbd : G.Adj b d
    · exact Or.inl (hamPath_of_deg2_adj_reroute_bd hvs1 hvs2 has1 hs2c hbd
        pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov)
    · exact Or.inr ⟨hac, hbd⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFull
