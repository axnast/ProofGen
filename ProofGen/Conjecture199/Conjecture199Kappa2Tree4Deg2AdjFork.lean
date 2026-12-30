import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjGrandMaster

/-!
# WOWII Conjecture 199 — A.1: Double-Star Fork Forcing in Case 3 of `|C1| = 1, G.Adj s1 s2` (Module #371)

In the remaining residual **Case 3** of `#368` (`hamPath_deg2_adj_GRAND_MASTER`),
where `N(v) = {s1, s2}`, `s1 ~ a`, `s1 ~ b`, `s2 ~ c`, `s2 ~ d`, `a ~ d`,
and `{x0, y0}` has NO edge to `{s1, s2, b, c}`:

1. **`deg2_adj_fork_forces_ab`**:
   For ANY vertex `u` with `G.Adj u a`, `¬ G.Adj u s1`, `¬ G.Adj u b`, `¬ G.Adj u v`,
   `¬ G.Adj a v`, `¬ G.Adj b v` (all automatic from `N(v) = {s1, s2}`):
   the double star on edge **`a ~ s1`** with `A1 = {u}`, `A2 = {b, v}` forces **`G.Adj a b`**!
2. **`deg2_adj_fork_forces_cd`**:
   Symmetrically, for ANY vertex `w` with `G.Adj w d`, `¬ G.Adj w s2`, `¬ G.Adj w c`,
   `¬ G.Adj w v`, `¬ G.Adj d v`, `¬ G.Adj c v`:
   the double star on edge **`d ~ s2`** with `A1 = {w}`, `A2 = {c, v}` forces **`G.Adj c d`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFork

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Double star on edge `a ~ s1` with `A1 = {u}`, `A2 = {b, v}` forces `G.Adj a b` (Module #371).** -/
theorem deg2_adj_fork_forces_ab {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {u a s1 b v : V}
    (has1 : G.Adj a s1) (hua : G.Adj a u) (hs1b : G.Adj s1 b) (hs1v : G.Adj s1 v)
    (hus1 : ¬ G.Adj s1 u) (hub : ¬ G.Adj u b) (huv : ¬ G.Adj u v)
    (hav : ¬ G.Adj a v) (hbv : ¬ G.Adj b v)
    (hnd : ([u, a, s1, b, v] : List V).Nodup) :
    G.Adj a b := by
  by_contra hnab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hua_ne, hus1_ne, hub_ne, huv_ne⟩, ⟨has1_ne, hab_ne, hav_ne⟩,
          ⟨hs1b_ne, hs1v_ne⟩, hbv_ne, _⟩ := hnd
  let A1 : Finset V := {u}
  let A2 : Finset V := {b, v}
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [A1, A2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    subst hx1; rcases hx2 with h | h <;> [exact hub_ne h; exact huv_ne h]
  have ha_not : a ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hua_ne, hab_ne, hav_ne⟩
  have hs1_not : s1 ∉ A1 ∪ A2 := by
    simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hus1_ne, hs1b_ne, hs1v_ne⟩
  have hI : G.IsIndepSet ((A1 ∪ A2 : Finset V) : Set V) := by
    intro x hx z hz hxz h
    simp only [Finset.mem_coe, A1, A2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hz
    rcases hx with rfl | (rfl | rfl) <;> rcases hz with rfl | (rfl | rfl)
    · exact hxz rfl
    · exact hub h
    · exact huv h
    · exact hub h.symm
    · exact hxz rfl
    · exact hbv h
    · exact huv h.symm
    · exact hbv h.symm
    · exact hxz rfl
  have hle := double_star_priv_le_two_of_tree_le_4 htree has1 hdisj ha_not hs1_not hI
    (fun x hx => by simp only [A1, Finset.mem_singleton] at hx; subst hx; exact hua)
    (fun x hx => by simp only [A1, Finset.mem_singleton] at hx; subst hx; exact hus1)
    (fun x hx => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hs1b; exact hs1v])
    (fun x hx => by
      simp only [A2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hnab; exact hav])
  have hc1 : A1.card = 1 := Finset.card_singleton u
  have hc2 : A2.card = 2 := Finset.card_pair hbv_ne
  omega

/-- **2. Symmetric double star on edge `d ~ s2` with `A1 = {w}`, `A2 = {c, v}` forces `G.Adj c d` (Module #371).** -/
theorem deg2_adj_fork_forces_cd {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {w d s2 c v : V}
    (hds2 : G.Adj d s2) (hwd : G.Adj d w) (hs2c : G.Adj s2 c) (hs2v : G.Adj s2 v)
    (hws2 : ¬ G.Adj s2 w) (hwc : ¬ G.Adj w c) (hwv : ¬ G.Adj w v)
    (hdv : ¬ G.Adj d v) (hcv : ¬ G.Adj c v)
    (hnd : ([w, d, s2, c, v] : List V).Nodup) :
    G.Adj c d :=
  (deg2_adj_fork_forces_ab htree hds2 hwd hs2c hs2v hws2 hwc hwv hdv hcv hnd).symm

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjFork
