import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjEndsClose
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjAdMaster
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjResidual

/-!
# WOWII Conjecture 199 — A.1: Grand Master Closure Dispatcher for `|C1| = 1, G.Adj s1 s2` (Module #368)

Chains **ALL** verified `|C1| = 1, G.Adj s1 s2` reroutings (`#290, #311, #332, #333,
#345, #350, #354, #359, #363, #365, #367`) into a single unified theorem
**`hamPath_deg2_adj_GRAND_MASTER`** — covering **21 explicit closing patterns**:
- 7 single-chord closers (`a~c`, `b~d`, `c~x0`, `y0~b`, `y0~x0`, `x0~d`, `y0~a`),
- 4 zero-extra-chord double-star closers (`a~b ∧ c~y0`, `c~d ∧ x0~b`, `a~b ∧ s1~c`, `s2~b ∧ c~d`),
- 6 remaining `{x0, y0}–{s1, s2, b, c}` closers under `G.Adj a d` (`#359`),
- 4 `{x0, y0}–{s1, s2}` closers under `G.Adj a b ∧ G.Adj c d` (`#363`).

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjGrandMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjEndsClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjAdMaster
open ProofGen.Conjecture199.Kappa2Tree4Deg2AdjResidual

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unified 21-pattern grand master dispatcher for `|C1| = 1, G.Adj s1 s2` (Module #368).** -/
theorem hamPath_deg2_adj_GRAND_MASTER {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 x0 y0 a b c d : V}
    (hs12_adj : G.Adj s1 s2)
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
    G.Adj s2 a ∨
    G.Adj s1 d ∨
    (G.Adj a d ∧ ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj x0 b ∧ ¬ G.Adj x0 c ∧
      ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2 ∧ ¬ G.Adj y0 b ∧ ¬ G.Adj y0 c) ∨
    (G.Adj s2 b ∧ G.Adj s1 c) ∨
    (G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj x0 s1 ∧ ¬ G.Adj x0 s2 ∧ ¬ G.Adj y0 s1 ∧ ¬ G.Adj y0 s2) := by
  rcases hamPath_deg2_adj_x0d_y0a_dispatch htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
    pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
      hham | ⟨hnac, hnbd, _, _, _, _, _, _, _, _⟩
  · exact Or.inl hham
  · by_cases hs2a : G.Adj s2 a
    · exact Or.inr (Or.inl hs2a)
    · by_cases hs1d : G.Adj s1 d
      · exact Or.inr (Or.inr (Or.inl hs1d))
      · by_cases had : G.Adj a d
        · rcases hamPath_deg2_adj_ad_8edge_master hvs1 hvs2.symm has1 hbs1 hs2c hs2d had
            pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov with
              hham | h8
          · exact Or.inl hham
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨had, h8⟩)))
        · rcases hamPath_deg2_adj_ds_4way_dispatch htree hs12_adj hvs1 hvs2 has1 hbs1 hs2c hs2d
            pA pM pB hndA hndM hndB hs12 hdisjAM hdisjAB hdisjMB hs1_not hs2_not hv_not hcov
            hnac hnbd hs2a hs1d had with
              hham | hsb | habcd
          · exact Or.inl hham
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsb))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habcd))))

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjGrandMaster
