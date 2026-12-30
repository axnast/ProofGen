import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompOpp
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4TwoCompSameAuto

/-!
# WOWII Conjecture 199 — A.1: Master `2`-Cut `2`-Component Dispatcher (Module #346)

By **#265** (`two_cut_two_comps_dominates_one`) and `2`-connectivity, in ANY
`2`-cut `{s1, s2}` splitting `G` into `2` disjoint nonempty closed connected
components `C1, C2` under `TreeLe G 4`:
- `s1` dominates ALL of `C1` OR ALL of `C2`, AND
- `s2` dominates ALL of `C1` OR ALL of `C2`!

This module **automatically dispatches ALL 4 domination patterns**:
1. **`s1` dominates `C1` and `s2` dominates `C2`** → **CLOSED by #266** (`hamPath_of_two_cut_two_comps_opp_dom`)!
2. **`s1` dominates `C2` and `s2` dominates `C1`** → **CLOSED by #266** (`C1 ↔ C2`)!
3. **`s1` dominates `C1` and `s1` dominates `C2`** → **CLOSED by #335** (`hamPath_of_two_cut_same_dom_FULL`)!
4. **`s2` dominates `C1` and `s2` dominates `C2`** → **CLOSED by #335** (`s1 ↔ s2`)!

Therefore, **EITHER `G` unconditionally has a Hamiltonian path**, **OR** (up to
swapping `C1 ↔ C2`) **BOTH `s1` and `s2` dominate ALL of `C1`** (and neither
dominates `C2`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4TwoCompMaster

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Sep
open ProofGen.Conjecture199.Kappa2Tree4TwoComp
open ProofGen.Conjecture199.Kappa2Tree4TwoCompOpp
open ProofGen.Conjecture199.Kappa2Tree4TwoCompSameAuto

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master `2`-cut `2`-component classification & closure (Module #346):**
Every `2`-cut `{s1, s2}` splitting `G` into `2` disjoint nonempty closed connected
components `C1, C2` under `TreeLe G 4` is EITHER **100% unconditionally traceable**
(via `#266` or `#335`), OR has **both `s1, s2` dominating one component** and
**neither dominating the other**! -/
theorem two_cut_two_comps_traceable_or_both_dom_one {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (htree : TreeLe G 4)
    {s1 s2 : V} (hs12 : s1 ≠ s2)
    {C1 C2 : Finset V}
    (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty)
    (hs1C1 : s1 ∉ C1) (hs2C1 : s2 ∉ C1)
    (hs1C2 : s1 ∉ C2) (hs2C2 : s2 ∉ C2)
    (h12 : Disjoint C1 C2)
    (hclosed1 : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → G.Adj x y → y = s1 ∨ y = s2)
    (hclosed2 : ∀ x ∈ C2, ∀ y : V, y ∉ C2 → G.Adj x y → y = s1 ∨ y = s2)
    (hconn1 : (G.induce (C1 : Set V)).Connected)
    (hconn2 : (G.induce (C2 : Set V)).Connected)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x ∈ C1 ∨ x ∈ C2) :
    (∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) ∨
    ((∀ x ∈ C1, G.Adj s1 x) ∧ (∀ x ∈ C1, G.Adj s2 x) ∧
      (∃ x ∈ C2, ¬ G.Adj s1 x) ∧ (∃ x ∈ C2, ¬ G.Adj s2 x)) ∨
    ((∀ x ∈ C2, G.Adj s1 x) ∧ (∀ x ∈ C2, G.Adj s2 x) ∧
      (∃ x ∈ C1, ¬ G.Adj s1 x) ∧ (∃ x ∈ C1, ¬ G.Adj s2 x)) := by
  obtain ⟨o1, ho1⟩ := hC1ne
  obtain ⟨o2, ho2⟩ := hC2ne
  obtain ⟨c11, hc11, hs1c11⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 ⟨o1, ho1⟩ hs1C1 hs2C1 hclosed1
    ⟨o2, Finset.disjoint_left.mp h12.symm ho2, fun h => hs1C2 (h ▸ ho2), fun h => hs2C2 (h ▸ ho2)⟩
  obtain ⟨c12, hc12, hs1c12⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12 ⟨o2, ho2⟩ hs1C2 hs2C2 hclosed2
    ⟨o1, Finset.disjoint_left.mp h12 ho1, fun h => hs1C1 (h ▸ ho1), fun h => hs2C1 (h ▸ ho1)⟩
  obtain ⟨c21, hc21, hs2c21⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm ⟨o1, ho1⟩ hs2C1 hs1C1
    (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
    ⟨o2, Finset.disjoint_left.mp h12.symm ho2, fun h => hs2C2 (h ▸ ho2), fun h => hs1C2 (h ▸ ho2)⟩
  obtain ⟨c22, hc22, hs2c22⟩ := two_cut_vertex_has_nbr_in_comp hG hκ2 hs12.symm ⟨o2, ho2⟩ hs2C2 hs1C2
    (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm)
    ⟨o1, Finset.disjoint_left.mp h12 ho1, fun h => hs2C1 (h ▸ ho1), fun h => hs1C1 (h ▸ ho1)⟩
  have hno12 : ∀ x ∈ C1, ∀ y ∈ C2, ¬ G.Adj x y := fun x hx y hy hadj => by
    rcases hclosed1 x hx y (Finset.disjoint_left.mp h12.symm hy) hadj with h | h
    · exact hs1C2 (h ▸ hy)
    · exact hs2C2 (h ▸ hy)
  have hd1 := two_cut_two_comps_dominates_one htree hs1C1 hs1C2 hs2C2 h12 hclosed1
    hconn1 hconn2 hc11 hc12 hs1c11 hs1c12
  have hd2 := two_cut_two_comps_dominates_one htree hs2C1 hs2C2 hs1C2 h12
    (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm) hconn1 hconn2 hc21 hc22 hs2c21 hs2c22
  rcases hd1 with h11 | h12_d <;> rcases hd2 with h21 | h22_d
  · -- s1, s2 both dominate C1
    by_cases he1 : ∀ x ∈ C2, G.Adj s1 x
    · exact Or.inl (hamPath_of_two_cut_same_dom_FULL hG hκ2 htree hs12
        ⟨o1, ho1⟩ ⟨o2, ho2⟩ hconn1 hconn2 hs1C1 hs2C1 hs1C2 hs2C2 h12 hcover
        h11 he1 hno12 hclosed1 hclosed2)
    · by_cases he2 : ∀ x ∈ C2, G.Adj s2 x
      · exact Or.inl (hamPath_of_two_cut_same_dom_FULL hG hκ2 htree hs12.symm
          ⟨o1, ho1⟩ ⟨o2, ho2⟩ hconn1 hconn2 hs2C1 hs1C1 hs2C2 hs1C2 h12
          (fun x => by rcases hcover x with h | h | h | h <;>
            [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h));
             exact Or.inr (Or.inr (Or.inr h))])
          h21 he2 hno12
          (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
          (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm))
      · push Not at he1 he2
        exact Or.inr (Or.inl ⟨h11, h21, he1, he2⟩)
  · -- s1 dominates C1, s2 dominates C2 -> #266!
    exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12
      ⟨o1, ho1⟩ ⟨o2, ho2⟩ hs1C1 hs2C1 hs1C2 hs2C2 h12 hclosed1 hclosed2
      hconn1 hconn2 h11 h22_d hcover)
  · -- s1 dominates C2, s2 dominates C1 -> #266 (C1 ↔ C2)!
    exact Or.inl (hamPath_of_two_cut_two_comps_opp_dom hG hκ2 htree hs12
      ⟨o2, ho2⟩ ⟨o1, ho1⟩ hs1C2 hs2C2 hs1C1 hs2C1 h12.symm hclosed2 hclosed1
      hconn2 hconn1 h12_d h21
      (fun x => by rcases hcover x with h | h | h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h));
         exact Or.inr (Or.inr (Or.inl h))]))
  · -- s1, s2 both dominate C2
    by_cases he1 : ∀ x ∈ C1, G.Adj s1 x
    · exact Or.inl (hamPath_of_two_cut_same_dom_FULL hG hκ2 htree hs12
        ⟨o1, ho1⟩ ⟨o2, ho2⟩ hconn1 hconn2 hs1C1 hs2C1 hs1C2 hs2C2 h12 hcover
        he1 h12_d hno12 hclosed1 hclosed2)
    · by_cases he2 : ∀ x ∈ C1, G.Adj s2 x
      · exact Or.inl (hamPath_of_two_cut_same_dom_FULL hG hκ2 htree hs12.symm
          ⟨o1, ho1⟩ ⟨o2, ho2⟩ hconn1 hconn2 hs2C1 hs1C1 hs2C2 hs1C2 h12
          (fun x => by rcases hcover x with h | h | h | h <;>
            [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h));
             exact Or.inr (Or.inr (Or.inr h))])
          he2 h22_d hno12
          (fun x hx y hy ha => (hclosed1 x hx y hy ha).symm)
          (fun x hx y hy ha => (hclosed2 x hx y hy ha).symm))
      · push Not at he1 he2
        exact Or.inr (Or.inr ⟨h12_d, h22_d, he1, he2⟩)

end ProofGen.Conjecture199.Kappa2Tree4TwoCompMaster
