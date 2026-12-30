import Mathlib.Combinatorics.SimpleGraph.Clique
import ProofGen.Conjecture199.Conjecture199BJPetersen
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Petersen Graph Structural Properties (Module #98)

Establishes the exact Bigalke–Jung (1979) Satz 3 / Lemma 13 numerical invariants
of `petersenGraph` (`GP(5,2)` on `Fin 10`):
1. `petersen_deg_eq_three`: every vertex has degree 3 (3-regular).
2. `petersen_no_triangle` & `petersen_no_four_cycle`: girth ≥ 5.
3. `petersen_indep_le_four` & `petersen_indepNum_eq_four`: `α(P) = 4`
   (by the 2+2 split into the outer 5-cycle and inner 5-star, plus witness `{0,2,8,9}`).
4. `petersen_cycle9`: explicit 9-cycle embedding `IsCycleEmb petersenGraph 9 petCycle9`
   (leaving out vertex `9`), with its attachment set on `H = {9}`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJPetersenProps

open SimpleGraph ProofGen.Conjecture199.BJPetersen ProofGen.Conjecture199.BJLemma1

/-- Every vertex of the Petersen graph has degree 3. -/
theorem petersen_deg_eq_three (v : Fin 10) :
    (Finset.univ.filter (fun w : Fin 10 => petersenGraph.Adj v w)).card = 3 := by
  fin_cases v <;> decide

/-- The Petersen graph is triangle-free. -/
theorem petersen_no_triangle (a b c : Fin 10)
    (hab : petersenGraph.Adj a b) (hbc : petersenGraph.Adj b c) :
    ¬ petersenGraph.Adj a c := by
  revert a b c
  decide

/-- The Petersen graph has no 4-cycle (hence girth ≥ 5). -/
theorem petersen_no_four_cycle (a b c d : Fin 10)
    (hab : petersenGraph.Adj a b) (hbc : petersenGraph.Adj b c)
    (hcd : petersenGraph.Adj c d) (hda : petersenGraph.Adj d a) :
    a = c ∨ b = d := by
  revert a b c d
  decide

/-- The outer 5-cycle `{0,1,2,3,4}` meets any independent set in at most 2 vertices. -/
lemma indep_inter_outer_le_two {S : Finset (Fin 10)}
    (hS : petersenGraph.IsIndepSet (S : Set (Fin 10))) :
    (S.filter (fun v : Fin 10 => v.val < 5)).card ≤ 2 := by
  have hno : ∀ a b : Fin 10, a.val < 5 → b.val < 5 →
      petersenGraph.Adj a b → ¬ (a ∈ S ∧ b ∈ S) := by
    intro a b _ _ hab ⟨ha, hb⟩
    exact hS ha hb (petersenGraph.ne_of_adj hab) hab
  by_contra hgt
  have h3 : 3 ≤ (S.filter (fun v : Fin 10 => v.val < 5)).card := by omega
  have hpair : ∃ a ∈ S.filter (fun v : Fin 10 => v.val < 5),
      ∃ b ∈ S.filter (fun v : Fin 10 => v.val < 5), petersenGraph.Adj a b := by
    have hnot : ∀ T : Finset (Fin 10),
        T ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 10)) →
        3 ≤ T.card →
        ∃ a ∈ T, ∃ b ∈ T, petersenGraph.Adj a b := by
      decide
    refine hnot _ ?_ h3
    intro v hv
    have hvlt := (Finset.mem_filter.mp hv).2
    fin_cases v <;> simp_all
  obtain ⟨a, ha, b, hb, hab⟩ := hpair
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  exact hno a b ha'.2 hb'.2 hab ⟨ha'.1, hb'.1⟩

/-- The inner 5-star `{5,6,7,8,9}` meets any independent set in at most 2 vertices. -/
lemma indep_inter_inner_le_two {S : Finset (Fin 10)}
    (hS : petersenGraph.IsIndepSet (S : Set (Fin 10))) :
    (S.filter (fun v : Fin 10 => ¬ v.val < 5)).card ≤ 2 := by
  have hno : ∀ a b : Fin 10, ¬ a.val < 5 → ¬ b.val < 5 →
      petersenGraph.Adj a b → ¬ (a ∈ S ∧ b ∈ S) := by
    intro a b _ _ hab ⟨ha, hb⟩
    exact hS ha hb (petersenGraph.ne_of_adj hab) hab
  by_contra hgt
  have h3 : 3 ≤ (S.filter (fun v : Fin 10 => ¬ v.val < 5)).card := by omega
  have hpair : ∃ a ∈ S.filter (fun v : Fin 10 => ¬ v.val < 5),
      ∃ b ∈ S.filter (fun v : Fin 10 => ¬ v.val < 5), petersenGraph.Adj a b := by
    have hnot : ∀ T : Finset (Fin 10),
        T ⊆ ({5, 6, 7, 8, 9} : Finset (Fin 10)) →
        3 ≤ T.card →
        ∃ a ∈ T, ∃ b ∈ T, petersenGraph.Adj a b := by
      decide
    refine hnot _ ?_ h3
    intro v hv
    have hvge := (Finset.mem_filter.mp hv).2
    fin_cases v <;> simp_all
  obtain ⟨a, ha, b, hb, hab⟩ := hpair
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  exact hno a b ha'.2 hb'.2 hab ⟨ha'.1, hb'.1⟩

/-- Every independent set of the Petersen graph has cardinality at most 4. -/
theorem petersen_indep_le_four {S : Finset (Fin 10)}
    (hS : petersenGraph.IsIndepSet (S : Set (Fin 10))) :
    S.card ≤ 4 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun v : Fin 10 => v.val < 5)
  have h1 := indep_inter_outer_le_two hS
  have h2 := indep_inter_inner_le_two hS
  omega

/-- `{0, 2, 8, 9}` is an independent set of size 4 in the Petersen graph. -/
theorem petersen_indep_four_witness :
    ({0, 2, 8, 9} : Finset (Fin 10)).card = 4 ∧
    petersenGraph.IsIndepSet (({0, 2, 8, 9} : Finset (Fin 10)) : Set (Fin 10)) := by
  refine ⟨by decide, ?_⟩
  intro a ha b hb hne hadj
  have ha' : a ∈ ({0, 2, 8, 9} : Finset (Fin 10)) := ha
  have hb' : b ∈ ({0, 2, 8, 9} : Finset (Fin 10)) := hb
  revert a b ha' hb' hne hadj
  decide

/-- The independence number of the Petersen graph is exactly 4. -/
theorem petersen_indepNum_eq_four : petersenGraph.indepNum = 4 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := petersenGraph)
    rw [← hS.card_eq]
    exact petersen_indep_le_four hS.isIndepSet
  · obtain ⟨hcard, hind⟩ := petersen_indep_four_witness
    rw [← hcard]
    exact hind.card_le_indepNum

/-- Explicit 9-cycle in `petersenGraph` omitting vertex `9`:
`1 - 6 - 8 - 5 - 7 - 2 - 3 - 4 - 0 - 1`. -/
def petCycle9 : Fin 9 → Fin 10
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 0

/-- `petCycle9` is a valid 9-cycle embedding in `petersenGraph`. -/
theorem petersen_isCycleEmb_nine : IsCycleEmb petersenGraph 9 petCycle9 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [petCycle9]
  · intro i
    fin_cases i <;> decide

/-- `petCycle9` omits vertex `9`. -/
theorem petCycle9_omits_nine (i : Fin 9) : petCycle9 i ≠ 9 := by
  fin_cases i <;> decide

end ProofGen.Conjecture199.BJPetersenProps
