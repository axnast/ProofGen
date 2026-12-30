import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# WOWII Conjecture 199 - Bigalke-Jung Petersen graph (Module #52)

Bigalke-Jung (1979) Satz 3 excludes the Petersen graph.  Mathlib has no
Petersen graph, so we define it explicitly on `Fin 10` as the standard
generalized Petersen graph `GP(5,2)` (outer 5-cycle, inner 5-star, five spokes).

The only property needed for the Conjecture 199 chain is that the Petersen
graph has no universal vertex, hence no graph with a universal vertex (in
particular the cone `G + K1` used in Lemma U) is isomorphic to it.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJPetersen

open SimpleGraph

/-- Adjacency of the standard Petersen graph `GP(5,2)` on `Fin 10`:
`0..4` form the outer 5-cycle (steps `±1`), `5..9` the inner 5-star
(steps `±2`), and `i` is joined to `i+5` (spokes). -/
def petAdj (x y : Fin 10) : Prop :=
  (x.val / 5 = y.val / 5 ∧
    (if x.val / 5 = 0 then
      (x.val % 5 = (y.val % 5 + 1) % 5 ∨ y.val % 5 = (x.val % 5 + 1) % 5)
     else
      (x.val % 5 = (y.val % 5 + 2) % 5 ∨ y.val % 5 = (x.val % 5 + 2) % 5))) ∨
  (x.val % 5 = y.val % 5 ∧ x.val / 5 ≠ y.val / 5)

instance instDecPetAdjVal (x y : Fin 10) : Decidable (petAdj x y) := by
  unfold petAdj; infer_instance

lemma petAdj_symm (x y : Fin 10) : petAdj x y ↔ petAdj y x := by
  fin_cases x <;> fin_cases y <;> decide

lemma petAdj_irrefl (x : Fin 10) : ¬ petAdj x x := by
  fin_cases x <;> decide

/-- The Petersen graph on `Fin 10`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petAdj
  symm := ⟨fun _ _ h => (petAdj_symm _ _).mp h⟩
  loopless := ⟨petAdj_irrefl⟩

instance instDecPetAdj (v w : Fin 10) : Decidable (petersenGraph.Adj v w) :=
  inferInstanceAs (Decidable (petAdj v w))

/-- Every vertex of the Petersen graph has a non-neighbour. -/
lemma petersen_not_universal (v : Fin 10) :
    ∃ w : Fin 10, w ≠ v ∧ ¬ petersenGraph.Adj v w := by
  fin_cases v <;> decide

/-- A finite graph is a Petersen graph if it is isomorphic to `petersenGraph`. -/
def IsPetersen {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g petersenGraph)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **No graph with a universal vertex is the Petersen graph** (used to discharge
the Petersen exception for the cone `G + K1` in the Lemma U reduction). -/
theorem not_isPetersen_of_universal {G : SimpleGraph V} {x : V}
    (hx : ∀ y, y ≠ x → G.Adj x y) : ¬ IsPetersen G := by
  intro hP
  obtain ⟨e⟩ := hP
  obtain ⟨w, hwne, hwnadj⟩ := petersen_not_universal (e x)
  obtain ⟨y, rfl⟩ := e.toEquiv.surjective w
  have hyx : y ≠ x := fun hy => hwne (by simp [hy])
  exact hwnadj (e.map_rel_iff.mpr (hx y hyx))

end ProofGen.Conjecture199.BJPetersen