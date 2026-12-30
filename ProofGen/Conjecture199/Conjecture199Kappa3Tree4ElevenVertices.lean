import ProofGen.Conjecture199.Conjecture199Kappa3Tree4NoTight

/-!
# WOWII Conjecture 199 — A.1: Strict `n ≥ 11` Bound & Longest-Path `P₅` Chord Law (Module #370)

1. **`kappa3_tree4_non_traceable_eleven_vertices`**:
   Combines **`#357`** (`kappa3_tree4_non_traceable_ten_vertices`) and **`#369`**
   (`kappa3_tree4_no_tight_2alpha`): every hypothetical non-traceable `3`-connected
   `TreeLe G 4` graph satisfies:
   - **`5 ≤ G.indepNum`**
   - **`2 * G.indepNum + 1 ≤ Fintype.card V`** (strictly beating `#357`'s `2α ≤ n`!)
   - **`11 ≤ Fintype.card V`** (strictly beating `#357`'s `10 ≤ n`!)
2. **`tree4_attachment_pair_chord`**:
   For ANY vertex `z` and distinct vertices `u1, u2, x1, x2` (all distinct from `z`)
   forming `x1 — u1 — z — u2 — x2` with `¬ G.Adj x1 x2`, `¬ G.Adj z x1`, `¬ G.Adj z x2`,
   **`TreeLe G 4` forces `G.Adj u1 u2 ∨ G.Adj u1 x2 ∨ G.Adj u2 x1`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree4ElevenVertices

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core
open ProofGen.Conjecture199.Kappa3Tree4Traceable
open ProofGen.Conjecture199.Kappa3Tree4DoubleCount
open ProofGen.Conjecture199.Kappa3Tree4NoTight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. Every hypothetical non-traceable `3`-connected `TreeLe G 4` graph has
`α ≥ 5`, `2α + 1 ≤ n`, and `n ≥ 11` (Module #370).** -/
theorem kappa3_tree4_non_traceable_eleven_vertices {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hκ3 : 3 ≤ vertexConnectivity G)
    (hn3 : 3 ≤ Fintype.card V) (htree : TreeLe G 4)
    (hnt : ¬ ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian) :
    5 ≤ G.indepNum ∧ 2 * G.indepNum + 1 ≤ Fintype.card V ∧ 11 ≤ Fintype.card V := by
  obtain ⟨_, hα5, _, _, _, _, _⟩ :=
    kappa3_tree4_non_traceable_exact_bounds hG hκ3 hn3 htree hnt
  have ⟨h2α, _⟩ := kappa3_tree4_non_traceable_ten_vertices hG hκ3 hn3 htree hnt
  have hne : 2 * G.indepNum ≠ Fintype.card V :=
    kappa3_tree4_no_tight_2alpha hG hκ3 htree hα5
  exact ⟨hα5, by omega, by omega⟩

/-- **2. `P₅` chord law on any pair of `K`-attachment vertices (Module #370):**
On `x1 — u1 — z — u2 — x2` with `{z, x1, x2}` independent, `TreeLe G 4` forces
`G.Adj u1 u2 ∨ G.Adj u1 x2 ∨ G.Adj u2 x1`. -/
theorem tree4_attachment_pair_chord {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {z u1 u2 x1 x2 : V}
    (hx1u1 : G.Adj x1 u1) (hu1z : G.Adj u1 z)
    (hzu2 : G.Adj z u2) (hu2x2 : G.Adj u2 x2)
    (hzx1 : ¬ G.Adj z x1) (hzx2 : ¬ G.Adj z x2) (hx1x2 : ¬ G.Adj x1 x2)
    (hnd : ([x1, u1, z, u2, x2] : List V).Nodup) :
    G.Adj u1 u2 ∨ G.Adj u1 x2 ∨ G.Adj u2 x1 := by
  by_contra h
  push Not at h
  obtain ⟨hu12, hu1x2, hu2x1⟩ := h
  exact no_induced_p5_of_tree_le_4 htree
    (v0 := x1) (v1 := u1) (v2 := z) (v3 := u2) (v4 := x2)
    hx1u1 hu1z hzu2 hu2x2
    (fun ha => hzx1 ha.symm)
    (fun ha => hu2x1 ha.symm)
    hx1x2
    hu12
    hu1x2
    hzx2
    hnd

end ProofGen.Conjecture199.Kappa3Tree4ElevenVertices
