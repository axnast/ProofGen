import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 - independence-bound kit (Module #66)

Elementary consequences of `AlphaLe G n` (no independent set of size greater
than `n`) used throughout the Bigalke-Jung component arguments:

* every finset with more than `n` vertices contains two distinct adjacent
  vertices;
* a finset of cardinality `n + 1` is not independent;
* more generally, a non-independent finset contains a distinct adjacent pair.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompAlphaKit

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `S` is not independent, it contains two distinct adjacent vertices. -/
theorem exists_adj_of_not_isIndepSet {G : SimpleGraph V} {S : Finset V}
    (h : ¬ G.IsIndepSet (S : Set V)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
  classical
  by_contra hno
  apply h
  intro x hx y hy hxy hadj
  exact hno ⟨x, by simpa using hx, y, by simpa using hy, hxy, hadj⟩

/-- Under `AlphaLe G n`, every finset of cardinality strictly greater than `n`
contains two distinct adjacent vertices. -/
theorem exists_adj_of_alphaLe_of_card_lt {G : SimpleGraph V} {n : ℕ}
    (halpha : AlphaLe G n) {S : Finset V} (hcard : n < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
  apply exists_adj_of_not_isIndepSet
  intro hind
  have hle : S.card ≤ n := halpha S hind
  omega

/-- Under `AlphaLe G n`, every finset of cardinality `n + 1` contains two
distinct adjacent vertices. -/
theorem exists_adj_of_alphaLe_succ {G : SimpleGraph V} {n : ℕ}
    (halpha : AlphaLe G n) {S : Finset V} (hcard : S.card = n + 1) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y :=
  exists_adj_of_alphaLe_of_card_lt halpha (by omega)

/-- Under `AlphaLe G n`, a finset of cardinality `n + 1` is not independent. -/
theorem not_isIndepSet_of_card_eq_succ {G : SimpleGraph V} {n : ℕ}
    (halpha : AlphaLe G n) {S : Finset V} (hcard : S.card = n + 1) :
    ¬ G.IsIndepSet (S : Set V) := by
  intro hind
  have hle : S.card ≤ n := halpha S hind
  omega

/-- If `S` is independent, `x ∉ S`, and `|S| = n`, then under `AlphaLe G n`
some vertex of `S` is adjacent to `x`. -/
theorem exists_adj_of_alphaLe_of_notMem_of_indep {G : SimpleGraph V} {n : ℕ}
    (halpha : AlphaLe G n) {S : Finset V} (hSind : G.IsIndepSet (S : Set V))
    (hcard : S.card = n) {x : V}
    (hx : x ∉ S) :
    ∃ y ∈ S, G.Adj x y := by
  classical
  by_contra hno
  have hno' : ∀ y ∈ S, ¬ G.Adj x y := by
    intro y hy hadj
    exact hno ⟨y, hy, hadj⟩
  have hind : G.IsIndepSet (((insert x S : Finset V) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    have ha' : a ∈ insert x S := by simpa using ha
    have hb' : b ∈ insert x S := by simpa using hb
    rcases Finset.mem_insert.mp ha' with rfl | haS
    · rcases Finset.mem_insert.mp hb' with rfl | hbS
      · exact hne rfl
      · exact hno' b hbS hadj
    · rcases Finset.mem_insert.mp hb' with rfl | hbS
      · exact hno' a haS hadj.symm
      · exact hSind haS hbS hne hadj
  have hle := halpha _ hind
  rw [Finset.card_insert_of_notMem hx, hcard] at hle
  omega

end ProofGen.Conjecture199.BJCompAlphaKit
