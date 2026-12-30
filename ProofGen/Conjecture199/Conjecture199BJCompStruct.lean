import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJComponent

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Structure (Module #40)

Component-level restatement of the first structural facts of the Bigalke–Jung Satz 3
proof: for a longest cycle `cyc` and a connected component `H` of `G - C`,

- `AttIdx G cyc H i` means that `cyc i` has a neighbour in `H`;
- no two consecutive cycle vertices are both attachments of the same component `H`
  (`false_of_att_consec`);
- no vertex of `H` is adjacent to the successor or predecessor of an attachment vertex
  (`att_no_adj_succ`, `att_no_adj_pred`).

This is the component analogue of the single-vertex facts formalized earlier in
`Conjecture199BJLemma1`.
-/

namespace ProofGen.Conjecture199.BJCompStruct

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent

variable {V : Type*}

/-- `cyc i` is an attachment vertex of the component `H` on the cycle `cyc`. -/
def AttIdx (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) (i : Fin L) : Prop :=
  ∃ x ∈ H, G.Adj (cyc i) x

/-- **No two consecutive attachments of one component.** If `H` is a connected component
off a longest cycle `cyc`, then `cyc a` and `cyc (cSucc a)` cannot both have a neighbour
in `H`. -/
theorem false_of_att_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a : Fin L} (ha : AttIdx G cyc H a) (ha' : AttIdx G cyc H (cSucc a)) : False := by
  obtain ⟨x, hxH, hxadj⟩ := ha
  obtain ⟨y, hyH, hyadj⟩ := ha'
  obtain ⟨k, Q, hQinj, hQH, hQ0, hQlast, hQadj⟩ := exists_H_path hconn hxH hyH
  have hQdisj : ∀ (j : Fin (k + 1)) (i : Fin L), Q j ≠ cyc i := by
    intro j i hji
    exact hdisj (Q j) (hQH j) i hji
  have hstart : G.Adj (cyc a) (Q ⟨0, Nat.zero_lt_succ k⟩) := by
    rw [hQ0]; exact hxadj
  have hend : G.Adj (Q ⟨k, Nat.lt_succ_self k⟩) (cyc (cSucc a)) := by
    rw [hQlast]; exact hyadj.symm
  exact false_of_insert_path_consec hmax hQinj hQdisj hQadj hstart hend

/-- **Successor non-adjacency.** If `cyc a` is an attachment of `H`, no vertex of `H`
is adjacent to `cyc (cSucc a)`. -/
theorem att_no_adj_succ {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a : Fin L} (ha : AttIdx G cyc H a) {x : V} (hx : x ∈ H) :
    ¬ G.Adj x (cyc (cSucc a)) := by
  intro hxadj
  exact false_of_att_consec hmax hconn hdisj ha ⟨x, hx, hxadj.symm⟩

/-- **Predecessor non-adjacency.** If `cyc a` is an attachment of `H`, no vertex of `H`
is adjacent to `cyc (cPred a)`. -/
theorem att_no_adj_pred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a : Fin L} (ha : AttIdx G cyc H a) {x : V} (hx : x ∈ H) :
    ¬ G.Adj x (cyc (cPred a)) := by
  intro hxadj
  have ha' : AttIdx G cyc H a := ha
  have := false_of_att_consec hmax hconn hdisj (a := cPred a)
    ⟨x, hx, hxadj.symm⟩ (by simpa [cSucc_cPred] using ha')
  exact this

/-- **No vertex of `H` can attach to a cycle vertex and its successor.** -/
theorem false_of_adj_attach_succ {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a : Fin L} (ha : AttIdx G cyc H a) {x : V} (hx : x ∈ H)
    (hxs : G.Adj x (cyc (cSucc a))) : False :=
  att_no_adj_succ hmax hconn hdisj ha hx hxs

end ProofGen.Conjecture199.BJCompStruct
