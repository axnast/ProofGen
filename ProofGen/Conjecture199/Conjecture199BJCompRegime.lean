import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199BJCompLemma1
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component `S1`–`S2` Regime (Module #42)

Combines the component-level setup of Modules #39–#41 with the equality-regime lemma
`bj_equality_regime` of Module #23:

For a longest cycle `cyc` and a connected component `H` of `G - C`, let `U` be the
finset of successors `cyc (cSucc i)` of all attachment indices `i` of `H`.
We prove unconditionally:
1. `comp_U_indep`: `U` is an independent set in `G`;
2. `comp_S1_indep`: for every `h ∈ H`, `insert h U` is independent;
3. `comp_equality_regime`: if `AlphaLe G (κ + 1)` and `κ ≤ U.card`, then
   `U.card = κ` and `(insert h U).card = κ + 1` (`S2` in the component setting).
-/

namespace ProofGen.Conjecture199.BJCompRegime

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of successors of attachment indices of the component `H` on `cyc`. -/
noncomputable def USucc (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) : Finset V := by
  classical
  exact (Finset.univ.filter (fun i : Fin L => AttIdx G cyc H i)).image (fun i => cyc (cSucc i))

omit [Fintype V] in
lemma mem_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} {v : V} :
    v ∈ USucc G cyc H ↔ ∃ i : Fin L, AttIdx G cyc H i ∧ cyc (cSucc i) = v := by
  classical
  simp [USucc]

omit [Fintype V] in
/-- **Component `S1` (successor set `U` is independent):** the successors of the
attachment indices of one off-cycle component form an independent set in `G`. -/
theorem comp_U_indep {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) :
    G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) := by
  intro u hu v hv hne huv
  simp only [Finset.mem_coe] at hu hv
  rw [mem_USucc] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hij : i ≠ j := by
    intro h
    subst h
    exact hne rfl
  exact no_edge_between_succs_of_component hmax hconn hdisj hij hi hj huv

/-- **Component `S1` with a vertex `h ∈ H`:** `insert h U` is independent. -/
theorem comp_S1_indep {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {h : V} (hhH : h ∈ H) :
    G.IsIndepSet (((insert h (USucc G cyc H) : Finset V) : Finset V) : Set V) := by
  refine isIndepSet_insert_of_no_adj (comp_U_indep hmax hconn hdisj) ?_
  intro u hu hadj
  rw [mem_USucc] at hu
  obtain ⟨i, hi, hEq⟩ := hu
  have hu_adj : G.Adj h (cyc (cSucc i)) := by
    rwa [← hEq] at hadj
  exact att_no_adj_succ hmax hconn hdisj hi hhH hu_adj

/-- **Component `S2` (equality regime):** under `AlphaLe G (κ + 1)`, if `κ ≤ |U|` then
`|U| = κ` and `|insert h U| = κ + 1`. -/
theorem comp_equality_regime {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {κ : ℕ} (halpha : AlphaLe G (κ + 1))
    (hκ : κ ≤ (USucc G cyc H).card)
    {h : V} (hhH : h ∈ H) :
    (USucc G cyc H).card = κ ∧ (insert h (USucc G cyc H)).card = κ + 1 := by
  classical
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hh_notU : h ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨i, _, hEq⟩ := hmem
    exact hdisj h hhH (cSucc i) hEq.symm
  have hno : ∀ u ∈ USucc G cyc H, ¬ G.Adj h u := by
    intro u hu hadj
    rw [mem_USucc] at hu
    obtain ⟨i, hi, hEq⟩ := hu
    have hu_adj : G.Adj h (cyc (cSucc i)) := by
      rwa [← hEq] at hadj
    exact att_no_adj_succ hmax hconn hdisj hi hhH hu_adj
  exact bj_equality_regime halpha hκ rfl hU_indep hh_notU hno

end ProofGen.Conjecture199.BJCompRegime
