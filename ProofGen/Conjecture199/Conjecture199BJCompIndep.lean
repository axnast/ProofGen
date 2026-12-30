import ProofGen.Conjecture199.Conjecture199BJCompRegime
import ProofGen.Conjecture199.Conjecture199BJCompSegments
import ProofGen.Conjecture199.Conjecture199BJCompLemma4

/-!
# WOWII Conjecture 199 — Bigalke–Jung maximal-independent-set neighbour helpers (Module #51)

Under the regime hypothesis `AlphaLe G (|AttSet| + 1)` (i.e. `u(G) ≤ r + 1`),
`insert h (USucc G cyc H)` is independent of size `r + 1`.  Hence any vertex `x`
outside `H ∪ USucc` must be adjacent to `h` or to some successor `u_i` of an
attachment.  This is the paper's repeatedly used step "since `u(G) ≤ r + 1`,
`x` is joined to `U`" (when `x` is known to be non-adjacent to the chosen `h`,
e.g. when `x` lies on the cycle and is not an attachment vertex).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.header false

@[expose] public section
namespace ProofGen.Conjecture199.BJCompIndep
open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJS0S8
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `x ∉ H ∪ USucc` is not adjacent to `h ∈ H` and not adjacent to any
successor `u_i = cyc (cSucc i)`, then `insert x (insert h USucc)` is
independent of size `r + 2`, contradicting `AlphaLe G (r + 1)`. -/
lemma false_of_not_adj_USucc_h {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h x : V} (hhH : h ∈ H) (hxnotH : x ∉ H)
    (hxnotU : x ∉ USucc G cyc H)
    (hxh : ¬ G.Adj x h)
    (hxU : ∀ i : Fin L, AttIdx G cyc H i → ¬ G.Adj x (cyc (cSucc i))) : False := by
  classical
  have hS_ind : G.IsIndepSet (((insert x (insert h (USucc G cyc H)) : Finset V) : Finset V) : Set V) := by
    have hI := comp_S1_indep hmax hconn hdisj hhH
    refine isIndepSet_insert_of_no_adj hI ?_
    intro u hu hadj
    rcases Finset.mem_insert.mp hu with rfl | huU
    · exact hxh hadj
    · rw [mem_USucc] at huU
      obtain ⟨i, hi, heq⟩ := huU
      exact hxU i hi (heq ▸ hadj)
  have hS_card : (insert x (insert h (USucc G cyc H)) : Finset V).card = (AttSet G cyc H).card + 2 := by
    have hxh_ne : x ≠ h := fun he => hxnotH (he ▸ hhH)
    have hx_not : x ∉ insert h (USucc G cyc H) := by
      intro hm
      rcases Finset.mem_insert.mp hm with hxh' | hxU'
      · exact hxh_ne hxh'
      · exact hxnotU hxU'
    have hh_not : h ∉ USucc G cyc H := by
      intro hm
      rw [mem_USucc] at hm
      obtain ⟨i, _, heq⟩ := hm
      exact hdisj h hhH (cSucc i) heq.symm
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hh_not,
      card_USucc_eq_AttSet hmax.1.2.1]
  have hle := halpha _ hS_ind
  omega

/-- Any vertex outside `H ∪ USucc` is adjacent to `h` or to some `u_i`. -/
lemma adj_h_or_USucc_of_not_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h x : V} (hhH : h ∈ H) (hxnotH : x ∉ H)
    (hxnotU : x ∉ USucc G cyc H) :
    G.Adj x h ∨ ∃ i : Fin L, AttIdx G cyc H i ∧ G.Adj x (cyc (cSucc i)) := by
  by_cases hxh : G.Adj x h
  · exact Or.inl hxh
  · right
    by_contra hall
    push Not at hall
    exact false_of_not_adj_USucc_h hmax hconn hdisj halpha hhH hxnotH hxnotU hxh
      (fun i hi hadj => hall i hi hadj)

/-- A cycle vertex `cyc k` that is not an attachment vertex is adjacent to some
successor `u_i` of an attachment (provided it is not itself in `USucc`). -/
lemma exists_USucc_adj_of_cycle_not_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h : V} (hhH : h ∈ H) {k : Fin L}
    (hk : ¬ AttIdx G cyc H k) (hkU : cyc k ∉ USucc G cyc H) :
    ∃ i : Fin L, AttIdx G cyc H i ∧ G.Adj (cyc k) (cyc (cSucc i)) := by
  have hkH : cyc k ∉ H := by
    intro hm
    exact hdisj (cyc k) hm k rfl
  have hnot : ¬ G.Adj (cyc k) h := by
    intro hadj
    exact hk ⟨h, hhH, hadj⟩
  rcases adj_h_or_USucc_of_not_H hmax hconn hdisj halpha hhH hkH hkU with hadj | hex
  · exact absurd hadj hnot
  · exact hex

/-- `W`-analogue of `false_of_not_adj_USucc_h`: using the independent
`(r + 1)`-set `insert h (WPred G cyc H)`. -/
lemma false_of_not_adj_WPred_h {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h x : V} (hhH : h ∈ H) (hxnotH : x ∉ H)
    (hxnotW : x ∉ WPred G cyc H)
    (hxh : ¬ G.Adj x h)
    (hxW : ∀ i : Fin L, AttIdx G cyc H i → ¬ G.Adj x (cyc (cPred i))) : False := by
  classical
  have hS_ind : G.IsIndepSet (((insert x (insert h (WPred G cyc H)) : Finset V) : Finset V) : Set V) := by
    have hI := isIndepSet_insert_of_no_adj (comp_W_indep hmax hconn hdisj) (fun u hu hadj => by
      have hw := H_no_adj_WPred hmax hconn hdisj hhH hu
      exact hw hadj)
    refine isIndepSet_insert_of_no_adj hI ?_
    intro u hu hadj
    rcases Finset.mem_insert.mp hu with rfl | huW
    · exact hxh hadj
    · rw [mem_WPred] at huW
      obtain ⟨i, hi, heq⟩ := huW
      exact hxW i hi (heq ▸ hadj)
  have hS_card : (insert x (insert h (WPred G cyc H)) : Finset V).card = (AttSet G cyc H).card + 2 := by
    have hxh_ne : x ≠ h := fun he => hxnotH (he ▸ hhH)
    have hx_not : x ∉ insert h (WPred G cyc H) := by
      intro hm
      rcases Finset.mem_insert.mp hm with hxh' | hxW'
      · exact hxh_ne hxh'
      · exact hxnotW hxW'
    have hh_not : h ∉ WPred G cyc H := by
      intro hm
      rw [mem_WPred] at hm
      obtain ⟨i, _, heq⟩ := hm
      exact hdisj h hhH (cPred i) heq.symm
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hh_not,
      card_WPred_eq_AttSet hmax.1.2.1]
  have hle := halpha _ hS_ind
  omega

/-- `W`-analogue: any vertex outside `H ∪ WPred` is adjacent to `h` or to some
predecessor `w_i = cyc (cPred i)` of an attachment. -/
lemma adj_h_or_WPred_of_not_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h x : V} (hhH : h ∈ H) (hxnotH : x ∉ H)
    (hxnotW : x ∉ WPred G cyc H) :
    G.Adj x h ∨ ∃ i : Fin L, AttIdx G cyc H i ∧ G.Adj x (cyc (cPred i)) := by
  by_cases hxh : G.Adj x h
  · exact Or.inl hxh
  · right
    by_contra hall
    push Not at hall
    exact false_of_not_adj_WPred_h hmax hconn hdisj halpha hhH hxnotH hxnotW hxh
      (fun i hi hadj => hall i hi hadj)

/-- A cycle vertex `cyc k` that is not an attachment vertex and not in `WPred`
is adjacent to some predecessor `w_i` of an attachment. -/
lemma exists_WPred_adj_of_cycle_not_att {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {h : V} (hhH : h ∈ H) {k : Fin L}
    (hk : ¬ AttIdx G cyc H k) (hkW : cyc k ∉ WPred G cyc H) :
    ∃ i : Fin L, AttIdx G cyc H i ∧ G.Adj (cyc k) (cyc (cPred i)) := by
  have hkH : cyc k ∉ H := by
    intro hm
    exact hdisj (cyc k) hm k rfl
  have hnot : ¬ G.Adj (cyc k) h := by
    intro hadj
    exact hk ⟨h, hhH, hadj⟩
  rcases adj_h_or_WPred_of_not_H hmax hconn hdisj halpha hhH hkH hkW with hadj | hex
  · exact absurd hadj hnot
  · exact hex

end ProofGen.Conjecture199.BJCompIndep
