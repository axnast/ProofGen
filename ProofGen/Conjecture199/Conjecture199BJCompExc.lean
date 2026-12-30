import ProofGen.Conjecture199.Conjecture199BJCompSegments

/-!
# WOWII Conjecture 199 - Bigalke-Jung (1979) exceptional paths (Module #53)

Formalizes the paper's final notation (pp. 207-208) at the component level:

* `PSucc G cyc H`: the successors `p_i = u_i^+` of the vertices of `U`;
* `QPred G cyc H`: the predecessors `q_i = w_i^-` of the vertices of `W`;
* `IsExcVertex G cyc H x`: `x` is an exceptional vertex ("Ausnahmeecke") of an
  exceptional path `C[w_j, u_i]`, i.e. the endpoints `w_j, u_i` are joined,
  `i ≠ j`, and either `u_i` is joined to `q_j` (so `x = u_i`) or `w_j` is joined
  to `p_i` (so `x = w_j`).

Basic membership and cardinality lemmas are proved unconditionally (zero `sorry`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.emptyLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompExc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJArcLemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of successors `p_i` of the vertices `u_i` of `U`. -/
noncomputable def PSucc (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) : Finset V := by
  classical
  exact (Finset.univ.filter (fun a : Fin L => AttIdx G cyc H a)).image
    (fun a => cyc (cSucc (cSucc a)))

/-- The set of predecessors `q_i` of the vertices `w_i` of `W`. -/
noncomputable def QPred (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) : Finset V := by
  classical
  exact (Finset.univ.filter (fun b : Fin L => AttIdx G cyc H b)).image
    (fun b => cyc (cPred (cPred b)))

lemma mem_PSucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} {v : V} :
    v ∈ PSucc G cyc H ↔ ∃ a : Fin L, AttIdx G cyc H a ∧ cyc (cSucc (cSucc a)) = v := by
  classical
  simp [PSucc]

lemma mem_QPred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V} {v : V} :
    v ∈ QPred G cyc H ↔ ∃ b : Fin L, AttIdx G cyc H b ∧ cyc (cPred (cPred b)) = v := by
  classical
  simp [QPred]

lemma card_PSucc_eq_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hcyc : Function.Injective cyc) :
    (PSucc G cyc H).card = (AttSet G cyc H).card := by
  classical
  have hfilter : (Finset.univ.filter (fun a : Fin L => AttIdx G cyc H a)) =
      AttSet G cyc H := by
    ext i
    simp [AttSet]
  unfold PSucc
  rw [hfilter]
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    have h1 : cSucc (cSucc a) = cSucc (cSucc b) := hcyc hab
    exact cSucc_injective (cSucc_injective h1))]

lemma card_QPred_eq_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hcyc : Function.Injective cyc) :
    (QPred G cyc H).card = (AttSet G cyc H).card := by
  classical
  have hfilter : (Finset.univ.filter (fun b : Fin L => AttIdx G cyc H b)) =
      AttSet G cyc H := by
    ext i
    simp [AttSet]
  unfold QPred
  rw [hfilter]
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    have h1 : cPred (cPred a) = cPred (cPred b) := hcyc hab
    have h2 := congrArg cSucc (congrArg cSucc h1)
    simpa only [cSucc_cPred] using h2)]

/-- The edge-conditioned exceptional-path predicate for the subpath `C[w_j, u_i]`
where `b` is the next attachment after `a` (so `w_j = cyc (cPred b)`) and `j`
is the next attachment after `i` (so `u_i = cyc (cSucc i)`). -/
def IsExcPath (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V)
    (a b i j : Fin L) : Prop :=
  IsNextAtt G cyc H a b ∧ IsNextAtt G cyc H i j ∧ a ≠ i ∧
    G.Adj (cyc (cPred b)) (cyc (cSucc i))

/-- `x` is an exceptional vertex of some exceptional path. -/
def IsExcVertex (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V) (x : V) : Prop :=
  ∃ a b i j : Fin L,
    IsExcPath G cyc H a b i j ∧
      ((x = cyc (cSucc i) ∧ G.Adj (cyc (cSucc i)) (cyc (cPred (cPred b)))) ∨
       (x = cyc (cPred b) ∧ G.Adj (cyc (cPred b)) (cyc (cSucc (cSucc i)))))

/-- Every exceptional vertex lies in `U ∪ W`. -/
lemma isExcVertex_mem_USucc_or_WPred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} (hx : IsExcVertex G cyc H x) :
    x ∈ USucc G cyc H ∪ WPred G cyc H := by
  obtain ⟨a, b, i, j, hex, hcase⟩ := hx
  obtain ⟨hnexta, hnexti, _, _⟩ := hex
  have hattb := hnexta.att_b
  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · refine Finset.mem_union_left _ ?_
    rw [mem_USucc]
    exact ⟨i, hnexti.att_a, rfl⟩
  · refine Finset.mem_union_right _ ?_
    rw [mem_WPred]
    exact ⟨b, hattb, rfl⟩

end ProofGen.Conjecture199.BJCompExc