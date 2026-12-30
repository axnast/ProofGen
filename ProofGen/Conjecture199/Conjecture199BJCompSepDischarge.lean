import ProofGen.Conjecture199.Conjecture199BJCompLemma8CaseB
import ProofGen.Conjecture199.Conjecture199BJCompLemma9CaseA
import ProofGen.Conjecture199.Conjecture199BJCompLemma9CaseB

/-!
# WOWII Conjecture 199 - Discharging `hB` in Lemma 8/9 Separators (Module #88)

Each of the three separator steps in Bigalke-Jung (1979) Lemmas 8 and 9:
- `BJCompLemma8CaseB.lemma8_caseB_separator_false` (Module #85),
- `BJCompLemma9CaseA.lemma9_caseA_separator_false` (Module #86),
- `BJCompLemma9CaseB.lemma9_caseB_separator_false` (Module #87),

requires an explicit missed-vertex witness `hB : ∃ b, b ∉ S ∧ b ∉ A`.
Since every separator `S` lies inside `range cyc`, any vertex `h ∈ H`
(disjoint from `range cyc` and from `A`) discharges `hB` automatically.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompSepDischarge

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma8CaseB
open ProofGen.Conjecture199.BJCompLemma9CaseA
open ProofGen.Conjecture199.BJCompLemma9CaseB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex of `USucc G cyc H` lies on the cycle `cyc`. -/
lemma mem_range_of_mem_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} (hx : x ∈ USucc G cyc H) :
    ∃ i : Fin L, cyc i = x := by
  rw [mem_USucc] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨cSucc i, hi⟩

/-- Any vertex `h ∈ H` disjoint from `range cyc` avoids `USucc G cyc H`. -/
lemma not_mem_USucc_of_mem_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {h : V}
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hh : h ∈ H) :
    h ∉ USucc G cyc H := by
  intro hm
  obtain ⟨i, hi⟩ := mem_range_of_mem_USucc hm
  exact hdisj h hh i hi.symm

/-- **Lemma 8, Case B separator** with `hB` discharged automatically by `H.Nonempty`. -/
theorem lemma8_caseB_sep_of_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {k kn j : Fin L}
    (hnextk : IsNextAtt G cyc H k kn) (hj_att : AttIdx G cyc H j)
    (hjk : j ≠ k)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A
      (insert (cyc (cPred kn))
        (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j)))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc (cPred kn))
        (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j))) →
      y ∈ A) :
    False := by
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc (cPred kn))
      (((USucc G cyc H).erase (cyc (cSucc k))).erase (cyc (cSucc j))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact hdisj h hhH (cPred kn) heq
    · exact not_mem_USucc_of_mem_H hdisj hhH
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact lemma8_caseB_separator_false hmax hG hκ hr hnextk hj_att hjk
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

/-- **Lemma 9, Case A separator** with `hB` discharged automatically by `H.Nonempty`. -/
theorem lemma9_caseA_sep_of_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a jn : Fin L}
    (ha_att : AttIdx G cyc H a) (hj_att : AttIdx G cyc H jn)
    (hja : jn ≠ a) (hca : cyc a ∉ USucc G cyc H)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A
      (insert (cyc a)
        (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn)))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc a)
        (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn))) →
      y ∈ A) :
    False := by
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc a)
      (((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc jn))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact hdisj h hhH a heq
    · exact not_mem_USucc_of_mem_H hdisj hhH
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact lemma9_caseA_separator_false hmax hG hκ hr ha_att hj_att hja hca
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

/-- **Lemma 9, Case B separator** with `hB` discharged automatically by `H.Nonempty`. -/
theorem lemma9_caseB_sep_of_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a a2 b2 k : Fin L}
    (ha_att : AttIdx G cyc H a) (ha2_att : AttIdx G cyc H a2)
    (hk_att : AttIdx G cyc H k)
    (h2a : a2 ≠ a) (hka : k ≠ a) (hka2 : k ≠ a2)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A
      (insert (cyc a) (insert (cyc (cPred b2))
        ((((USucc G cyc H).erase (cyc (cSucc a))).erase
          (cyc (cSucc a2))).erase (cyc (cSucc k))))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc a) (insert (cyc (cPred b2))
        ((((USucc G cyc H).erase (cyc (cSucc a))).erase
          (cyc (cSucc a2))).erase (cyc (cSucc k)))) →
      y ∈ A) :
    False := by
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc a) (insert (cyc (cPred b2))
      ((((USucc G cyc H).erase (cyc (cSucc a))).erase
        (cyc (cSucc a2))).erase (cyc (cSucc k)))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact hdisj h hhH a heq
    · rcases Finset.mem_insert.mp hm1 with heq2 | hm2
      · exact hdisj h hhH (cPred b2) heq2
      · exact not_mem_USucc_of_mem_H hdisj hhH
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm2)))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact lemma9_caseB_separator_false hmax hG hκ hr ha_att ha2_att hk_att h2a hka hka2
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

end ProofGen.Conjecture199.BJCompSepDischarge