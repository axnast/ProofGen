import ProofGen.Conjecture199.Conjecture199BJCompLemma9V
import ProofGen.Conjecture199.Conjecture199BJCompSep

/-!
# WOWII Conjecture 199 - Lemma 9, Case (II) four-erasure separator (Module #148)

The separator in Case (II) of Bigalke-Jung (1979) Lemma 9 (translation
p. 205): every arc leaving `C(u_1, w_1)` ends in
`V ∪ {u_1, w_1} - {v_1, v_2, v_i, v_{j+1}}`.  Here `V` is the attachment
vertex set `Vatt`; the separator erases four distinct attachment vertices
and inserts two vertices, hence has at most `r - 2 < r` elements.  Combined
with the closed-set criterion (Module #63), any nonempty set `A` disjoint
from it, closed under edges avoiding it, and missing a vertex gives `False`.

Closedness and the missed-vertex witness are explicit hypotheses.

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

namespace ProofGen.Conjecture199.BJCompLemma9CaseB2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Four-erasure separator cardinality:** with four pairwise distinct
attachments `a, a2, i, jn`,
`|(Vatt \ {cyc a, cyc a2, cyc i, cyc jn}) ∪ {w₁, w₂}| < r`. -/
theorem card_V_sep_four_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hr : (AttSet G cyc H).card = r)
    {a a2 i jn : Fin L}
    (ha : AttIdx G cyc H a) (ha2 : AttIdx G cyc H a2)
    (hi : AttIdx G cyc H i) (hjn : AttIdx G cyc H jn)
    (h2a : a2 ≠ a) (hia : i ≠ a) (hi2 : i ≠ a2)
    (hjna : jn ≠ a) (hjni : jn ≠ i) (hjn2 : jn ≠ a2)
    (w1 w2 : V) :
    (insert w1 (insert w2
      ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn)))).card < r := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hV : (Vatt G cyc H).card = r := by
    rw [card_Vatt_eq_AttSet hcyc, hr]
  have hA : cyc a ∈ Vatt G cyc H := mem_Vatt.mpr ⟨a, ha, rfl⟩
  have hA2 : cyc a2 ∈ Vatt G cyc H := mem_Vatt.mpr ⟨a2, ha2, rfl⟩
  have hI : cyc i ∈ Vatt G cyc H := mem_Vatt.mpr ⟨i, hi, rfl⟩
  have hJN : cyc jn ∈ Vatt G cyc H := mem_Vatt.mpr ⟨jn, hjn, rfl⟩
  have n2a : cyc a2 ≠ cyc a := fun h => h2a (hcyc h)
  have nia : cyc i ≠ cyc a := fun h => hia (hcyc h)
  have ni2 : cyc i ≠ cyc a2 := fun h => hi2 (hcyc h)
  have njna : cyc jn ≠ cyc a := fun h => hjna (hcyc h)
  have njni : cyc jn ≠ cyc i := fun h => hjni (hcyc h)
  have njn2 : cyc jn ≠ cyc a2 := fun h => hjn2 (hcyc h)
  have hr4 : 4 ≤ r := by
    have hsub : ({cyc a, cyc a2, cyc i, cyc jn} : Finset V) ⊆ Vatt G cyc H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hA
      · exact hA2
      · exact hI
      · exact hJN
    have hcard := Finset.card_le_card hsub
    have hquad : ({cyc a, cyc a2, cyc i, cyc jn} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact fun h => njni h.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨fun h => ni2 h.symm, fun h => njn2 h.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨fun h => n2a h.symm, fun h => nia h.symm,
          fun h => njna h.symm⟩
    omega
  have hA2' : cyc a2 ∈ (Vatt G cyc H).erase (cyc a) :=
    Finset.mem_erase.mpr ⟨n2a, hA2⟩
  have hI' : cyc i ∈ ((Vatt G cyc H).erase (cyc a)).erase (cyc a2) :=
    Finset.mem_erase.mpr ⟨ni2, Finset.mem_erase.mpr ⟨nia, hI⟩⟩
  have hJN' : cyc jn ∈ (((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase
      (cyc i) :=
    Finset.mem_erase.mpr ⟨njni, Finset.mem_erase.mpr ⟨njn2,
      Finset.mem_erase.mpr ⟨njna, hJN⟩⟩⟩
  have hc1 := Finset.card_erase_of_mem hA
  have hc2 := Finset.card_erase_of_mem hA2'
  have hc3 := Finset.card_erase_of_mem hI'
  have hc4 := Finset.card_erase_of_mem hJN'
  rw [hV] at hc1
  have hle1 := Finset.card_insert_le w2
    ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn))
  have hle2 := Finset.card_insert_le w1
    (insert w2
      ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn)))
  omega

/-- **Bigalke–Jung Lemma 9, Case (II) separator step:** the separated side
`A` attached to `C(u_1, w_1)` cannot exist. -/
theorem lemma9_caseB2_separator_false {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a a2 i jn w1Idx w2Idx : Fin L}
    (ha : AttIdx G cyc H a) (ha2 : AttIdx G cyc H a2)
    (hi : AttIdx G cyc H i) (hjn : AttIdx G cyc H jn)
    (h2a : a2 ≠ a) (hia : i ≠ a) (hi2 : i ≠ a2)
    (hjna : jn ≠ a) (hjni : jn ≠ i) (hjn2 : jn ≠ a2)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A (insert (cyc w1Idx) (insert (cyc w2Idx)
      ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn)))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc w1Idx) (insert (cyc w2Idx)
        ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn))) →
      y ∈ A) :
    False := by
  classical
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc w1Idx) (insert (cyc w2Idx)
      ((Vatt G cyc H).erase (cyc a) |>.erase (cyc a2) |>.erase (cyc i) |>.erase (cyc jn))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact hdisj h hhH w1Idx heq
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · exact hdisj h hhH w2Idx heq
      · exact not_mem_Vatt_of_mem_H hdisj hhH
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm2))))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact false_of_closed_finset_of_sep_lt hG hκ
    (card_V_sep_four_lt hmax hr ha ha2 hi hjn h2a hia hi2 hjna hjni hjn2
      (cyc w1Idx) (cyc w2Idx))
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

end ProofGen.Conjecture199.BJCompLemma9CaseB2
