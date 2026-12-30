import ProofGen.Conjecture199.Conjecture199BJCompLemma8SepCard
import ProofGen.Conjecture199.Conjecture199BJCompSep

/-!
# WOWII Conjecture 199 - Lemma 9, Case B separator step (Module #87)

The separator contradiction in Case (II) of Bigalke-Jung (1979) Lemma 9:
every arc leaving `C(u_1, w_1)` ends in
`V ∪ {u_1, w_2} - {v_1, v_2, v_k}` (by (6), (7), (8) and the assumption).
The separator `S = (U \ {v_1, v_2, v_k}) ∪ {u_1, w_2}` has at most
`(r - 3) + 2 = r - 1 < r` vertices, while the separated side is nonempty,
disjoint from `S`, closed under edges avoiding `S`, and misses a vertex —
contradiction via Module #63.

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

namespace ProofGen.Conjecture199.BJCompLemma9CaseB

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 9, Case B separator cardinality:** the separator
`(U \ {v_1, v_2, v_k}) ∪ {u_1, w_2}` has fewer than `r` vertices. -/
theorem card_separator9B_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hr : (USucc G cyc H).card = r)
    {a a2 b2 k : Fin L}
    (ha_att : AttIdx G cyc H a) (ha2_att : AttIdx G cyc H a2)
    (hk_att : AttIdx G cyc H k)
    (h2a : a2 ≠ a) (hka : k ≠ a) (hka2 : k ≠ a2) :
    (insert (cyc a) (insert (cyc (cPred b2))
      ((((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc a2))).erase
        (cyc (cSucc k))))).card < r := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h1 : cyc (cSucc a) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨a, ha_att, rfl⟩
  have h2 : cyc (cSucc a2) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨a2, ha2_att, rfl⟩
  have h3 : cyc (cSucc k) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨k, hk_att, rfl⟩
  have n12 : cyc (cSucc a2) ≠ cyc (cSucc a) :=
    fun h => h2a (cSucc_injective (hcyc h))
  have n13 : cyc (cSucc k) ≠ cyc (cSucc a) :=
    fun h => hka (cSucc_injective (hcyc h))
  have n23 : cyc (cSucc k) ≠ cyc (cSucc a2) :=
    fun h => hka2 (cSucc_injective (hcyc h))
  have hr3 : 3 ≤ r := by
    have hsub : ({cyc (cSucc a), cyc (cSucc a2), cyc (cSucc k)} :
        Finset V) ⊆ USucc G cyc H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    have hcard := Finset.card_le_card hsub
    have htriple : ({cyc (cSucc a), cyc (cSucc a2), cyc (cSucc k)} :
        Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact fun h => n23 h.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact n12 h.symm
        · exact n13 h.symm
    omega
  have h2' : cyc (cSucc a2) ∈ (USucc G cyc H).erase (cyc (cSucc a)) :=
    Finset.mem_erase.mpr ⟨n12, h2⟩
  have h3' : cyc (cSucc k) ∈
      ((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc a2)) :=
    Finset.mem_erase.mpr ⟨n23, Finset.mem_erase.mpr ⟨n13, h3⟩⟩
  have hc1 : ((USucc G cyc H).erase (cyc (cSucc a))).card = r - 1 := by
    rw [Finset.card_erase_of_mem h1, hr]
  have hc2 : (((USucc G cyc H).erase (cyc (cSucc a))).erase
      (cyc (cSucc a2))).card = r - 1 - 1 := by
    rw [Finset.card_erase_of_mem h2', hc1]
  have hc3 : ((((USucc G cyc H).erase (cyc (cSucc a))).erase
      (cyc (cSucc a2))).erase (cyc (cSucc k))).card = r - 1 - 1 - 1 := by
    rw [Finset.card_erase_of_mem h3', hc2]
  have hle1 := Finset.card_insert_le (cyc (cPred b2))
    ((((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc a2))).erase
      (cyc (cSucc k)))
  have hle2 := Finset.card_insert_le (cyc a)
    (insert (cyc (cPred b2))
      ((((USucc G cyc H).erase (cyc (cSucc a))).erase (cyc (cSucc a2))).erase
        (cyc (cSucc k))))
  omega

/-- **Bigalke–Jung Lemma 9, Case B separator step:** the separated side `A`
attached to `C(u_1, w_1)` cannot exist. -/
theorem lemma9_caseB_separator_false {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (USucc G cyc H).card = r)
    {a a2 b2 k : Fin L}
    (ha_att : AttIdx G cyc H a) (ha2_att : AttIdx G cyc H a2)
    (hk_att : AttIdx G cyc H k)
    (h2a : a2 ≠ a) (hka : k ≠ a) (hka2 : k ≠ a2)
    {A : Finset V} (hAne : A.Nonempty)
    (hAdisj : Disjoint A
      (insert (cyc a) (insert (cyc (cPred b2))
        ((((USucc G cyc H).erase (cyc (cSucc a))).erase
          (cyc (cSucc a2))).erase (cyc (cSucc k))))))
    (hB : ∃ b : V, b ∉ insert (cyc a) (insert (cyc (cPred b2))
        ((((USucc G cyc H).erase (cyc (cSucc a))).erase
          (cyc (cSucc a2))).erase (cyc (cSucc k)))) ∧ b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc a) (insert (cyc (cPred b2))
        ((((USucc G cyc H).erase (cyc (cSucc a))).erase
          (cyc (cSucc a2))).erase (cyc (cSucc k)))) →
      y ∈ A) :
    False := by
  classical
  have hSlt := card_separator9B_lt (b2 := b2) hmax hr ha_att ha2_att hk_att h2a hka hka2
  exact false_of_closed_finset_of_sep_lt hG hκ hSlt hAne hAdisj hB hclosed

end ProofGen.Conjecture199.BJCompLemma9CaseB
