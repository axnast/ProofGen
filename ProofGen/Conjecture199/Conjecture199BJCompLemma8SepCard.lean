import ProofGen.Conjecture199.Conjecture199BJCompLemma12Pack

/-!
# WOWII Conjecture 199 - Lemma 8 separator cardinality (Module #83)

The counting step of Bigalke-Jung (1979) Lemma 8: for the separator
`S = (U \ {v_1, v_{i+1}}) ∪ {u_1}` one has `|S| = |U| - 1 < r` when
`v_{i+1} ≠ v_1`.  Also isolates the fact `u_1 ∉ U` (an attachment vertex is
never the successor of an attachment, since consecutive attachments are at
cyclic distance at least two).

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

namespace ProofGen.Conjecture199.BJCompLemma8SepCard

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An attachment vertex `cyc a` never lies in `USucc`: otherwise
`cyc (cSucc i) = cyc a` for an attachment `i`, contradicting minimality of the
consecutive attachment pair `(p, a)`. -/
theorem cycle_att_not_mem_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {p a : Fin L} (hpa : IsNextAtt G cyc H p a) :
    cyc a ∉ USucc G cyc H := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  intro hm
  rw [mem_USucc] at hm
  obtain ⟨i, hi_att, hEq⟩ := hm
  have hsucc : cSucc i = a := hcyc hEq
  have hi_eq : i = cPred a := by
    have h := congrArg cPred hsucc
    simpa [cPred_cSucc] using h
  have hpi : p ≠ i := by
    intro hEq2
    subst hEq2
    have hfd : fdist p a = 1 := by
      rw [← hsucc]
      exact pos_cSucc_self hmax.1.1 p
    have hge := IsNextAtt.fdist_ge_two hmax hconn hdisj hpa
    omega
  have hmin := hpa.min hi_att (Ne.symm hpi)
  have hfd : fdist p i = fdist p a - 1 := by
    rw [hi_eq]
    have h := pos_cPred_of_ne (base := p) (a := a) hpa.ne
    have hp1 : pos p a = fdist p a := rfl
    have hp2 : pos p (cPred a) = fdist p (cPred a) := rfl
    omega
  have hpos := hpa.fdist_pos
  omega

/-- The Lemma 8 separator `S = (U \ {v_1, v_{i+1}}) ∪ {u_1}` has cardinality
`|U| - 1` when `v_{i+1} ≠ v_1` (here `v_1 = cyc (cSucc a)`,
`v_{i+1} = cyc (cSucc jn)`). -/
theorem card_separator_eq {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {a jn : Fin L} (ha_att : AttIdx G cyc H a) (hj_att : AttIdx G cyc H jn)
    (hja : jn ≠ a) (hca : cyc a ∉ USucc G cyc H) :
    (insert (cyc a) (((USucc G cyc H).erase (cyc (cSucc a))).erase
      (cyc (cSucc jn)))).card = (USucc G cyc H).card - 1 := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h1 : cyc (cSucc a) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨a, ha_att, rfl⟩
  have h2 : cyc (cSucc jn) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨jn, hj_att, rfl⟩
  have hne : cyc (cSucc jn) ≠ cyc (cSucc a) :=
    fun h => hja (cSucc_injective (hcyc h))
  have hr : 2 ≤ (USucc G cyc H).card := by
    have hlt := Finset.one_lt_card.mpr
      ⟨cyc (cSucc a), h1, cyc (cSucc jn), h2, fun h => hne h.symm⟩
    omega
  have h2' : cyc (cSucc jn) ∈ (USucc G cyc H).erase (cyc (cSucc a)) :=
    Finset.mem_erase.mpr ⟨hne, h2⟩
  have hca' : cyc a ∉ ((USucc G cyc H).erase (cyc (cSucc a))).erase
      (cyc (cSucc jn)) := by
    intro hm
    exact hca (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  rw [Finset.card_insert_of_notMem hca',
    Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1]
  omega

/-- Corollary: the Lemma 8 separator has fewer elements than `|U|`. -/
theorem card_separator_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    {a jn : Fin L} (ha_att : AttIdx G cyc H a) (hj_att : AttIdx G cyc H jn)
    (hja : jn ≠ a) (hca : cyc a ∉ USucc G cyc H) :
    (insert (cyc a) (((USucc G cyc H).erase (cyc (cSucc a))).erase
      (cyc (cSucc jn)))).card < (USucc G cyc H).card := by
  have h := card_separator_eq hmax ha_att hj_att hja hca
  have h1 : cyc (cSucc a) ∈ USucc G cyc H := mem_USucc.mpr ⟨a, ha_att, rfl⟩
  have h2 : cyc (cSucc jn) ∈ USucc G cyc H := mem_USucc.mpr ⟨jn, hj_att, rfl⟩
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hr : 2 ≤ (USucc G cyc H).card := by
    have hlt := Finset.one_lt_card.mpr
      ⟨cyc (cSucc a), h1, cyc (cSucc jn), h2,
        fun hh => hja (cSucc_injective (hcyc hh)).symm⟩
    omega
  omega

end ProofGen.Conjecture199.BJCompLemma8SepCard
