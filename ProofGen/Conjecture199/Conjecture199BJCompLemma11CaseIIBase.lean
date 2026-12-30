import ProofGen.Conjecture199.Conjecture199BJCompLemma11CaseII

/-!
# WOWII Conjecture 199 — Lemma 11 Case II Base Adjacency & Closure for `x ≠ u_c` (Module #172)

Discharges the `hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d))` hypothesis of
Module #77 (`BJCompLemma11CaseII.lemma11_caseII_of_base`) whenever `x ≠ u_c`
(i.e. `pos a c + 1 < pos a x`)!

Proof:
1. Form `S = {cyc (cSucc x), h0} ∪ USucc` (size `|AttSet| + 2 > |AttSet| + 1`).
2. By `AlphaLe G (|AttSet| + 1)`, `comp_S1_indep`, and `hcd.not_att_of_onOpen`,
   `cyc (cSucc x)` must be adjacent to `cyc (cSucc j)` for some `j ∈ AttSet`.
3. `j = a` contradicts maximality `hmax_x` (`pos a (cSucc x) = pos a x + 1`).
4. Any `j ∉ {a, d}` satisfies `pos a j ≤ pos a c`, hence
   `pos a (cSucc a) = 1 < pos a (cSucc j) ≤ pos a c + 1 < pos a x < pos a (cSucc x)`.
   Applying `lemma2_UU` to `hB.symm : x → u_a` and `Arc.of_adj : x⁺ → u_j` forces
   `OnOpen (cSucc x) (cSucc a) (cSucc j)`, contradicting that cyclic order!
5. Therefore `j = d`, proving **`hbase : G.Adj (cyc (cSucc x)) (cyc (cSucc d))`**!
6. Calling `lemma11_caseII_of_base` gives **`lemma11_caseII_of_x_gt_uc : False`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma11CaseIIBase

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma11
open ProofGen.Conjecture199.BJCompLemma11CaseI
open ProofGen.Conjecture199.BJCompLemma11CaseII
open ProofGen.Conjecture199.BJCompAlphaKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 11, Case II base adjacency (`x ≠ u_c`, Module #172):**
Given maximal arc target `x` of `u_a` on `C(c, w_d)` with `pos a c + 1 < pos a x`,
`G.Adj (cyc (cSucc x)) (cyc (cSucc d))` is forced unconditionally. -/
theorem lemma11_caseII_base_of_x_gt_uc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx_gt_uc : pos a c + 1 < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hB : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x) :
    G.Adj (cyc (cSucc x)) (cyc (cSucc d)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_att : AttIdx G cyc H d := hda.att_a
  have ha_att : AttIdx G cyc H a := hda.att_b
  have hc_att : AttIdx G cyc H c := hcd.att_a
  have hpos_pd : pos a (cPred d) = pos a d - 1 :=
    pos_cPred_of_ne (base := a) (a := d) (Ne.symm hda.ne)
  have hpos_d_le : pos a d < L := pos_lt a d
  have hpos_succ_x : pos a (cSucc x) = pos a x + 1 := by
    apply pos_cSucc_of_ne
    intro hEq
    have hx_eq : x = cPred a := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    have hpos : pos a x = L - 1 := by
      rw [hx_eq]
      exact ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a
    omega
  have hpos_succ_a : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hcx_open : OnOpen c d (cSucc x) := by
    have e1 : pos a (cSucc x) = pos a c + fdist c (cSucc x) :=
      pos_eq_add_fdist_of_le (by omega)
    have e2 : pos a d = pos a c + fdist c d :=
      pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
    exact ⟨by omega, by omega⟩
  have hcx_not_U : cyc (cSucc x) ∉ USucc G cyc H := by
    intro hm
    obtain ⟨j, hj, hEq⟩ := mem_USucc.mp hm
    have hjeq : j = x := cSucc_injective (hcyc hEq)
    rw [hjeq] at hj
    have hx_open : OnOpen c d x := by
      have e1 : pos a x = pos a c + fdist c x :=
        pos_eq_add_fdist_of_le (by omega)
      have e2 : pos a d = pos a c + fdist c d :=
        pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
      exact ⟨by omega, by omega⟩
    exact hcd.not_att_of_onOpen hx_open hj
  obtain ⟨h0, hh0H, _⟩ := hd_att
  have h0_not_U : h0 ∉ USucc G cyc H := by
    intro hm
    obtain ⟨i, _, hEq⟩ := mem_USucc.mp hm
    exact hdisj h0 hh0H (cSucc i) hEq.symm
  have hcx_ne_h0 : cyc (cSucc x) ≠ h0 := fun h => hdisj h0 hh0H (cSucc x) h.symm
  have hUcard : (USucc G cyc H).card = (AttSet G cyc H).card := by
    have hEq : USucc G cyc H = (AttSet G cyc H).image (cyc ∘ cSucc) := by
      ext z; simp [mem_USucc, mem_AttSet]
    rw [hEq, Finset.card_image_of_injective _ (hcyc.comp cSucc_injective)]
  let S : Finset V := insert (cyc (cSucc x)) (insert h0 (USucc G cyc H))
  have hScard : S.card = (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert]
          rintro (he | hm)
          · exact hcx_ne_h0 he
          · exact hcx_not_U hm),
        Finset.card_insert_of_notMem h0_not_U, hUcard]
  obtain ⟨p, hpS, qv, hqS, hpq, hadj⟩ :=
    exists_adj_of_alphaLe_of_card_lt halpha (by omega : (AttSet G cyc H).card + 1 < S.card)
  have hS1_indep : G.IsIndepSet (((insert h0 (USucc G cyc H) : Finset V) : Finset V) : Set V) :=
    comp_S1_indep hmax hconn hdisj hh0H
  -- Extract `j ∈ AttSet` such that `G.Adj (cyc (cSucc x)) (cyc (cSucc j))`
  have hex_j : ∃ j : Fin L, AttIdx G cyc H j ∧ G.Adj (cyc (cSucc x)) (cyc (cSucc j)) := by
    rcases Finset.mem_insert.mp hpS with hp_eq | hp1
    · rcases Finset.mem_insert.mp hqS with hq_eq | hq1
      · exact (hpq (hp_eq.trans hq_eq.symm)).elim
      · rcases Finset.mem_insert.mp hq1 with hq_eq | hqU
        · exact (hcd.not_att_of_onOpen hcx_open ⟨h0, hh0H, by rw [← hp_eq, ← hq_eq]; exact hadj⟩).elim
        · obtain ⟨j, hj, hq_eq⟩ := mem_USucc.mp hqU
          exact ⟨j, hj, by rw [← hp_eq, hq_eq]; exact hadj⟩
    · rcases Finset.mem_insert.mp hqS with hq_eq | hq1
      · rcases Finset.mem_insert.mp hp1 with hp_eq | hpU
        · exact (hcd.not_att_of_onOpen hcx_open ⟨h0, hh0H, by rw [← hq_eq, ← hp_eq]; exact hadj.symm⟩).elim
        · obtain ⟨j, hj, hp_eq⟩ := mem_USucc.mp hpU
          exact ⟨j, hj, by rw [← hq_eq, hp_eq]; exact hadj.symm⟩
      · exact (hS1_indep hp1 hq1 hpq hadj).elim
  obtain ⟨j, hj_att, hcx_uj⟩ := hex_j
  by_cases hjd : j = d
  · subst hjd; exact hcx_uj
  by_cases hja : j = a
  · subst hja
    have hle := hmax_x (cSucc x) (by omega) (by omega) ⟨Arc.of_adj hcx_uj.symm⟩
    omega
  -- Otherwise `pos a j ≤ pos a c`, so `lemma2_UU` contradicts the cyclic order!
  have hpos_j_le_c : pos a j ≤ pos a c := by
    have hpos_j_le_d := pos_att_le_d hda hj_att
    have hpos_j_ne_d : pos a j ≠ pos a d := fun h => hjd (pos_injective a h)
    have hpos_j_lt_d : pos a j < pos a d := by omega
    by_contra hgt
    push Not at hgt
    have hopen : OnOpen c d j := by
      have e1 : pos a j = pos a c + fdist c j := pos_eq_add_fdist_of_le (by omega)
      have e2 : pos a d = pos a c + fdist c d := pos_eq_add_fdist_of_le (pos_att_le_d hda hc_att)
      exact ⟨by omega, by omega⟩
    exact hcd.not_att_of_onOpen hopen hj_att
  have hpos_succ_j : pos a (cSucc j) = pos a j + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hj_att).1
  have hpos_j_pos : 0 < pos a j := fdist_pos_of_ne (Ne.symm hja)
  have hne_pos : ∀ u v : Fin L, pos a u ≠ pos a v → u ≠ v :=
    fun _ _ h he => h (congrArg (pos a) he)
  have honOpen := lemma2_UU hmax hconn hdisj rfl
    ⟨a, ha_att, rfl⟩ ⟨j, hj_att, rfl⟩
    (hne_pos _ _ (by omega))
    (hne_pos _ _ (by omega))
    (hne_pos _ _ (by omega))
    (hne_pos _ _ (by omega))
    (fun h => hja (cSucc_injective h).symm)
    hB.symm (Arc.of_adj hcx_uj)
  -- `OnOpen (cSucc x) (cSucc a) (cSucc j)` contradicts `1 < pos a (cSucc j) < pos a (cSucc x)`
  have hcond1 : pos a (cSucc j) < pos a (cSucc x) := by omega
  have hcond2 : pos a (cSucc a) < pos a (cSucc x) := by omega
  have hfd1 := fdist_eq_wrap_of_pos_gt a (cSucc x) (cSucc j) hcond1
  have hfd2 := fdist_eq_wrap_of_pos_gt a (cSucc x) (cSucc a) hcond2
  have hlt := honOpen.2
  omega

/-- **Lemma 11, Case II unconditional closure for `x ≠ u_c` (Module #172).** -/
theorem lemma11_caseII_of_x_gt_uc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a c d x : Fin L}
    (hcd : IsNextAtt G cyc H c d) (hda : IsNextAtt G cyc H d a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hx_gt_uc : pos a c + 1 < pos a x) (hx2 : pos a x < pos a (cPred d))
    (hfdist4 : 4 ≤ fdist c d)
    (hB : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (hmax_x : ∀ t : Fin L, pos a c < pos a t → pos a t ≤ pos a d →
      Nonempty (Arc G cyc H (cyc (cSucc a)) (cyc t)) → pos a t ≤ pos a x) :
    False :=
  lemma11_caseII_of_base hmax hconn hdisj hcd hda halpha (by omega) hx2 hfdist4
    (lemma11_caseII_base_of_x_gt_uc hmax hconn hdisj hcd hda halpha hx_gt_uc hx2 hB hmax_x)
    hB hmax_x

end ProofGen.Conjecture199.BJCompLemma11CaseIIBase
