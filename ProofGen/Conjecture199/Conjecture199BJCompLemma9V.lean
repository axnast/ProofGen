import ProofGen.Conjecture199.Conjecture199BJCompLemma7Succ
import ProofGen.Conjecture199.Conjecture199BJCompLemma7Pred
import ProofGen.Conjecture199.Conjecture199BJCompSep

/-!
# WOWII Conjecture 199 — Real `V`-Separators for Lemma 8/9 (Module #96)

In Bigalke–Jung (1979) Lemmas 8 and 9, the separator sets are formed from the
**attachment vertex set** `V_att = {cyc i | AttIdx G cyc H i}` (not `USucc`):
- Lemma 8B: `S_{8B} = (V_att \ {v_k, v_j}) ∪ {w_k}`, `|S_{8B}| ≤ r - 1 < r`.
- Lemma 9A: `S_{9A} = (V_att \ {v_a, v_j}) ∪ {u_a}`, `|S_{9A}| ≤ r - 1 < r`.
- Lemma 9B: `S_{9B} = (V_att \ {v_a, v_{a2}, v_k}) ∪ {u_a, w_{b2}}`, `|S_{9B}| ≤ r - 1 < r`.

This module proves:
1. All three `< r` cardinality bounds on the true `V_att`-separators;
2. Automatic discharge of `hB` from `H.Nonempty` (since `V_att ∪ {u_a, w_b} ⊆ range cyc`);
3. The segment-leaving prohibition `no_edge_leftOpenSeg_to_H` and
   `no_edge_leftOpenSeg_to_next_att` (from `BJCompLemma7Succ.lemma7_succ`).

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

namespace ProofGen.Conjecture199.BJCompLemma9V

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma7Succ
open ProofGen.Conjecture199.BJCompSep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The attachment vertex set `V_att = {cyc i | i ∈ AttSet G cyc H}`. -/
noncomputable def Vatt (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) : Finset V :=
  (AttSet G cyc H).image cyc

lemma mem_Vatt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {v : V} : v ∈ Vatt G cyc H ↔ ∃ i : Fin L, AttIdx G cyc H i ∧ cyc i = v := by
  classical
  simp only [Vatt, Finset.mem_image, mem_AttSet]

lemma card_Vatt_eq_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (hcyc : Function.Injective cyc) :
    (Vatt G cyc H).card = (AttSet G cyc H).card := by
  rw [Vatt, Finset.card_image_of_injective _ hcyc]

lemma not_mem_Vatt_of_mem_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {h : V}
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) (hh : h ∈ H) :
    h ∉ Vatt G cyc H := by
  intro hm
  obtain ⟨i, _, hi⟩ := mem_Vatt.mp hm
  exact hdisj h hh i hi.symm

/-- `|(V_att \ {v_k, v_j}) ∪ {w}| < r` for distinct attachments `k ≠ j`. -/
theorem card_V_sep_two_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hr : (AttSet G cyc H).card = r)
    {k j : Fin L} (hk : AttIdx G cyc H k) (hj : AttIdx G cyc H j)
    (hjk : j ≠ k) (w : V) :
    (insert w (((Vatt G cyc H).erase (cyc k)).erase (cyc j))).card < r := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hVcard : (Vatt G cyc H).card = r := by
    rw [card_Vatt_eq_AttSet hcyc, hr]
  have h1 : cyc k ∈ Vatt G cyc H := mem_Vatt.mpr ⟨k, hk, rfl⟩
  have h2 : cyc j ∈ Vatt G cyc H := mem_Vatt.mpr ⟨j, hj, rfl⟩
  have hne : cyc j ≠ cyc k := fun h => hjk (hcyc h)
  have hr2 : 2 ≤ r := by
    have hlt := Finset.one_lt_card.mpr ⟨cyc k, h1, cyc j, h2, hne.symm⟩
    omega
  have h2' : cyc j ∈ (Vatt G cyc H).erase (cyc k) := Finset.mem_erase.mpr ⟨hne, h2⟩
  have hc1 : ((Vatt G cyc H).erase (cyc k)).card = r - 1 := by
    rw [Finset.card_erase_of_mem h1, hVcard]
  have hc2 : (((Vatt G cyc H).erase (cyc k)).erase (cyc j)).card = r - 1 - 1 := by
    rw [Finset.card_erase_of_mem h2', hc1]
  have hle := Finset.card_insert_le w (((Vatt G cyc H).erase (cyc k)).erase (cyc j))
  omega

/-- `|(V_att \ {v_a, v_{a2}, v_k}) ∪ {w1, w2}| < r` for pairwise distinct
attachments `a, a2, k`. -/
theorem card_V_sep_three_lt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hr : (AttSet G cyc H).card = r)
    {a a2 k : Fin L}
    (ha : AttIdx G cyc H a) (ha2 : AttIdx G cyc H a2) (hk : AttIdx G cyc H k)
    (h2a : a2 ≠ a) (hka : k ≠ a) (hka2 : k ≠ a2) (w1 w2 : V) :
    (insert w1 (insert w2
      ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k)))).card < r := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hVcard : (Vatt G cyc H).card = r := by
    rw [card_Vatt_eq_AttSet hcyc, hr]
  have h1 : cyc a ∈ Vatt G cyc H := mem_Vatt.mpr ⟨a, ha, rfl⟩
  have h2 : cyc a2 ∈ Vatt G cyc H := mem_Vatt.mpr ⟨a2, ha2, rfl⟩
  have h3 : cyc k ∈ Vatt G cyc H := mem_Vatt.mpr ⟨k, hk, rfl⟩
  have n12 : cyc a2 ≠ cyc a := fun h => h2a (hcyc h)
  have n13 : cyc k ≠ cyc a := fun h => hka (hcyc h)
  have n23 : cyc k ≠ cyc a2 := fun h => hka2 (hcyc h)
  have hr3 : 3 ≤ r := by
    have hsub : ({cyc a, cyc a2, cyc k} : Finset V) ⊆ Vatt G cyc H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    have htriple : ({cyc a, cyc a2, cyc k} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact n23.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact n12 h.symm
        · exact n13 h.symm
    omega
  have h2' : cyc a2 ∈ (Vatt G cyc H).erase (cyc a) := Finset.mem_erase.mpr ⟨n12, h2⟩
  have h3' : cyc k ∈ ((Vatt G cyc H).erase (cyc a)).erase (cyc a2) :=
    Finset.mem_erase.mpr ⟨n23, Finset.mem_erase.mpr ⟨n13, h3⟩⟩
  have hc1 : ((Vatt G cyc H).erase (cyc a)).card = r - 1 := by
    rw [Finset.card_erase_of_mem h1, hVcard]
  have hc2 : (((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).card = r - 1 - 1 := by
    rw [Finset.card_erase_of_mem h2', hc1]
  have hc3 : ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k)).card =
      r - 1 - 1 - 1 := by
    rw [Finset.card_erase_of_mem h3', hc2]
  have hle1 := Finset.card_insert_le w2
    ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k))
  have hle2 := Finset.card_insert_le w1 (insert w2
    ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k)))
  omega

/-- Real `V_att`-separator theorem for Lemma 8B / Lemma 9A, with `hB` discharged
automatically by `H.Nonempty`. -/
theorem lemma8B_9A_V_sep_of_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {k j wIdx : Fin L} (hk : AttIdx G cyc H k) (hj : AttIdx G cyc H j)
    (hjk : j ≠ k)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A (insert (cyc wIdx) (((Vatt G cyc H).erase (cyc k)).erase (cyc j))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc wIdx) (((Vatt G cyc H).erase (cyc k)).erase (cyc j)) →
      y ∈ A) :
    False := by
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc wIdx) (((Vatt G cyc H).erase (cyc k)).erase (cyc j)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact hdisj h hhH wIdx heq
    · exact not_mem_Vatt_of_mem_H hdisj hhH
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact false_of_closed_finset_of_sep_lt hG hκ
    (card_V_sep_two_lt hmax hr hk hj hjk (cyc wIdx))
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

/-- Real `V_att`-separator theorem for Lemma 9B, with `hB` discharged
automatically by `H.Nonempty`. -/
theorem lemma9B_V_sep_of_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hHne : H.Nonempty)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a a2 k w1Idx w2Idx : Fin L}
    (ha : AttIdx G cyc H a) (ha2 : AttIdx G cyc H a2) (hk : AttIdx G cyc H k)
    (h2a : a2 ≠ a) (hka : k ≠ a) (hka2 : k ≠ a2)
    {A : Finset V} (hAne : A.Nonempty)
    (hA_disj_H : Disjoint A H)
    (hAdisj : Disjoint A (insert (cyc w1Idx) (insert (cyc w2Idx)
      ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k)))))
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y →
      y ∉ insert (cyc w1Idx) (insert (cyc w2Idx)
        ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k))) →
      y ∈ A) :
    False := by
  obtain ⟨h, hhH⟩ := hHne
  have hh_notS : h ∉ insert (cyc w1Idx) (insert (cyc w2Idx)
      ((((Vatt G cyc H).erase (cyc a)).erase (cyc a2)).erase (cyc k))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact hdisj h hhH w1Idx heq
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · exact hdisj h hhH w2Idx heq
      · exact not_mem_Vatt_of_mem_H hdisj hhH
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm2)))
  have hh_notA : h ∉ A := fun hhA => Finset.disjoint_left.mp hA_disj_H hhA hhH
  exact false_of_closed_finset_of_sep_lt hG hκ
    (card_V_sep_three_lt hmax hr ha ha2 hk h2a hka hka2 (cyc w1Idx) (cyc w2Idx))
    hAne hAdisj ⟨h, hh_notS, hh_notA⟩ hclosed

/-- No vertex of `C(u_1, w_1]` (`InLeftOpenSeg a b x`) is adjacent to any `h ∈ H`. -/
lemma no_edge_leftOpenSeg_to_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b x : Fin L}
    (hnext : IsNextAtt G cyc H a b) (hx : InLeftOpenSeg a b x)
    {h : V} (hh : h ∈ H) : ¬ G.Adj (cyc x) h := by
  intro hadj
  have hx_att : AttIdx G cyc H x := ⟨h, hh, hadj⟩
  have hx_open : OnOpen a b x := by
    have h1 : 1 < fdist a x := hx.1
    have h2 : fdist a x < fdist a b := hx.2
    exact ⟨by omega, h2⟩
  exact hnext.not_att_of_onOpen hx_open hx_att

/-- **Lemma 7 wrapper:** under `u_1 ~ w_1` and `u_1 ~ y0` on `L_i = C(v_i, v_{i+1})`
(`i ≠ a`), no vertex of `C(u_1, w_1]` is adjacent to `v_{i+1} = cyc jn`. -/
lemma no_edge_leftOpenSeg_to_next_att {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hy0 : OnOpen i jn y0) (hx : InLeftOpenSeg a b x) :
    ¬ G.Adj (cyc x) (cyc jn) :=
  fun hadj => lemma7_succ hmax hconn hdisj hnext hnexti hia halpha
    (Arc.of_adj hB0) (Arc.of_adj hB1) hy0 (Arc.of_adj hadj) hx rfl

end ProofGen.Conjecture199.BJCompLemma9V
