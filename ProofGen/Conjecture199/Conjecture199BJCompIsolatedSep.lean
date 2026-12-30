import ProofGen.Conjecture199.Conjecture199BJCompCyclePartition
import ProofGen.Conjecture199.Conjecture199BJCompLemma9VPred

/-!
# WOWII Conjecture 199 — Isolated Clique Segment Separator Closure (Module #100)

Combines the exact pieces from Modules #92, #96, #97, and #99:
- `BJCompFinalStep4.IsIsolatedCliqueSegment` (Module #92),
- `BJCompLemma9V.lemma9B_V_sep_of_H` (Module #96),
- `BJCompLemma9VPred.no_edge_inInner_to_att_pair` (Module #97),
- `BJCompCyclePartition.isolatedClique_cycle_boundary` (Module #99).

Main results:
1. **`inInnerFinset_nonempty`**: `4 ≤ fdist a0 b0` implies `inInnerFinset cyc a0 b0`
   is nonempty (witnessed by `cSucc (cSucc a0)`).
2. **`isolatedClique_reduced_cycle_boundary`**: if `L_0 = C[u_{a0}, w_{b0}]` is an
   isolated clique segment and `u_{a0} ~ y0`, `w_{b0} ~ z0` on `L_i = C(v_i, v_{i+1})`
   (`i ≠ a0`, `jn ≠ b0`), plus `L_0`'s interior avoids one more attachment `v_k`
   (with `k, i, jn` pairwise distinct), then **every cycle neighbor** of
   `inInnerFinset cyc a0 b0` outside itself lies in the reduced separator
   `S = (V_att \ {v_i, v_{i+1}, v_k}) ∪ {u_{a0}, w_{b0}}` of size `< r`!
3. **`isolatedClique_sep_false_of_single_comp`**: when every off-cycle vertex
   lies in `H` (no other off-cycle component interferes), this yields `False`
   immediately via `BJCompLemma9V.lemma9B_V_sep_of_H`!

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

namespace ProofGen.Conjecture199.BJCompIsolatedSep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompLemma9VPred
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `4 ≤ fdist a0 b0`, `inInnerFinset cyc a0 b0` is nonempty
(witnessed by `cSucc (cSucc a0)`). -/
lemma inInnerFinset_nonempty {L : ℕ} (hL : 3 ≤ L) (cyc : Fin L → V)
    {a0 b0 : Fin L} (h4 : 4 ≤ fdist a0 b0) :
    (inInnerFinset cyc a0 b0).Nonempty := by
  have h1 : fdist a0 (cSucc a0) = 1 := pos_cSucc_self hL a0
  have hdlt : fdist a0 b0 < L := fdist_lt a0 b0
  have hne : cSucc (cSucc a0) ≠ a0 := by
    intro h0
    have hpred : cSucc a0 = cPred a0 := by
      have := congrArg cPred h0
      simpa [cPred_cSucc] using this
    have hp : fdist a0 (cPred a0) = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hL (cSucc_cPred a0)
    rw [← hpred, h1] at hp
    omega
  have h2 : fdist a0 (cSucc (cSucc a0)) = 2 := by
    have := pos_cSucc_of_ne (base := a0) (a := cSucc a0) hne
    change fdist a0 (cSucc (cSucc a0)) = fdist a0 (cSucc a0) + 1 at this
    omega
  exact ⟨cyc (cSucc (cSucc a0)), mem_inInnerFinset.mpr
    ⟨cSucc (cSucc a0), ⟨h4, by omega, by omega⟩, rfl⟩⟩

/-- Every vertex of `inInnerFinset cyc a0 b0` is disjoint from `H`. -/
lemma inInnerFinset_disjoint_H {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) (a0 b0 : Fin L) :
    Disjoint (inInnerFinset cyc a0 b0) H := by
  rw [Finset.disjoint_left]
  intro v hv hvH
  obtain ⟨k, _, rfl⟩ := mem_inInnerFinset.mp hv
  exact hdisj (cyc k) hvH k rfl

/-- `inInnerFinset cyc a0 b0` is disjoint from any separator contained in
`insert u_{a0} (insert w_{b0} Vatt)`. -/
lemma inInnerFinset_disjoint_sep {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a0 b0 i jn k : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hnext : IsNextAtt G cyc H a0 b0) :
    Disjoint (inInnerFinset cyc a0 b0)
      (insert (cyc (cSucc a0)) (insert (cyc (cPred b0))
        ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc k)))) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  rw [Finset.disjoint_left]
  intro v hv hvS
  obtain ⟨x, hx, rfl⟩ := mem_inInnerFinset.mp hv
  have hx1 : 2 ≤ fdist a0 x := hx.2.1
  have hx2 : fdist a0 x + 2 ≤ fdist a0 b0 := hx.2.2
  rcases Finset.mem_insert.mp hvS with hEq | hvS1
  · have hxe : x = cSucc a0 := hcyc hEq
    have h1 : fdist a0 (cSucc a0) = 1 := pos_cSucc_self hL a0
    rw [hxe, h1] at hx1
    omega
  · rcases Finset.mem_insert.mp hvS1 with hEq | hvS2
    · have hxe : x = cPred b0 := hcyc hEq
      have hpb : fdist a0 (cPred b0) = fdist a0 b0 - 1 := by
        simpa [pos] using pos_cPred_of_ne (base := a0) (a := b0) hnext.ne
      rw [hxe, hpb] at hx2
      omega
    · have hvV : cyc x ∈ Vatt G cyc H :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvS2))
      obtain ⟨t, ht_att, ht_eq⟩ := mem_Vatt.mp hvV
      have htx : t = x := hcyc ht_eq
      subst htx
      exact hnext.not_att_of_onOpen ⟨by omega, by omega⟩ ht_att

/-- **Reduced cycle boundary theorem (Module #100):**
For an isolated clique segment `L_0 = C[u_{a0}, w_{b0}]`, if `u_{a0} ~ y0` and
`w_{b0} ~ z0` on `L_i = C(v_i, v_{i+1})` (`i ≠ a0`, `jn ≠ b0`) and the strict
interior of `L_0` also avoids one further attachment `v_k`, then every cycle
neighbor of `inInnerFinset cyc a0 b0` outside itself lies in the reduced
separator `(V_att \ {v_i, v_{i+1}, v_k}) ∪ {u_{a0}, w_{b0}}` of size `< r`. -/
theorem isolatedClique_reduced_cycle_boundary {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty)
    {a0 b0 i jn k y0 z0 x t : Fin L}
    (hiso : IsIsolatedCliqueSegment G cyc H a0 b0)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a0) (hjb : jn ≠ b0)
    (hB1 : G.Adj (cyc (cSucc a0)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b0)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hno_k : ∀ w : Fin L, InInner a0 b0 w → ¬ G.Adj (cyc w) (cyc k))
    (hx : InInner a0 b0 x)
    (hadj : G.Adj (cyc x) (cyc t))
    (ht_not : cyc t ∉ inInnerFinset cyc a0 b0) :
    cyc t ∈ insert (cyc (cSucc a0)) (insert (cyc (cPred b0))
      ((((Vatt G cyc H).erase (cyc i)).erase (cyc jn)).erase (cyc k))) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hmem := isolatedClique_cycle_boundary hmax hcard_ne_one hAtt hiso hx hadj ht_not
  rcases Finset.mem_insert.mp hmem with h1 | hmem1
  · rw [h1]; exact Finset.mem_insert_self _ _
  · rcases Finset.mem_insert.mp hmem1 with h2 | hV
    · exact Finset.mem_insert_of_mem (by rw [h2]; exact Finset.mem_insert_self _ _)
    · have hpair := no_edge_inInner_to_att_pair hmax hconn hdisj hiso.1 hnexti hia hjb
        halpha hiso.2.1 hB1 hB2 hy0 hz0 hx
      have hne_i : cyc t ≠ cyc i := fun heq => hpair.1 (heq ▸ hadj)
      have hne_jn : cyc t ≠ cyc jn := fun heq => hpair.2.1 (heq ▸ hadj)
      have hne_k : cyc t ≠ cyc k := fun heq => hno_k x hx (heq ▸ hadj)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_erase.mpr ⟨hne_jn,
          Finset.mem_erase.mpr ⟨hne_i, hV⟩⟩⟩))

/-- **Full contradiction when `H` is the only off-cycle component:**
Under the hypotheses of `isolatedClique_reduced_cycle_boundary`, if `i, jn, k`
are pairwise distinct attachments and every vertex outside `H` lies on `cyc`,
`lemma9B_V_sep_of_H` (Module #96) yields `False` with zero remaining
`hclosed` / `hB` / `hAne` / `hAdisj` hypotheses! -/
theorem isolatedClique_sep_false_of_single_comp {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hHne : H.Nonempty)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    {a0 b0 i jn k y0 z0 : Fin L}
    (hiso : IsIsolatedCliqueSegment G cyc H a0 b0)
    (h4 : 4 ≤ fdist a0 b0)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a0) (hjb : jn ≠ b0)
    (hk_att : AttIdx G cyc H k) (hki : k ≠ i) (hkjn : k ≠ jn)
    (hB1 : G.Adj (cyc (cSucc a0)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b0)) (cyc z0))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hno_k : ∀ w : Fin L, InInner a0 b0 w → ¬ G.Adj (cyc w) (cyc k)) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  have hcard_ne_one : (AttSet G cyc H).card ≠ 1 := by
    have hsub : ({i, jn, k} : Finset (Fin L)) ⊆ AttSet G cyc H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_AttSet.mpr hnexti.att_a
      · exact mem_AttSet.mpr hnexti.att_b
      · exact mem_AttSet.mpr hk_att
    have hle := Finset.card_le_card hsub
    have h3 : ({i, jn, k} : Finset (Fin L)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hkjn.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hnexti.ne h
        · exact hki h.symm
    omega
  have hAtt : (AttSet G cyc H).Nonempty := ⟨i, mem_AttSet.mpr hnexti.att_a⟩
  refine lemma9B_V_sep_of_H hmax hG hκ hr hHne hdisj
    hnexti.att_a hnexti.att_b hk_att hnexti.ne.symm hki hkjn
    (inInnerFinset_nonempty hL cyc h4)
    (inInnerFinset_disjoint_H hdisj a0 b0)
    (inInnerFinset_disjoint_sep hmax hiso.1) ?_
  intro x hxA y hxy hy_notS
  by_contra hy_notA
  obtain ⟨w, hw, rfl⟩ := mem_inInnerFinset.mp hxA
  by_cases hyH : y ∈ H
  · exact (hiso.2.2.2.2 w hw).1 y hyH hxy
  · obtain ⟨t, rfl⟩ := hsingle y hyH
    exact hy_notS (isolatedClique_reduced_cycle_boundary hmax hconn hdisj halpha
      hcard_ne_one hAtt hiso hnexti hia hjb hB1 hB2 hy0 hz0 hno_k hw hxy hy_notA)

end ProofGen.Conjecture199.BJCompIsolatedSep
