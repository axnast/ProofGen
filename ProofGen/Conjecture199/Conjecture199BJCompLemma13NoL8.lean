import ProofGen.Conjecture199.Conjecture199BJCompLemma13CrossEdge

/-!
# WOWII Conjecture 199 — Eliminating `r = 3, L = 8` in Lemma 13 (Module #119)

In the short-segment regime (`∀ a b, IsNextAtt a b → fdist a b ≤ 3`) with
`r = |AttSet| = 3`, single off-cycle component `H`, `1`-toughness (`NotInK G`),
and minimum degree `≥ 3` on `cyc` (in particular, `3 ≤ κ(G)`):

We **unconditionally eliminate `L = 8`** without even needing `α ≤ 4`!

Proof (shifting `cyc` so the unique length-1 segment starts at `0 : Fin 8`):
- `A = {0, 2, 5}`, `s = 1 ∈ B ∩ C`, `u1 = 3`, `w1 = 4`, `u2 = 6`, `w2 = 7`.
- `s = 1` is isolated in `G - Vatt`, so `N(cyc 1) ⊆ {cyc 0, cyc 2, cyc 5}`.
  By `deg(cyc 1) ≥ 3`, we get **`G.Adj (cyc 1) (cyc 5)`**.
- By Module #118 (`short_len_2r_add_2_cross_edge`),
  **`G.Adj (cyc 3) (cyc 7) ∨ G.Adj (cyc 6) (cyc 4)`**.
- **Case 1 (`cyc 6 ~ cyc 4`):** the cycle
  `2 - 3 - 4 - 6 - 7 - 0 - (H-path) - 5 - 1 - 2` has length `≥ 9 > 8`.
- **Case 2 (`¬ cyc 6 ~ cyc 4`, so `cyc 3 ~ cyc 7`):** `cyc 4` has no edge to
  `H`, `cyc 1`, `cyc 7`, or `cyc 6`, so `N(cyc 4) ⊆ {cyc 3, cyc 5, cyc 0, cyc 2}`.
  By `deg(cyc 4) ≥ 3`, **`cyc 4 ~ cyc 0 ∨ cyc 4 ~ cyc 2`**.
  - If `cyc 4 ~ cyc 0`: `0 - 4 - 3 - 7 - 6 - 5 - (H-path) - 2 - 1 - 0` has length `≥ 9 > 8`.
  - If `cyc 4 ~ cyc 2`: `0 - 1 - 2 - 4 - 3 - 7 - 6 - 5 - (H-path) - 0` has length `≥ 9 > 8`.

Corollary **`lemma13_r3_only_len9`**: for `r = 3` (short-segment regime,
single component `H`, `NotInK G`, `deg ≥ 3` on `cyc`), **only `L = 9`** remains
(with `|B ∩ C| = 0` and every segment of length 2)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13NoL8

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJCompLemma13Cards
open ProofGen.Conjecture199.BJCompLemma13No2r1
open ProofGen.Conjecture199.BJCompLemma13CrossEdge
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: given a cycle embedding `cyc : Fin 8 → V` that is a longest cycle,
a connected off-cycle component `H`, an `H`-path from `cyc p` to `cyc q` (where
`p ≠ q`), and a path `P` of length `7` from `cyc q` to `cyc p` whose vertices
are all in `range cyc` (and injective), we get a cycle of length `≥ 9 > 8`. -/
private theorem false_of_seven_path_and_HPath {G : SimpleGraph V}
    {cyc : Fin 8 → V} {H : Finset V}
    (hmax : IsLongestCycle G 8 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 8, x ≠ cyc i)
    {i0 i1 i2 i3 i4 i5 i6 i7 : Fin 8}
    (hnodup : ([i0, i1, i2, i3, i4, i5, i6, i7] : List (Fin 8)).Nodup)
    (e0 : G.Adj (cyc i0) (cyc i1))
    (e1 : G.Adj (cyc i1) (cyc i2))
    (e2 : G.Adj (cyc i2) (cyc i3))
    (e3 : G.Adj (cyc i3) (cyc i4))
    (e4 : G.Adj (cyc i4) (cyc i5))
    (e5 : G.Adj (cyc i5) (cyc i6))
    (e6 : G.Adj (cyc i6) (cyc i7))
    (hp : HPath G cyc H (cyc i7) (cyc i0))
  (hmid : ∃ z, z ∈ hp.p.support ∧ z ≠ cyc i7 ∧ z ≠ cyc i0 ∧ z ∈ H) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let P : G.Walk (cyc i0) (cyc i7) :=
    Walk.cons e0 (Walk.cons e1 (Walk.cons e2 (Walk.cons e3
      (Walk.cons e4 (Walk.cons e5 (Walk.cons e6 Walk.nil))))))
  have hP_sup : P.support = [i0, i1, i2, i3, i4, i5, i6, i7].map cyc := rfl
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_sup]
    exact hnodup.map hcyc
  have hP_len : P.length = 7 := rfl
  have hQ_len : 2 ≤ hp.p.length := by
    obtain ⟨z, hz_mem, hz7, hz0, _⟩ := hmid
    have h70 : cyc i7 ≠ cyc i0 := by
      intro hEq
      have h07 : i0 = i7 := hcyc hEq.symm
      simp [List.nodup_cons, h07] at hnodup
    have hsub : ({cyc i7, cyc i0, z} : Finset V) ⊆ hp.p.support.toFinset := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact hp.p.start_mem_support
      · exact hp.p.end_mem_support
      · exact hz_mem
    have hcard3 : ({cyc i7, cyc i0, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h70, hz7.symm]),
          Finset.card_insert_of_notMem (by simp [hz0.symm]),
          Finset.card_singleton]
    have hle : 3 ≤ hp.p.support.length := by
      calc 3 = ({cyc i7, cyc i0, z} : Finset V).card := hcard3.symm
        _ ≤ hp.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp.p.support.length := List.toFinset_card_le _
    have := hp.p.length_support
    omega
  have hdisj_PQ : P.support.tail.Disjoint hp.p.reverse.support.dropLast := by
    intro z hzP hzQ
    have hzP' : z ∈ P.support := List.mem_of_mem_tail hzP
    have hzQ' : z ∈ hp.p.support := by simpa using List.mem_of_mem_dropLast hzQ
    have hne_i0 : z ≠ cyc i0 := by
      intro heq; subst heq
      have hnd := hP_path.support_nodup
      rw [show P.support = cyc i0 :: P.support.tail from by rfl, List.nodup_cons] at hnd
      exact hnd.1 hzP
    have hne_i7 : z ≠ cyc i7 := by
      intro heq; subst heq
      have hnd := hp.isPath.reverse.support_nodup
      have hlast : hp.p.reverse.support.dropLast ++ [cyc i7] = hp.p.reverse.support := by
        simpa [Walk.getLast_support] using
          List.dropLast_append_getLast (Walk.support_ne_nil hp.p.reverse)
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    have hzH : z ∈ H := hp.interior_H z hzQ' hne_i7 hne_i0
    rw [hP_sup] at hzP'
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hzP'
    exact hdisj (cyc k) hzH k rfl
  have hrev_len : hp.p.reverse.length = hp.p.length := Walk.length_reverse _
  exact false_of_two_paths hmax hP_path hp.isPath.reverse hdisj_PQ (by omega) (by omega) (by omega)

/-- **Helper: `L = 8, r = 3` contradiction when `AttSet = {0, 2, 5}`.** -/
private theorem no_L8_normalized {G : SimpleGraph V} {H : Finset V}
    {cyc : Fin 8 → V}
    (hmax : IsLongestCycle G 8 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 8, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hA : AttSet G cyc H = ({0, 2, 5} : Finset (Fin 8)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 8, cyc t = y)
    (htough : NotInK G)
    (hdeg3 : ∀ i : Fin 8, ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc i) y) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h0A : (0 : Fin 8) ∈ AttSet G cyc H := by rw [hA]; decide
  have h2A : (2 : Fin 8) ∈ AttSet G cyc H := by rw [hA]; decide
  have h5A : (5 : Fin 8) ∈ AttSet G cyc H := by rw [hA]; decide
  have hshort : ∀ a b : Fin 8, IsNextAtt G cyc H a b → fdist a b ≤ 3 := by
    intro a b hnext
    have ha : a ∈ ({0, 2, 5} : Finset (Fin 8)) := hA ▸ mem_AttSet.mpr hnext.att_a
    have hb : b ∈ ({0, 2, 5} : Finset (Fin 8)) := hA ▸ mem_AttSet.mpr hnext.att_b
    have hne : a ≠ b := hnext.ne
    have hno : ∀ k : Fin 8, OnOpen a b k → k ∉ ({0, 2, 5} : Finset (Fin 8)) := by
      intro k hk hm
      exact hnext.not_att_of_onOpen hk (mem_AttSet.mp (hA ▸ hm))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hne rfl).elim
    · decide
    · exact (hno 2 (by change 1 ≤ fdist 0 2 ∧ fdist 0 2 < fdist 0 5; decide) (by decide)).elim
    · exact (hno 5 (by change 1 ≤ fdist 2 5 ∧ fdist 2 5 < fdist 2 0; decide) (by decide)).elim
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hno 0 (by change 1 ≤ fdist 5 0 ∧ fdist 5 0 < fdist 5 2; decide) (by decide)).elim
    · exact (hne rfl).elim
  have hB : (AttSet G cyc H).image (@cSucc 8) = ({1, 3, 6} : Finset (Fin 8)) := by
    rw [hA]; decide
  have hC : (AttSet G cyc H).image (@cPred 8) = ({7, 1, 4} : Finset (Fin 8)) := by
    rw [hA]; decide
  have hV_eq : Vatt G cyc H = ({cyc 0, cyc 2, cyc 5} : Finset V) := by
    ext y
    rw [mem_Vatt]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i ∈ ({0, 2, 5} : Finset (Fin 8)) := hA ▸ mem_AttSet.mpr hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl <;> simp
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, mem_AttSet.mp h0A, rfl⟩
      · exact ⟨2, mem_AttSet.mp h2A, rfl⟩
      · exact ⟨5, mem_AttSet.mp h5A, rfl⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hmemU : ∀ k : Fin 8, k ∈ ({1, 3, 6} : Finset (Fin 8)) → cyc k ∈ USucc G cyc H := by
    intro k hk
    have : k ∈ (AttSet G cyc H).image (@cSucc 8) := hB.symm ▸ hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp this
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k : Fin 8, k ∈ ({7, 1, 4} : Finset (Fin 8)) → cyc k ∈ WPred G cyc H := by
    intro k hk
    have : k ∈ (AttSet G cyc H).image (@cPred 8) := hC.symm ▸ hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp this
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hcyc_adj : ∀ i : Fin 8, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hmax.1.2.2 i
    simpa [cSucc_eq_next] using this
  -- Step 1: `cyc 1` is isolated in `G - Vatt`, so `deg ≥ 3` forces `cyc 1 ~ cyc 5`.
  have h1_nbr_in_V : ∀ y : V, G.Adj (cyc 1) y → y ∈ ({cyc 0, cyc 2, cyc 5} : Finset V) := by
    intro y h1y
    by_cases hyH : y ∈ H
    · exact absurd (false_of_att_consec hmax hconn hdisj (mem_AttSet.mp h0A)
        ⟨y, hyH, h1y⟩) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
      fin_cases t
      · simp
      · exact (G.loopless.irrefl (cyc 1) h1y).elim
      · simp
      · exact (hU_indep (hmemU 1 (by decide)) (hmemU 3 (by decide))
          (G.ne_of_adj h1y) h1y).elim
      · exact (hW_indep (hmemW 1 (by decide)) (hmemW 4 (by decide))
          (G.ne_of_adj h1y) h1y).elim
      · simp
      · exact (hU_indep (hmemU 1 (by decide)) (hmemU 6 (by decide))
          (G.ne_of_adj h1y) h1y).elim
      · exact (hW_indep (hmemW 1 (by decide)) (hmemW 7 (by decide))
          (G.ne_of_adj h1y) h1y).elim
  have h15 : G.Adj (cyc 1) (cyc 5) := by
    obtain ⟨S, hScard, hSadj⟩ := hdeg3 1
    have hsub : S ⊆ ({cyc 0, cyc 2, cyc 5} : Finset V) := fun y hy => h1_nbr_in_V y (hSadj y hy)
    have hcard_le : ({cyc 0, cyc 2, cyc 5} : Finset V).card ≤ 3 := by
      calc ({cyc 0, cyc 2, cyc 5} : Finset V).card
          ≤ ({cyc 2, cyc 5} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({cyc 5} : Finset V).card + 1 + 1 := by
              have := Finset.card_insert_le (cyc 2) ({cyc 5} : Finset V); omega
        _ = 3 := by simp
    have hEq : S = ({cyc 0, cyc 2, cyc 5} : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hSadj (cyc 5) (by rw [hEq]; simp)
  -- Step 2: By Module #118, `cyc 3 ~ cyc 7 ∨ cyc 6 ~ cyc 4`.
  have hcross : G.Adj (cyc 3) (cyc 7) ∨ G.Adj (cyc 6) (cyc 4) := by
    apply short_len_2r_add_2_cross_edge hmax hconn hdisj hHne
      (by rw [hA]; decide) hshort (by rw [hA]; decide) hsingle htough
      (u1 := 3) (u2 := 6) (w1 := 4) (w2 := 7)
    · rw [hB, hC]; decide
    · rw [hB, hC]; decide
    · decide
    · rw [hB, hC]; decide
    · rw [hB, hC]; decide
    · decide
  -- Obtain H-paths between the attachment pairs (with explicit interior witness).
  obtain ⟨hp52, hm52⟩ := exists_HPath hcyc hconn hdisj (mem_AttSet.mp h5A) (mem_AttSet.mp h2A) (by decide)
  obtain ⟨hp50, hm50⟩ := exists_HPath hcyc hconn hdisj (mem_AttSet.mp h5A) (mem_AttSet.mp h0A) (by decide)
  -- Step 3: Case split on the forced cross-edge.
  by_cases h64 : G.Adj (cyc 6) (cyc 4)
  · -- Case 1: `0 - 7 - 6 - 4 - 3 - 2 - 1 - 5` + HPath(5, 0)!
    exact false_of_seven_path_and_HPath hmax hdisj
      (i0 := 0) (i1 := 7) (i2 := 6) (i3 := 4) (i4 := 3) (i5 := 2) (i6 := 1) (i7 := 5)
      (by decide)
      (hcyc_adj 7).symm (hcyc_adj 6).symm h64 (hcyc_adj 3).symm (hcyc_adj 2).symm
      (hcyc_adj 1).symm h15 hp50 hm50
  · -- Case 2: `cyc 3 ~ cyc 7`, and `N(cyc 4) ⊆ {cyc 0, cyc 2, cyc 3, cyc 5}`.
    have h37 : G.Adj (cyc 3) (cyc 7) := hcross.resolve_right h64
    have h4_nbr : ∀ y : V, G.Adj (cyc 4) y → y ∈ ({cyc 0, cyc 2, cyc 3, cyc 5} : Finset V) := by
      intro y h4y
      by_cases hyH : y ∈ H
      · have hpred : AttIdx G cyc H 4 := ⟨y, hyH, h4y⟩
        exact absurd (false_of_att_consec hmax hconn hdisj hpred
          (by rw [show cSucc (4 : Fin 8) = 5 by decide]; exact mem_AttSet.mp h5A)) id
      · obtain ⟨t, rfl⟩ := hsingle y hyH
        fin_cases t
        · simp
        · exact (hW_indep (hmemW 4 (by decide)) (hmemW 1 (by decide))
            (G.ne_of_adj h4y) h4y).elim
        · simp
        · simp
        · exact (G.loopless.irrefl (cyc 4) h4y).elim
        · simp
        · exact (h64 h4y.symm).elim
        · exact (hW_indep (hmemW 4 (by decide)) (hmemW 7 (by decide))
            (G.ne_of_adj h4y) h4y).elim
    have h4_0_or_2 : G.Adj (cyc 4) (cyc 0) ∨ G.Adj (cyc 4) (cyc 2) := by
      by_contra hno
      push Not at hno
      obtain ⟨S, hScard, hSadj⟩ := hdeg3 4
      have hsub : S ⊆ ({cyc 3, cyc 5} : Finset V) := by
        intro y hy
        have hm := h4_nbr y (hSadj y hy)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact (hno.1 (hSadj (cyc 0) hy)).elim
        · exact (hno.2 (hSadj (cyc 2) hy)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans
        (le_of_eq (Finset.card_pair (hcyc.ne (by decide : (3 : Fin 8) ≠ 5))))
      omega
    rcases h4_0_or_2 with h40 | h42
    · -- `0 - 1 - 2`? No: `0 - 4 - 3 - 7 - 6 - 5` + wait: we need `1` in the path!
      -- `2 - 1 - 0 - 4 - 3 - 7 - 6 - 5` + HPath(5, 2)!
      exact false_of_seven_path_and_HPath hmax hdisj
        (i0 := 2) (i1 := 1) (i2 := 0) (i3 := 4) (i4 := 3) (i5 := 7) (i6 := 6) (i7 := 5)
        (by decide)
        (hcyc_adj 1).symm (hcyc_adj 0).symm h40.symm (hcyc_adj 3).symm h37
        (hcyc_adj 6).symm (hcyc_adj 5).symm hp52 hm52
    · -- `0 - 1 - 2 - 4 - 3 - 7 - 6 - 5` + HPath(5, 0)!
      exact false_of_seven_path_and_HPath hmax hdisj
        (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 4) (i4 := 3) (i5 := 7) (i6 := 6) (i7 := 5)
        (by decide)
        (hcyc_adj 0) (hcyc_adj 1) h42.symm (hcyc_adj 3).symm h37
        (hcyc_adj 6).symm (hcyc_adj 5).symm hp50 hm50

/-- **Unconditional elimination of `r = 3, L = 8` (Module #119):**
In the short-segment regime with `|AttSet| = 3`, single off-cycle component `H`,
`NotInK G`, and every cycle vertex of degree `≥ 3`, `L = 8` is impossible. -/
theorem short_r3_L8_impossible {G : SimpleGraph V} {H : Finset V}
    {cyc : Fin 8 → V}
    (hmax : IsLongestCycle G 8 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 8, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin 8, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 8, cyc t = y)
    (htough : NotInK G)
    (hdeg3 : ∀ i : Fin 8, ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc i) y) :
    False := by
  classical
  have hid := short_cycle_len_eq hmax hconn hdisj (by omega)
    (Finset.card_pos.mp (by omega)) hshort
  have hIcard : (((AttSet G cyc H).image (@cSucc 8)) ∩
      ((AttSet G cyc H).image (@cPred 8))).card = 1 := by
    rw [hr] at hid; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [hIcard]; omega : 0 < _)
  have hsB : s ∈ (AttSet G cyc H).image (@cSucc 8) := (Finset.mem_inter.mp hs).1
  have hsC : s ∈ (AttSet G cyc H).image (@cPred 8) := (Finset.mem_inter.mp hs).2
  obtain ⟨a0, ha0, ha0s⟩ := Finset.mem_image.mp hsB
  obtain ⟨a1, ha1, ha1s⟩ := Finset.mem_image.mp hsC
  -- Shift the cycle so `a0` lands at `0 : Fin 8`.
  let cyc' : Fin 8 → V := fun i => cyc (a0 + i)
  have hmax' : IsLongestCycle G 8 cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => ?_, fun i => ?_⟩, hmax.2⟩
    · have := hmax.1.2.1 h
      exact add_left_cancel this
    · have : cSucc (a0 + i) = a0 + cSucc i := by
        apply Fin.ext
        change ((a0.val + i.val) % 8 + 1) % 8 = (a0.val + (i.val + 1) % 8) % 8
        omega
      simpa [cyc', this] using hmax.1.2.2 (a0 + i)
  have hdisj' : ∀ x ∈ H, ∀ i : Fin 8, x ≠ cyc' i := fun x hx i => hdisj x hx (a0 + i)
  have hsingle' : ∀ y : V, y ∉ H → ∃ t : Fin 8, cyc' t = y := by
    intro y hy
    obtain ⟨t, ht⟩ := hsingle y hy
    refine ⟨t - a0, ?_⟩
    simp [cyc', ht]
  have hdeg3' : ∀ i : Fin 8, ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc' i) y :=
    fun i => hdeg3 (a0 + i)
  have hatt_shift : ∀ i : Fin 8, i ∈ AttSet G cyc' H ↔ a0 + i ∈ AttSet G cyc H := by
    intro i; simp [mem_AttSet, AttIdx, cyc']
  have h0A' : (0 : Fin 8) ∈ AttSet G cyc' H := by
    rw [hatt_shift]; simpa using ha0
  have h2A' : (2 : Fin 8) ∈ AttSet G cyc' H := by
    rw [hatt_shift]
    have h1 : a0 + 2 = a1 := by
      have ha0s' : a0 + 1 = s := by
        have hstep : cSucc a0 = a0 + 1 := by
          apply Fin.ext; change (a0.val + 1) % 8 = (a0.val + 1) % 8; rfl
        rw [← hstep]; exact ha0s
      have ha1s' : cSucc s = a1 := by rw [← ha1s, cSucc_cPred]
      have hstep2 : cSucc s = s + 1 := by
        apply Fin.ext; change (s.val + 1) % 8 = (s.val + 1) % 8; rfl
      rw [← ha1s', hstep2, ← ha0s', add_assoc]
      rfl
    rwa [h1]
  have hcard' : (AttSet G cyc' H).card = 3 := by
    have hbij : AttSet G cyc' H = (AttSet G cyc H).image (· - a0) := by
      ext i
      simp only [Finset.mem_image, hatt_shift]
      constructor
      · intro hi; exact ⟨a0 + i, hi, by simp⟩
      · rintro ⟨j, hj, rfl⟩; simpa using hj
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg (· + a0) h), hr]
  -- Determine the unique third attachment index `k ∈ Fin 8 \ {0, 2}`.
  have hno1 : (1 : Fin 8) ∉ AttSet G cyc' H := fun h =>
    false_of_att_consec hmax' hconn hdisj' (mem_AttSet.mp h0A')
      (by rw [show cSucc (0 : Fin 8) = 1 by decide]; exact mem_AttSet.mp h)
  have hno3 : (3 : Fin 8) ∉ AttSet G cyc' H := fun h =>
    false_of_att_consec hmax' hconn hdisj' (mem_AttSet.mp h2A')
      (by rw [show cSucc (2 : Fin 8) = 3 by decide]; exact mem_AttSet.mp h)
  have hno7 : (7 : Fin 8) ∉ AttSet G cyc' H := fun h =>
    false_of_att_consec hmax' hconn hdisj' (mem_AttSet.mp h)
      (by rw [show cSucc (7 : Fin 8) = 0 by decide]; exact mem_AttSet.mp h0A')
  have hfdist_add : ∀ x y : Fin 8, fdist (a0 + x) (a0 + y) = fdist x y := by
    intro x y
    exact (by decide : ∀ a x y : Fin 8, fdist (a + x) (a + y) = fdist x y) a0 x y
  have hshort' : ∀ a b : Fin 8, IsNextAtt G cyc' H a b → fdist a b ≤ 3 := by
    intro a b hnext
    have hnext_orig : IsNextAtt G cyc H (a0 + a) (a0 + b) := by
      refine ⟨mem_AttSet.mp ((hatt_shift a).mp (mem_AttSet.mpr hnext.att_a)),
              mem_AttSet.mp ((hatt_shift b).mp (mem_AttSet.mpr hnext.att_b)),
              fun h => hnext.ne (add_left_cancel h), ?_⟩
      intro k hk hka
      have e1 := hfdist_add a (k - a0)
      have e2 := hfdist_add a b
      have hk_eq : a0 + (k - a0) = k := by simp
      rw [hk_eq] at e1
      rw [e1, e2]
      exact hnext.min
        (mem_AttSet.mp ((hatt_shift (k - a0)).mpr (by simpa using mem_AttSet.mpr hk)))
        (fun he => hka (by rw [← he]; simp))
    rw [← hfdist_add a b]
    exact hshort (a0 + a) (a0 + b) hnext_orig
  have hA' : AttSet G cyc' H = ({0, 2, 5} : Finset (Fin 8)) := by
    have hrem : (AttSet G cyc' H \ {0, 2}).card = 1 := by
      have hsub : ({0, 2} : Finset (Fin 8)) ⊆ AttSet G cyc' H := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hcard', Finset.card_pair (by decide)]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (AttSet G cyc' H \ {0, 2}).card)
    have hkA : k ∈ AttSet G cyc' H := (Finset.mem_sdiff.mp hk).1
    have hk_ne : k ≠ 0 ∧ k ≠ 2 := by
      have := (Finset.mem_sdiff.mp hk).2
      simpa [not_or] using this
    have hEq_of_k : ∀ k : Fin 8, k ∈ AttSet G cyc' H → k ≠ 0 → k ≠ 2 →
        AttSet G cyc' H = ({0, 2, k} : Finset (Fin 8)) := by
      intro k hkA hk0 hk2
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard']
        rw [Finset.card_insert_of_notMem (by simp [hk0.symm]),
            Finset.card_insert_of_notMem (by simp [hk2.symm]),
            Finset.card_singleton]
    have hk5 : k = 5 := by
      fin_cases k
      · exact (hk_ne.1 rfl).elim
      · exact (hno1 hkA).elim
      · exact (hk_ne.2 rfl).elim
      · exact (hno3 hkA).elim
      · exfalso
        have hEq4 := hEq_of_k 4 hkA (by decide) (by decide)
        have hnext : IsNextAtt G cyc' H 4 0 := by
          refine ⟨mem_AttSet.mp hkA, mem_AttSet.mp h0A', by decide, ?_⟩
          intro j hja hj4
          have hj_mem : j ∈ ({0, 2, 4} : Finset (Fin 8)) := hEq4 ▸ mem_AttSet.mpr hja
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl | rfl
          · exact le_refl _
          · decide
          · exact (hj4 rfl).elim
        have := hshort' 4 0 hnext
        have : fdist (4 : Fin 8) 0 = 4 := by decide
        omega
      · rfl
      · exfalso
        have hEq6 := hEq_of_k 6 hkA (by decide) (by decide)
        have hnext : IsNextAtt G cyc' H 2 6 := by
          refine ⟨mem_AttSet.mp h2A', mem_AttSet.mp hkA, by decide, ?_⟩
          intro j hja hj2
          have hj_mem : j ∈ ({0, 2, 6} : Finset (Fin 8)) := hEq6 ▸ mem_AttSet.mpr hja
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl | rfl
          · decide
          · exact (hj2 rfl).elim
          · exact le_refl _
        have := hshort' 2 6 hnext
        have : fdist (2 : Fin 8) 6 = 4 := by decide
        omega
      · exact (hno7 hkA).elim
    subst hk5
    exact hEq_of_k 5 hkA (by decide) (by decide)
  exact no_L8_normalized hmax' hconn hdisj' hHne hA' hsingle' htough hdeg3'

/-- **Final `r = 3` Lemma 13 length collapse (Module #119):**
In the short-segment regime with `|AttSet| = 3`, single off-cycle component `H`,
`NotInK G`, and `deg ≥ 3` on `cyc`, **`L = 6, 7, 8` are ALL eliminated**,
leaving **only `L = 9`** (with `USucc ∩ WPred = ∅`, every segment length 2)! -/
theorem lemma13_r3_only_len9 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK G)
    (hdeg3 : ∀ i : Fin L, ∃ S : Finset V, 3 ≤ S.card ∧ ∀ y ∈ S, G.Adj (cyc i) y) :
    L = 9 ∧
      (((AttSet G cyc H).image (@cSucc L)) ∩
        ((AttSet G cyc H).image (@cPred L))).card = 0 ∧
      (∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b = 3) := by
  rcases lemma13_r3_len8_or_len9 hmax hconn hdisj hHne hr hshort hsingle htough with
    ⟨hL8, _⟩ | h9
  · subst hL8
    exact (short_r3_L8_impossible hmax hconn hdisj hHne hr hshort hsingle htough hdeg3).elim
  · exact h9

end ProofGen.Conjecture199.BJCompLemma13NoL8