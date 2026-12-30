import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9

/-!
# WOWII Conjecture 199 — Unconditional Closure of `Cone G`, `r = 3, L = 9` (Module #121)

Completes Module #120 (`Conjecture199BJLemmaVConeL9.lean`): in normalized
`Cone G`, `r = 3, L = 9` (`cyc 0 = none` universal to all of `cyc` and `H`,
`A = {0, 3, 6}`, single off-cycle component `H`, `NotInK (Cone G)`,
`deg_{G} ≥ 2` on `{1, 8}`, and `G - {cyc 6}` / `G - {cyc 3}` connected):

1. **`no_cross_42_cone`**: `¬ G.Adj (cyc 4) (cyc 2)`
   - `1 ~ 3` ⇒ `0 - h3 - 3 - 1 - 2 - 4 - 5 - 6 - 7 - 8 - 0` (len 10!)
   - `8 ~ 3` ⇒ `0 - h3 - 3 - 8 - 7 - 6 - 5 - 4 - 2 - 1 - 0` (len 10!)
   - `deg_{G}(1) ≥ 2` forces **`1 ~ 6`**; `deg_{G}(8) ≥ 2` forces **`8 ~ 6`**.
   - Connectivity of `G - {cyc 6}` forces an edge from `{7, 8}` to
     `{1, 2, 3, 4, 5} ∪ H`, which can only be **`7 ~ 5`** or **`7 ~ 3`**.
   - `7 ~ 5` ⇒ `0 - h3 - 3 - 4 - 2 - 1 - 6 - 5 - 7 - 8 - 0` (len 10!)
   - `7 ~ 3` ⇒ `0 - h3 - 3 - 7 - 8 - 6 - 5 - 4 - 2 - 1 - 0` (len 10!)
2. **`no_cross_75_cone`**: exact mirror of `no_cross_42_cone` under `i ↦ -i`!
3. **`cone_r3_L9_impossible`**: combines Module #120's
   `cone_L9_cross_edge_forces_42_or_75` with `no_cross_42_cone` and
   `no_cross_75_cone` to **completely eliminate `r = 3, L = 9` in `Cone G`!**

Combined with Module #119 (`L = 6, 7, 8` eliminated), the **entire `r = 3`
short-segment slice of `Cone G` is now 100% unconditionally closed!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL9Close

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
open ProofGen.Conjecture199.BJLemmaVConeL9
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Helper:** if `G - {cyc 0, cyc 6}` is connected (i.e., `κ(G) ≥ 2`), then
there must exist an edge between `{cyc 7, cyc 8}` and the rest of
`V \ {cyc 0, cyc 6}`. -/
private theorem exists_edge_out_of_78 {G : SimpleGraph V} {cyc : Fin 9 → V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    ∃ (p : Fin 9) (y : V), (p = 7 ∨ p = 8) ∧ y ≠ cyc 0 ∧ y ≠ cyc 6 ∧
      y ≠ cyc 7 ∧ y ≠ cyc 8 ∧ G.Adj (cyc p) y := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let S06 : Finset V := {cyc 0, cyc 6}
  have h7_notS : cyc 7 ∉ S06 := by
    simp [S06, hcyc.ne (by decide : (7 : Fin 9) ≠ 0), hcyc.ne (by decide : (7 : Fin 9) ≠ 6)]
  have h1_notS : cyc 1 ∉ S06 := by
    simp [S06, hcyc.ne (by decide : (1 : Fin 9) ≠ 0), hcyc.ne (by decide : (1 : Fin 9) ≠ 6)]
  obtain ⟨w⟩ := hconn_m06 ⟨cyc 7, h7_notS⟩ ⟨cyc 1, h1_notS⟩
  have hex : ∀ {a b : {x : V // x ∈ (S06 : Set V)ᶜ}},
      (G.induce ((S06 : Set V)ᶜ)).Walk a b →
      (a.val = cyc 7 ∨ a.val = cyc 8) →
      (b.val ≠ cyc 7 ∧ b.val ≠ cyc 8) →
      ∃ (p : Fin 9) (y : V), (p = 7 ∨ p = 8) ∧ y ≠ cyc 0 ∧ y ≠ cyc 6 ∧
        y ≠ cyc 7 ∧ y ≠ cyc 8 ∧ G.Adj (cyc p) y := by
    intro a b wk ha hb
    induction wk with
    | nil =>
      rcases ha with h7 | h8
      · exact (hb.1 h7).elim
      · exact (hb.2 h8).elim
    | @cons x y z hadj _ ih =>
      by_cases hy78 : y.val = cyc 7 ∨ y.val = cyc 8
      · exact ih hy78 hb
      · push Not at hy78
        have hy_notS : y.val ≠ cyc 0 ∧ y.val ≠ cyc 6 := by
          have := y.property
          simp only [S06, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
          exact this
        rcases ha with hx7 | hx8
        · exact ⟨7, y.val, Or.inl rfl, hy_notS.1, hy_notS.2, hy78.1, hy78.2, hx7 ▸ hadj⟩
        · exact ⟨8, y.val, Or.inr rfl, hy_notS.1, hy_notS.2, hy78.1, hy78.2, hx8 ▸ hadj⟩
  exact hex w (Or.inl rfl) ⟨hcyc.ne (by decide : (1 : Fin 9) ≠ 7),
    hcyc.ne (by decide : (1 : Fin 9) ≠ 8)⟩

/-- **Kills `4 ~ 2` in normalized `Cone G`, `r = 3, L = 9` (Module #121).** -/
theorem no_cross_42_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc t = y)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    ¬ G.Adj (cyc 4) (cyc 2) := by
  intro h42
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have ⟨h3, hh3H, h3h⟩ := h3A
  have hno15 := no_cross_15_cone hmax hconn hdisj huniv0 h3A h6A
  have hno48 := no_cross_48_cone hmax hconn hdisj huniv0 h3A h6A
  have hno18 := no_cross_18_cone hmax hconn hdisj huniv0 h3A h6A
  have hno72 := no_cross_72_cone hmax hconn hdisj huniv0 hunivH hA hsingle hdeg2_1
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hB : (AttSet G cyc H).image (@cSucc 9) = ({1, 4, 7} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hC : (AttSet G cyc H).image (@cPred 9) = ({8, 2, 5} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hmemU : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) → cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k : Fin 9, k ∈ ({8, 2, 5} : Finset (Fin 9)) → cyc k ∈ WPred G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hk)
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  -- Step 1: `1 ~ 3` ⇒ `0 - h3 - 3 - 1 - 2 - 4 - 5 - 6 - 7 - 8 - 0`.
  have hno13 : ¬ G.Adj (cyc 1) (cyc 3) := by
    intro h13
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 1) (i3 := 2) (i4 := 4) (i5 := 5) (i6 := 6) (i7 := 7) (i8 := 8)
      (by decide)
      h3h.symm h13.symm (hcyc_adj 1) h42.symm (hcyc_adj 4) (hcyc_adj 5)
      (hcyc_adj 6) (hcyc_adj 7)
  -- Step 2: `8 ~ 3` ⇒ `0 - h3 - 3 - 8 - 7 - 6 - 5 - 4 - 2 - 1 - 0`.
  have hno83 : ¬ G.Adj (cyc 8) (cyc 3) := by
    intro h83
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 8) (i3 := 7) (i4 := 6) (i5 := 5) (i6 := 4) (i7 := 2) (i8 := 1)
      (by decide)
      h3h.symm h83.symm (hcyc_adj 7).symm (hcyc_adj 6).symm (hcyc_adj 5).symm
      (hcyc_adj 4).symm h42 (hcyc_adj 1).symm
  -- Step 3: `deg_{G}(1) ≥ 2` forces `1 ~ 6`.
  have h16 : G.Adj (cyc 1) (cyc 6) := by
    by_contra hno
    obtain ⟨S, hScard, hS⟩ := hdeg2_1
    have hsub : S ⊆ ({cyc 2} : Finset V) := by
      intro y hy
      obtain ⟨hne0, h1y⟩ := hS y hy
      by_cases hyH : y ∈ H
      · exact absurd (false_of_att_consec hmax hconn hdisj h0A ⟨y, hyH, h1y⟩) id
      · obtain ⟨t, rfl⟩ := hsingle y hyH
        fin_cases t
        · exact (hne0 rfl).elim
        · exact (G.loopless.irrefl (cyc 1) h1y).elim
        · simp
        · exact (hno13 h1y).elim
        · exact (hU_indep (hmemU 1 (by decide)) (hmemU 4 (by decide))
            (G.ne_of_adj h1y) h1y).elim
        · exact (hno15 h1y).elim
        · exact (hno h1y).elim
        · exact (hU_indep (hmemU 1 (by decide)) (hmemU 7 (by decide))
            (G.ne_of_adj h1y) h1y).elim
        · exact (hno18 h1y).elim
    have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Step 4: `deg_{G}(8) ≥ 2` forces `8 ~ 6`.
  have h86 : G.Adj (cyc 8) (cyc 6) := by
    by_contra hno
    obtain ⟨S, hScard, hS⟩ := hdeg2_8
    have hsub : S ⊆ ({cyc 7} : Finset V) := by
      intro y hy
      obtain ⟨hne0, h8y⟩ := hS y hy
      by_cases hyH : y ∈ H
      · have hpred : AttIdx G cyc H 8 := ⟨y, hyH, h8y⟩
        exact absurd (false_of_att_consec hmax hconn hdisj hpred
          (by rw [show cSucc (8 : Fin 9) = 0 by decide]; exact h0A)) id
      · obtain ⟨t, rfl⟩ := hsingle y hyH
        fin_cases t
        · exact (hne0 rfl).elim
        · exact (hno18 h8y.symm).elim
        · exact (hW_indep (hmemW 8 (by decide)) (hmemW 2 (by decide))
            (G.ne_of_adj h8y) h8y).elim
        · exact (hno83 h8y).elim
        · exact (hno48 h8y.symm).elim
        · exact (hW_indep (hmemW 8 (by decide)) (hmemW 5 (by decide))
            (G.ne_of_adj h8y) h8y).elim
        · exact (hno h8y).elim
        · simp
        · exact (G.loopless.irrefl (cyc 8) h8y).elim
    have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Step 5: Connectivity of `G - {cyc 0, cyc 6}` forces `7 ~ 3 ∨ 7 ~ 5`.
  obtain ⟨p, y, hp78, hy0, hy6, hy7, hy8, hpy⟩ :=
    exists_edge_out_of_78 hmax hconn_m06
  have h7_3_or_5 : G.Adj (cyc 7) (cyc 3) ∨ G.Adj (cyc 7) (cyc 5) := by
    by_cases hyH : y ∈ H
    · rcases hp78 with rfl | rfl
      · exact absurd (false_of_att_consec hmax hconn hdisj h6A ⟨y, hyH, hpy⟩) id
      · have hpred : AttIdx G cyc H 8 := ⟨y, hyH, hpy⟩
        exact absurd (false_of_att_consec hmax hconn hdisj hpred
          (by rw [show cSucc (8 : Fin 9) = 0 by decide]; exact h0A)) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
      rcases hp78 with rfl | rfl
      · fin_cases t
        · exact (hy0 rfl).elim
        · exact (hU_indep (hmemU 7 (by decide)) (hmemU 1 (by decide))
            (G.ne_of_adj hpy) hpy).elim
        · exact (hno72 hpy).elim
        · exact Or.inl hpy
        · exact (hU_indep (hmemU 7 (by decide)) (hmemU 4 (by decide))
            (G.ne_of_adj hpy) hpy).elim
        · exact Or.inr hpy
        · exact (hy6 rfl).elim
        · exact (hy7 rfl).elim
        · exact (hy8 rfl).elim
      · fin_cases t
        · exact (hy0 rfl).elim
        · exact (hno18 hpy.symm).elim
        · exact (hW_indep (hmemW 8 (by decide)) (hmemW 2 (by decide))
            (G.ne_of_adj hpy) hpy).elim
        · exact (hno83 hpy).elim
        · exact (hno48 hpy.symm).elim
        · exact (hW_indep (hmemW 8 (by decide)) (hmemW 5 (by decide))
            (G.ne_of_adj hpy) hpy).elim
        · exact (hy6 rfl).elim
        · exact (hy7 rfl).elim
        · exact (hy8 rfl).elim
  -- Step 6: Both `7 ~ 5` and `7 ~ 3` close to 10-cycles!
  rcases h7_3_or_5 with h73 | h75
  · -- `0 - h3 - 3 - 7 - 8 - 6 - 5 - 4 - 2 - 1 - 0`.
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 7) (i3 := 8) (i4 := 6) (i5 := 5) (i6 := 4) (i7 := 2) (i8 := 1)
      (by decide)
      h3h.symm h73.symm (hcyc_adj 7) h86 (hcyc_adj 5).symm (hcyc_adj 4).symm
      h42 (hcyc_adj 1).symm
  · -- `0 - h3 - 3 - 4 - 2 - 1 - 6 - 5 - 7 - 8 - 0`.
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 4) (i3 := 2) (i4 := 1) (i5 := 6) (i6 := 5) (i7 := 7) (i8 := 8)
      (by decide)
      h3h.symm (hcyc_adj 3) h42 (hcyc_adj 1).symm h16 (hcyc_adj 5).symm
      h75.symm (hcyc_adj 7)

/-- **Kills `7 ~ 5` in normalized `Cone G`, `r = 3, L = 9` (exact mirror of `no_cross_42_cone`
under `i ↦ -i`).** -/
theorem no_cross_75_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc t = y)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m03 : (G.induce (({cyc 0, cyc 3} : Finset V) : Set V)ᶜ).Connected) :
    ¬ G.Adj (cyc 7) (cyc 5) := by
  intro h75
  let cyc' : Fin 9 → V := fun i => cyc (-i)
  have hmax' : IsLongestCycle G 9 cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc i) = -i := by
      have : ∀ j : Fin 9, cSucc (-cSucc j) = -j := by decide
      exact this i
    exact (hc ▸ hmax.1.2.2 (-cSucc i)).symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have huniv0' : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc' 0) (cyc' i) := by
    intro i hi
    have h0 : (-0 : Fin 9) = 0 := by decide
    change G.Adj (cyc (-0)) (cyc (-i))
    rw [h0]
    exact huniv0 (-i) (fun he => hi (by simpa using congrArg Neg.neg he))
  have hunivH' : ∀ h ∈ H, G.Adj (cyc' 0) h := fun h hh => by
    change G.Adj (cyc (-0)) h
    rw [show (-0 : Fin 9) = 0 by decide]
    exact hunivH h hh
  have hA' : AttSet G cyc' H = ({0, 3, 6} : Finset (Fin 9)) := by
    ext i
    simp only [mem_AttSet, AttIdx, cyc']
    have : -i ∈ AttSet G cyc H ↔ -i ∈ ({0, 3, 6} : Finset (Fin 9)) := by rw [hA]
    rw [mem_AttSet] at this
    change AttIdx G cyc H (-i) ↔ i ∈ ({0, 3, 6} : Finset (Fin 9))
    rw [this]
    have hneg : ∀ j : Fin 9, -j ∈ ({0, 3, 6} : Finset (Fin 9)) ↔ j ∈ ({0, 3, 6} : Finset (Fin 9)) :=
      by decide
    exact hneg i
  have hsingle' : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc' t = y := by
    intro y hy
    obtain ⟨t, ht⟩ := hsingle y hy
    exact ⟨-t, by simpa [cyc'] using ht⟩
  have hdeg2_1' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 1) y := by
    simpa [cyc', show (-0 : Fin 9) = 0 by decide, show (-1 : Fin 9) = 8 by decide] using hdeg2_8
  have hdeg2_8' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 8) y := by
    simpa [cyc', show (-0 : Fin 9) = 0 by decide, show (-8 : Fin 9) = 1 by decide] using hdeg2_1
  have hconn_m06' : (G.induce (({cyc' 0, cyc' 6} : Finset V) : Set V)ᶜ).Connected := by
    change (G.induce (({cyc (-0), cyc (-6)} : Finset V) : Set V)ᶜ).Connected
    rw [show (-0 : Fin 9) = 0 by decide, show (-6 : Fin 9) = 3 by decide]
    exact hconn_m03
  exact no_cross_42_cone hmax' hconn hdisj' huniv0' hunivH' hA' hsingle'
    hdeg2_1' hdeg2_8' hconn_m06'
    (by simpa [cyc', show (-4 : Fin 9) = 5 by decide, show (-2 : Fin 9) = 7 by decide] using h75.symm)

/-- **COMPLETE UNCONDITIONAL CLOSURE OF `Cone G`, `r = 3, L = 9` (Module #121):**
In normalized `Cone G`, `r = 3, L = 9` (`cyc 0 = none` universal, `A = {0, 3, 6}`,
single off-cycle component `H`, `NotInK (Cone G)`, `deg_G ≥ 2` on `{1, 8}`,
and `G - {cyc 3}`, `G - {cyc 6}` connected), a contradiction follows unconditionally! -/
theorem cone_r3_L9_impossible {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc t = y)
    (htough : NotInK G)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m03 : (G.induce (({cyc 0, cyc 3} : Finset V) : Set V)ᶜ).Connected)
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    False := by
  rcases cone_L9_cross_edge_forces_42_or_75 hmax hconn hdisj hHne huniv0 hunivH
      hA hsingle htough hdeg2_1 with h42 | h75
  · exact no_cross_42_cone hmax hconn hdisj huniv0 hunivH hA hsingle
      hdeg2_1 hdeg2_8 hconn_m06 h42
  · exact no_cross_75_cone hmax hconn hdisj huniv0 hunivH hA hsingle
      hdeg2_1 hdeg2_8 hconn_m03 h75

end ProofGen.Conjecture199.BJLemmaVConeL9Close