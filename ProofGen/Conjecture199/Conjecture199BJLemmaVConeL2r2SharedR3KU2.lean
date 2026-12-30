import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedR3K

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `r = 3`, `L = 8` `u2` Exit Restriction & Disjointness (Module #184)

Exact mirror of Module #183 for `u2 = cyc (cSucc i0)` in `Cone G`, `r = 3`,
`L = 8` (`AttSet = {a1, i0, b2}`, shared universal `i0`, arbitrary off-cycle
components of `G - (C ∪ H)`, NO `hsingle` assumption!):

1. **`r3_len8_u2_off_exit_restricted`**:
   Any clean path from an off-cycle neighbor `y` of `u2` to `cyc c` (`c ≠ u2`)
   avoiding `C ∪ H` on its interior satisfies `c ∈ {a1, i0, b2, w2}`
   (never `s`, `w1`, or `u1`).
2. **`r3_len8_w1_u2_no_off_path`**:
   No simple path avoiding `C ∪ H` joins an off-cycle neighbor of `w1` to an
   off-cycle neighbor of `u2` (so the off-cycle components attached to `w1` and
   `u2` are **strictly disjoint**!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3KU2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma r3_att_eq_triple' {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hr : (AttSet G cyc H).card = 3)
    {a1 i0 b2 : Fin L}
    (ha1 : AttIdx G cyc H a1)
    (hi0 : AttIdx G cyc H i0)
    (hb2 : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6) :
    AttSet G cyc H = {a1, i0, b2} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_AttSet.mpr ha1
    · exact mem_AttSet.mpr hi0
    · exact mem_AttSet.mpr hb2
  · have h12 : a1 ≠ i0 := fun h => by rw [h, pos_self] at hp_i0; omega
    have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
    have h23 : i0 ≠ b2 := fun h => by rw [h, hp_b2] at hp_i0; omega
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · omega
    · simp [h23]
    · simp [h12, h13]

/-- **Zero-`hsingle` `r = 3`, `L = 8` clean exit restriction for `u2` (Module #184).** -/
theorem r3_len8_u2_off_exit_restricted {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    {y : V} {c : Fin L}
    (hadj : G.Adj (cyc (cSucc i0)) y)
    (p : G.Walk y (cyc c)) (hp : p.IsPath)
    (hclean : ∀ z ∈ p.support, z ≠ cyc c → ¬ Cmem cyc z ∧ z ∉ H)
    (hc_ne_u2 : c ≠ cSucc i0) :
    c = a1 ∨ c = i0 ∨ c = b2 ∨ c = cPred b2 := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  have hpos_u1 : pos a1 (cSucc a1) = 1 := pos_cSucc_self hL a1
  have hpos_w1 : pos a1 (cPred i0) = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hpos_u2 : pos a1 (cSucc i0) = 4 := by
    have := hsucc_lt i0 (by omega)
    change pos a1 (cSucc i0) = 4; omega
  have hpos_w2 : pos a1 (cPred b2) = 5 := by
    have hne : a1 ≠ b2 := fun h => by rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  have hpos_s : pos a1 (cSucc b2) = 7 := by have := hsucc_lt b2 (by omega); omega
  have ⟨hno_w1u2, _, _, _⟩ :=
    cone_L2r2_shared_i0_forced_multi hmax hconn hdisj hHno hHne
      (by omega) hshort (by omega) htough huniv ha1_att hi0_att hb2_att hb2_att
      hp_i0 hp_b2 (by omega) (by omega) hu1 hu2 hu_ne hw1 hw2 hw_ne
  have mkArc : Arc G cyc H (cyc (cSucc i0)) (cyc c) :=
    { p := Walk.cons hadj p
      isPath := Walk.IsPath.cons hp fun hmem =>
        (hclean (cyc (cSucc i0)) hmem (fun he => hc_ne_u2 (hcyc he.symm))).1 ⟨cSucc i0, rfl⟩
      interior := fun z hz hzv hzc => by
        rw [Walk.support_cons] at hz
        exact hclean z ((List.mem_cons.mp hz).resolve_left hzv) hzc }
  have hne_w1 : c ≠ cPred i0 := by
    intro he; subst he
    exact hno_w1u2.false mkArc.symm
  have hne_u1 : c ≠ cSucc a1 := by
    intro he; subst he
    have hne_ia : i0 ≠ a1 := fun h => by rw [h, pos_self] at hp_i0; omega
    exact no_arc_USucc_distinct hmax hconn hdisj hne_ia hi0_att ha1_att mkArc
  have hne_s : c ≠ cSucc b2 := by
    intro he; subst he
    have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
    have hAtt3 := r3_att_eq_triple' hr ha1_att hi0_att hb2_att hp_i0 hp_b2
    have hcs_eq : cSucc b2 = cPred a1 := by
      apply pos_injective a1
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
      omega
    have hs_in_I : cSucc b2 ∈ (AttSet G cyc H).image (@cSucc L) ∩
        (AttSet G cyc H).image (@cPred L) :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hb2_att),
         hcs_eq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr ha1_att)⟩
    have hnotV : ∀ z ∈ (Walk.cons hadj p).support, z ∉ Vatt G cyc H := by
      intro z hz hzV
      rw [Walk.support_cons] at hz
      rcases List.mem_cons.mp hz with rfl | hpz
      · obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hzV
        have hmem_k : cSucc i0 ∈ AttSet G cyc H := (hcyc hEq) ▸ mem_AttSet.mpr hk
        rw [hAtt3] at hmem_k
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k
        rcases hmem_k with h | h | h <;> (have := congrArg (pos a1) h; (try rw [pos_self] at this); omega)
      · by_cases hzc : z = cyc (cSucc b2)
        · subst hzc
          obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hzV
          have hmem_k : cSucc b2 ∈ AttSet G cyc H := (hcyc hEq) ▸ mem_AttSet.mpr hk
          rw [hAtt3] at hmem_k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k
          rcases hmem_k with h | h | h <;> (have := congrArg (pos a1) h; (try rw [pos_self] at this); omega)
        · obtain ⟨k, _, hEq⟩ := mem_Vatt.mp hzV
          exact (hclean z hpz hzc).1 ⟨k, hEq⟩
    let wRev := (Walk.cons hadj p).reverse
    let qInd : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk
        ⟨cyc (cSucc b2), fun h => hnotV _ (Walk.end_mem_support _) h⟩
        ⟨cyc (cSucc i0), fun h => hnotV _ (Walk.start_mem_support _) h⟩ :=
      wRev.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ) fun z hz =>
        hnotV z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I qInd rfl rfl
    exact hc_ne_u2 hEq
  have hlt : pos a1 c < 8 := by have := pos_lt a1 c; omega
  have hne0 : pos a1 c = 0 ∨ pos a1 c = 1 ∨ pos a1 c = 2 ∨ pos a1 c = 3 ∨
      pos a1 c = 4 ∨ pos a1 c = 5 ∨ pos a1 c = 6 ∨ pos a1 c = 7 := by omega
  rcases hne0 with h | h | h | h | h | h | h | h
  · exact Or.inl (pos_injective a1 (by rw [h, pos_self]))
  · exact absurd (pos_injective a1 (by rw [h, hpos_u1])) hne_u1
  · exact absurd (pos_injective a1 (by rw [h, hpos_w1])) hne_w1
  · exact Or.inr (Or.inl (pos_injective a1 (by rw [h, hp_i0])))
  · exact absurd (pos_injective a1 (by rw [h, hpos_u2])) hc_ne_u2
  · exact Or.inr (Or.inr (Or.inr (pos_injective a1 (by rw [h, hpos_w2]))))
  · exact Or.inr (Or.inr (Or.inl (pos_injective a1 (by rw [h, hp_b2]))))
  · exact absurd (pos_injective a1 (by rw [h, hpos_s])) hne_s

/-- **Zero-`hsingle` `r = 3`, `L = 8` disjointness of `w1`/`u2` off-cycle components (Module #184).** -/
theorem r3_len8_w1_u2_no_off_path {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 i0 b2 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    {y1 y2 : V}
    (ha1 : G.Adj (cyc (cPred i0)) y1)
    (ha2 : G.Adj (cyc (cSucc i0)) y2)
    (p : G.Walk y1 y2) (hp : p.IsPath)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    False := by
  have ⟨hno_w1u2, _, _, _⟩ :=
    cone_L2r2_shared_i0_forced_multi hmax hconn hdisj hHno hHne
      (by omega) hshort (by omega) htough huniv ha1_att hi0_att hb2_att hb2_att
      hp_i0 hp_b2 (by omega) (by omega) hu1 hu2 hu_ne hw1 hw2 hw_ne
  let q : G.Walk y1 (cyc (cSucc i0)) := p.concat ha2.symm
  have hq_path : q.IsPath :=
    Walk.IsPath.concat hp (fun hmem => (hoff (cyc (cSucc i0)) hmem).1 ⟨cSucc i0, rfl⟩) ha2.symm
  let B : Arc G cyc H (cyc (cPred i0)) (cyc (cSucc i0)) :=
    { p := Walk.cons ha1 q
      isPath := Walk.IsPath.cons hq_path fun hmem => by
        rw [Walk.support_concat] at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact (hoff (cyc (cPred i0)) h1).1 ⟨cPred i0, rfl⟩
        · have heq := List.mem_singleton.mp h2
          have hpos_w1 : pos a1 (cPred i0) = 2 := by
            have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
            have := pos_cPred_of_ne (base := a1) (a := i0) hne
            change pos a1 (cPred i0) = 2; omega
          have hpos_u2 : pos a1 (cSucc i0) = 4 := by
            have h := pos_cSucc_of_ne (base := a1) (a := i0) (by
              intro he
              have hp0 := congrArg (pos a1) (congrArg cPred he)
              rw [cPred_cSucc] at hp0
              have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hmax.1.1 a1
              omega)
            omega
          have hp0 := congrArg (pos a1) (hmax.1.2.1 heq)
          omega
      interior := fun z hz hzw hzu => by
        rw [Walk.support_cons] at hz
        have hq := (List.mem_cons.mp hz).resolve_left hzw
        rw [Walk.support_concat] at hq
        exact hoff z (by
          rcases List.mem_append.mp hq with h1 | h2
          · exact h1
          · exact absurd (List.mem_singleton.mp h2) hzu) }
  exact hno_w1u2.false B

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3KU2
