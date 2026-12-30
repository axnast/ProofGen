import ProofGen.Conjecture199.Conjecture199BJCompLemma13Adj2

/-!
# WOWII Conjecture 199 — All-`r` Adjacent Length-2 `u1 ~ w2` Obstructions (Module #165)

Companion to Module #164 (`BJCompLemma13Adj2`), covering the **other** cross-edge
`u1 ~ w2` between two consecutive length-2 segments `(a1, u1, w1, b1)` and
`(b1, u2, w2, b2)` for **ALL `r ≥ 2` and ALL `L ≥ 6`**:

1. **`false_of_adj_len2_u1w2_and_u2b2`**:
   If `u1 ~ w2` and `u2 ~ b2`, then the spanning path
   `b1 — w1 — u1 — w2 — u2 — b2 — (C[b2, a1]) — a1`
   visits all `L` vertices of `cyc` and avoids `H`; closing with an `H`-path
   between `b1` and `a1` contradicts maximality!
2. **`false_of_adj_len2_u1w2_and_w1a1`**:
   If `u1 ~ w2` and `w1 ~ a1`, then the spanning path
   `b1 — u2 — w2 — u1 — w1 — a1 — (C[b2, a1].reverse) — b2`
   visits all `L` vertices of `cyc` and avoids `H`; closing with an `H`-path
   between `b1` and `b2` contradicts maximality!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma13Adj2U1W2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r` adjacent length-2 `u1 ~ w2` + `u2 ~ b2` obstruction (Module #165).** -/
theorem false_of_adj_len2_u1w2_and_u2b2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 b2 : Fin L}
    (hb1_att : AttIdx G cyc H b1)
    (ha1_att : AttIdx G cyc H a1)
    (hL6 : 6 ≤ L)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : (L = 6 ∧ b2 = a1) ∨ (6 < L ∧ pos a1 b2 = 6))
    (hu1_w2 : G.Adj (cyc (cSucc a1)) (cyc (cPred b2)))
    (hu2_b2 : G.Adj (cyc (cSucc b1)) (cyc b2)) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i
    simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  have pos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have pos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := by intro h; rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2; omega
  have pos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4; omega
  have pos_w2 : pos a1 w2 = 5 := by
    rcases hp_b2 with ⟨h6, hba⟩ | ⟨hgt, hb2⟩
    · change pos a1 (cPred b2) = 5
      rw [hba]
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
      omega
    · have hne : a1 ≠ b2 := by intro h; rw [← h, pos_self] at hb2; omega
      have := pos_cPred_of_ne (base := a1) (a := b2) hne
      change pos a1 (cPred b2) = 5; omega
  have hb1_ne_a1 : b1 ≠ a1 := by intro h; rw [h, pos_self] at hp_b1; omega
  have h_b1_w1 : G.Adj (cyc b1) (cyc w1) := by
    have : cSucc w1 = b1 := cSucc_cPred b1
    exact (this ▸ hcyc_adj w1).symm
  have h_w1_u1 : G.Adj (cyc w1) (cyc u1) := by
    have : cSucc u1 = w1 := by
      apply pos_injective a1
      have h := hsucc_lt u1 (by omega); omega
    exact (this ▸ hcyc_adj u1).symm
  have h_w2_u2 : G.Adj (cyc w2) (cyc u2) := by
    have : cSucc u2 = w2 := by
      apply pos_injective a1
      have h := hsucc_lt u2 (by omega); omega
    exact (this ▸ hcyc_adj u2).symm
  let Wtail : G.Walk (cyc b2) (cyc a1) := cycSegWalk hc b2 a1
  let P : G.Walk (cyc b1) (cyc a1) :=
    Walk.cons h_b1_w1 (Walk.cons h_w1_u1 (Walk.cons hu1_w2
      (Walk.cons h_w2_u2 (Walk.cons hu2_b2 Wtail))))
  have hW_mem : ∀ t : Fin L, cyc t ∈ Wtail.support ↔
      t = a1 ∨ (6 ≤ pos a1 t ∧ pos a1 t < L ∧ b2 ≠ a1) := by
    intro t
    rcases hp_b2 with ⟨_, hba⟩ | ⟨hgt, hb2⟩
    · subst hba
      have hnil : Wtail = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        simpa [Wtail] using cycSegWalk_self hc b2
      simp [hnil, hcyc.eq_iff]
    · have hlt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
      have hiff := mem_cycSegWalk_tail_pos_of_gt hc (base := a1) (u := b2) (v := a1) hlt (t := t)
      have hcons : Wtail.support = cyc b2 :: Wtail.support.tail :=
        (Walk.cons_tail_support Wtail).symm
      rw [hcons, List.mem_cons, hcyc.eq_iff, hiff]
      have hne : b2 ≠ a1 := by intro h; rw [h, pos_self] at hb2; omega
      have htlt : pos a1 t < L := pos_lt a1 t
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨by omega, htlt, hne⟩
        · rcases h with h1 | h2
          · exact Or.inr ⟨by omega, htlt, hne⟩
          · rw [pos_self] at h2
            exact Or.inl (pos_injective a1 (by rw [pos_self]; omega))
      · rintro (rfl | ⟨h1, _, _⟩)
        · exact Or.inr (Or.inr (by rw [pos_self]))
        · rcases lt_or_eq_of_le (show pos a1 b2 ≤ pos a1 t by omega) with hlt' | heq
          · exact Or.inr (Or.inl hlt')
          · exact Or.inl (pos_injective a1 heq.symm)
  have hP_path : P.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hWp : Wtail.IsPath := cycSegWalk_isPath hc b2 a1
    have hnotW : ∀ x : Fin L, 1 ≤ pos a1 x → pos a1 x ≤ 4 ∨ pos a1 x = 5 →
        cyc x ∉ Wtail.support := by
      intro x hx1 hx2 hm
      rcases (hW_mem x).mp hm with rfl | ⟨hge, _, _⟩
      · rw [pos_self] at hx1; omega
      · omega
    dsimp only [P]
    have hnot_tail : ∀ x : Fin L, 1 ≤ pos a1 x → pos a1 x ≤ 5 →
        cyc x ∉ Wtail.support := by
      intro x hx1 hx2 hm
      rcases (hW_mem x).mp hm with rfl | ⟨hge, _, _⟩
      · rw [pos_self] at hx1; omega
      · omega
    have hne : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → cyc x ≠ cyc y :=
      fun _ _ hxy he => hxy (congrArg (pos a1) (hcyc he))
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hne b1 w1 (by omega), hne b1 u1 (by omega), hne b1 w2 (by omega),
             hne b1 u2 (by omega), hnot_tail b1 (by omega) (by omega)⟩,
            ⟨hne w1 u1 (by omega), hne w1 w2 (by omega), hne w1 u2 (by omega),
             hnot_tail w1 (by omega) (by omega)⟩,
            ⟨hne u1 w2 (by omega), hne u1 u2 (by omega),
             hnot_tail u1 (by omega) (by omega)⟩,
            ⟨hne w2 u2 (by omega), hnot_tail w2 (by omega) (by omega)⟩,
            ⟨hnot_tail u2 (by omega) (by omega), hWp.support_nodup⟩⟩
  have hall : ∀ i : Fin L, cyc i ∈ P.support := by
    intro i
    dsimp only [P]
    simp only [Walk.support_cons, List.mem_cons]
    have hltL : pos a1 i < L := pos_lt a1 i
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hW_mem i).mpr (Or.inl hi))))))
    by_cases h1 : pos a1 i = 1
    · exact Or.inr (Or.inr (Or.inl (congrArg cyc (pos_injective a1 (by rw [h1, pos_u1])))))
    by_cases h2 : pos a1 i = 2
    · exact Or.inr (Or.inl (congrArg cyc (pos_injective a1 (by rw [h2, pos_w1]))))
    by_cases h3 : pos a1 i = 3
    · exact Or.inl (congrArg cyc (pos_injective a1 (by rw [h3, hp_b1])))
    by_cases h4 : pos a1 i = 4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg cyc (pos_injective a1 (by rw [h4, pos_u2])))))))
    by_cases h5 : pos a1 i = 5
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg cyc (pos_injective a1 (by rw [h5, pos_w2]))))))
    · rcases hp_b2 with ⟨h6, _⟩ | ⟨_, hb2⟩
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ((hW_mem i).mpr (Or.inr ⟨by omega, hltL,
            by intro h; rw [h, pos_self] at hb2; omega⟩))))))
  have hnotH : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | hm
    · exact hdisj _ hzH b1 rfl
    · exact hdisj _ hzH w1 rfl
    · exact hdisj _ hzH u1 rfl
    · exact hdisj _ hzH w2 rfl
    · exact hdisj _ hzH u2 rfl
    · obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc b2 a1 hm
      exact hdisj z hzH t ht.symm
  exact false_of_spanning_path hmax hconn hdisj hb1_att ha1_att hb1_ne_a1
    P hP_path hall hnotH

/-- **All-`r` adjacent length-2 `u1 ~ w2` + `w1 ~ a1` obstruction (Module #165).** -/
theorem false_of_adj_len2_u1w2_and_w1a1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 b1 b2 : Fin L}
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hL6 : 6 ≤ L)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : (L = 6 ∧ b2 = a1) ∨ (6 < L ∧ pos a1 b2 = 6))
    (hu1_w2 : G.Adj (cyc (cSucc a1)) (cyc (cPred b2)))
    (hw1_a1 : G.Adj (cyc (cPred b1)) (cyc a1)) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i
    simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred b1
  let u2 : Fin L := cSucc b1
  let w2 : Fin L := cPred b2
  have pos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have pos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ b1 := by intro h; rw [← h, pos_self] at hp_b1; omega
    have := pos_cPred_of_ne (base := a1) (a := b1) hne
    change pos a1 (cPred b1) = 2; omega
  have pos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt b1 (by omega)
    change pos a1 (cSucc b1) = 4; omega
  have pos_w2 : pos a1 w2 = 5 := by
    rcases hp_b2 with ⟨h6, hba⟩ | ⟨hgt, hb2⟩
    · change pos a1 (cPred b2) = 5
      rw [hba]
      have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
      omega
    · have hne : a1 ≠ b2 := by intro h; rw [← h, pos_self] at hb2; omega
      have := pos_cPred_of_ne (base := a1) (a := b2) hne
      change pos a1 (cPred b2) = 5; omega
  have hb1_ne_b2 : b1 ≠ b2 := by
    intro h
    rcases hp_b2 with ⟨_, hba⟩ | ⟨_, hb2⟩
    · rw [h, hba, pos_self] at hp_b1; omega
    · rw [h, hb2] at hp_b1; omega
  have h_u2_w2 : G.Adj (cyc u2) (cyc w2) := by
    have : cSucc u2 = w2 := by
      apply pos_injective a1
      have h := hsucc_lt u2 (by omega); omega
    exact this ▸ hcyc_adj u2
  have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
    have : cSucc u1 = w1 := by
      apply pos_injective a1
      have h := hsucc_lt u1 (by omega); omega
    exact this ▸ hcyc_adj u1
  let Wtail : G.Walk (cyc a1) (cyc b2) := (cycSegWalk hc b2 a1).reverse
  let P : G.Walk (cyc b1) (cyc b2) :=
    Walk.cons (hcyc_adj b1) (Walk.cons h_u2_w2 (Walk.cons hu1_w2.symm
      (Walk.cons h_u1_w1 (Walk.cons hw1_a1 Wtail))))
  have hW_mem : ∀ t : Fin L, cyc t ∈ Wtail.support ↔
      t = a1 ∨ (6 ≤ pos a1 t ∧ pos a1 t < L ∧ b2 ≠ a1) := by
    intro t
    change cyc t ∈ (cycSegWalk hc b2 a1).reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
    rcases hp_b2 with ⟨_, hba⟩ | ⟨hgt, hb2⟩
    · subst hba
      have hnil : cycSegWalk hc b2 b2 = Walk.nil := by
        rw [Walk.eq_nil_iff_nil, ← Walk.length_eq_zero_iff]
        exact cycSegWalk_self hc b2
      simp [hnil, hcyc.eq_iff]
    · have hlt : pos a1 a1 < pos a1 b2 := by rw [pos_self]; omega
      have hiff := mem_cycSegWalk_tail_pos_of_gt hc (base := a1) (u := b2) (v := a1) hlt (t := t)
      have hcons : (cycSegWalk hc b2 a1).support = cyc b2 :: (cycSegWalk hc b2 a1).support.tail :=
        (Walk.cons_tail_support _).symm
      rw [hcons, List.mem_cons, hcyc.eq_iff, hiff]
      have hne : b2 ≠ a1 := by intro h; rw [h, pos_self] at hb2; omega
      have htlt : pos a1 t < L := pos_lt a1 t
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨by omega, htlt, hne⟩
        · rcases h with h1 | h2
          · exact Or.inr ⟨by omega, htlt, hne⟩
          · rw [pos_self] at h2
            exact Or.inl (pos_injective a1 (by rw [pos_self]; omega))
      · rintro (rfl | ⟨h1, _, _⟩)
        · exact Or.inr (Or.inr (by rw [pos_self]))
        · rcases lt_or_eq_of_le (show pos a1 b2 ≤ pos a1 t by omega) with hlt' | heq
          · exact Or.inr (Or.inl hlt')
          · exact Or.inl (pos_injective a1 heq.symm)
  have hP_path : P.IsPath := by
    refine Walk.IsPath.mk' ?_
    have hWp : Wtail.IsPath := (cycSegWalk_isPath hc b2 a1).reverse
    have hnotW : ∀ x : Fin L, 1 ≤ pos a1 x → pos a1 x ≤ 5 →
        cyc x ∉ Wtail.support := by
      intro x hx1 hx2 hm
      rcases (hW_mem x).mp hm with rfl | ⟨hge, _, _⟩
      · rw [pos_self] at hx1; omega
      · omega
    dsimp only [P]
    have hne : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → cyc x ≠ cyc y :=
      fun _ _ hxy he => hxy (congrArg (pos a1) (hcyc he))
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hne b1 u2 (by omega), hne b1 w2 (by omega), hne b1 u1 (by omega),
             hne b1 w1 (by omega), hnotW b1 (by omega) (by omega)⟩,
            ⟨hne u2 w2 (by omega), hne u2 u1 (by omega), hne u2 w1 (by omega),
             hnotW u2 (by omega) (by omega)⟩,
            ⟨hne w2 u1 (by omega), hne w2 w1 (by omega),
             hnotW w2 (by omega) (by omega)⟩,
            ⟨hne u1 w1 (by omega), hnotW u1 (by omega) (by omega)⟩,
            ⟨hnotW w1 (by omega) (by omega), hWp.support_nodup⟩⟩
  have hall : ∀ i : Fin L, cyc i ∈ P.support := by
    intro i
    dsimp only [P]
    simp only [Walk.support_cons, List.mem_cons]
    have hltL : pos a1 i < L := pos_lt a1 i
    by_cases h0 : pos a1 i = 0
    · have hi : i = a1 := pos_injective a1 (by rw [h0, pos_self])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hW_mem i).mpr (Or.inl hi))))))
    by_cases h1 : pos a1 i = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg cyc (pos_injective a1 (by rw [h1, pos_u1]))))))
    by_cases h2 : pos a1 i = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg cyc (pos_injective a1 (by rw [h2, pos_w1])))))))
    by_cases h3 : pos a1 i = 3
    · exact Or.inl (congrArg cyc (pos_injective a1 (by rw [h3, hp_b1])))
    by_cases h4 : pos a1 i = 4
    · exact Or.inr (Or.inl (congrArg cyc (pos_injective a1 (by rw [h4, pos_u2]))))
    by_cases h5 : pos a1 i = 5
    · exact Or.inr (Or.inr (Or.inl (congrArg cyc (pos_injective a1 (by rw [h5, pos_w2])))))
    · rcases hp_b2 with ⟨h6, _⟩ | ⟨_, hb2⟩
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ((hW_mem i).mpr (Or.inr ⟨by omega, hltL,
            by intro h; rw [h, pos_self] at hb2; omega⟩))))))
  have hnotH : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | hm
    · exact hdisj _ hzH b1 rfl
    · exact hdisj _ hzH u2 rfl
    · exact hdisj _ hzH w2 rfl
    · exact hdisj _ hzH u1 rfl
    · exact hdisj _ hzH w1 rfl
    · change z ∈ (cycSegWalk hc b2 a1).reverse.support at hm
      rw [Walk.support_reverse, List.mem_reverse] at hm
      obtain ⟨t, ht⟩ := cycSegWalk_mem_Cmem hc b2 a1 hm
      exact hdisj z hzH t ht.symm
  exact false_of_spanning_path hmax hconn hdisj hb1_att hb2_att hb1_ne_b2
    P hP_path hall hnotH

end ProofGen.Conjecture199.BJCompLemma13Adj2U1W2
