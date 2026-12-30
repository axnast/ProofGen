import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2SharedMultiR3

/-!
# WOWII Conjecture 199 — Unconditional Zero-`hsingle` `r = 3`, `L = 8` Shared-`i0` Closure (Module #186)

**COMPLETELY AND UNCONDITIONALLY CLOSES `r = 3, L = 8` with shared universal `i0`
for arbitrary off-cycle components of `G - (C ∪ H)` (ZERO `hsingle` assumption!)**

**Proof (10 lines!):**
1. By Module #182 (`cone_L2r2_shared_i0_r3_w1_has_off_nbr`), `w1 = cyc (cPred i0)`
   has an off-cycle neighbor `y1` with `¬ Cmem cyc y1`, `y1 ∉ H`, and
   `G.Adj (cyc w1) y1`.
2. Consider the 5-element set `I = {h0, cyc s, y1, cyc u1, cyc u2}` (where
   `h0 ∈ H`, `s = cSucc b2 ∈ B ∩ C`, `u1 = cSucc a1`, `u2 = cSucc i0`).
   Since `AlphaLe G 4` (`|AttSet| + 1 = 4`), `I` cannot be independent!
   Every non-`(y1, u1)` pair is forbidden:
   - `h0` has no edge to `s, u1, u2` (by `hHno` + `AttSet = {a1, i0, b2}`) or `y1` (by `hHno`).
   - `s` has no edge to `u1, u2` or `y1` (by `no_walk_BC_inter_to_other_in_delVatt`, #169).
   - `u1` has no edge to `u2` (by `comp_U_indep`).
   - `y1` has no edge to `u2` (otherwise `w1 — y1 — u2` is an `Arc w1 → u2`,
     forbidden by `cone_L2r2_shared_i0_forced_multi`, #180).
   Hence **`G.Adj y1 (cyc u1)`** is forced unconditionally!
3. Inserting `y1` into the cycle edge `u1 — w1` (`cSucc u1 = w1`) yields a simple
   cycle of length **`L + 1 > L`**, directly contradicting `hmax`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMultiR3
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Inserting an off-cycle vertex `y` adjacent to `u` and `cSucc u` contradicts
longest-cycle maximality (`L + 1 > L`).** -/
theorem false_of_insert_adj_cSucc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} (hmax : IsLongestCycle G L cyc)
    {u : Fin L} {y : V}
    (hyC : ¬ Cmem cyc y)
    (h1 : G.Adj (cyc u) y)
    (h2 : G.Adj y (cyc (cSucc u))) :
    False := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  -- Build a spanning cycle of length `L + 1` via `cyc' : Fin (L + 1) → V`:
  -- `0 ↦ cyc u`, `1 ↦ y`, `k + 1 ↦ cyc (next^[k] u)` for `1 ≤ k ≤ L - 1`
  let cyc' : Fin (L + 1) → V := fun i =>
    if i.val = 0 then cyc u
    else if i.val = 1 then y
    else cyc ((next^[i.val - 1]) u)
  have hlen : (L + 1) = L + 1 := rfl
  have hiter_inj : ∀ k1 k2 : ℕ, k1 < L → k2 < L →
      (next^[k1]) u = (next^[k2]) u → k1 = k2 := by
    intro k1 k2 h1 h2 heq
    exact (next_iter_eq_iff h1 h2).mp heq
  have hcyc'_inj : Function.Injective cyc' := by
    intro i j hij
    dsimp only [cyc'] at hij
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hij
      by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hj0, ↓reduceIte] at hij
        by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceIte] at hij
          exact (hyC ⟨u, hij⟩).elim
        · simp only [hj1, ↓reduceIte] at hij
          have he := hiter_inj 0 (j.val - 1) (by omega) (by omega) (hcyc hij)
          omega
    · simp only [hi0, ↓reduceIte] at hij
      by_cases hi1 : i.val = 1
      · simp only [hi1, ↓reduceIte] at hij
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at hij
          exact (hyC ⟨u, hij.symm⟩).elim
        · simp only [hj0, ↓reduceIte] at hij
          by_cases hj1 : j.val = 1
          · exact Fin.ext (by omega)
          · simp only [hj1, ↓reduceIte] at hij
            exact (hyC ⟨(next^[j.val - 1]) u, hij.symm⟩).elim
      · simp only [hi1, ↓reduceIte] at hij
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at hij
          have he := hiter_inj (i.val - 1) 0 (by omega) (by omega) (hcyc hij)
          omega
        · simp only [hj0, ↓reduceIte] at hij
          by_cases hj1 : j.val = 1
          · simp only [hj1, ↓reduceIte] at hij
            exact (hyC ⟨(next^[i.val - 1]) u, hij⟩).elim
          · simp only [hj1, ↓reduceIte] at hij
            have he := hiter_inj (i.val - 1) (j.val - 1) (by omega) (by omega) (hcyc hij)
            exact Fin.ext (by omega)
  have hcyc'_adj : ∀ i : Fin (L + 1), G.Adj (cyc' i) (cyc' (next i)) := by
    intro i
    have hnext_val : (next i).val = if i.val + 1 < L + 1 then i.val + 1 else 0 := by
      simp only [next, Fin.val_mk]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have he : i.val + 1 = L + 1 := by omega
        rw [he, Nat.mod_self]
    by_cases hi0 : i.val = 0
    · have hnv : (next i).val = 1 := by rw [hnext_val, hi0]; simp; omega
      simp only [cyc', hi0, hnv, ↓reduceIte, (by omega : ¬ (1 = 0))]
      exact h1
    · by_cases hi1 : i.val = 1
      · have hnv : (next i).val = 2 := by rw [hnext_val, hi1]; simp; omega
        simp only [cyc', hi1, hnv, ↓reduceIte,
          (by omega : ¬ (1 = 0)), (by omega : ¬ (2 = 0)), (by omega : ¬ (2 = 1))]
        simpa [cSucc_eq_next] using h2
      · by_cases hiL : i.val = L
        · have hnv : (next i).val = 0 := by rw [hnext_val, hiL]; simp
          simp only [cyc', hiL, hnv, ↓reduceIte]
          rw [if_neg (by omega), if_neg (by omega)]
          have hstep : cSucc ((next^[L - 1]) u) = u := by
            rw [cSucc_eq_next, ← Function.iterate_succ_apply' next (L - 1) u]
            have hLm : (L - 1).succ = L := by omega
            rw [hLm]
            apply Fin.ext
            rw [next_iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          have := hcyc_adj ((next^[L - 1]) u)
          rwa [hstep] at this
        · have hnv : (next i).val = i.val + 1 := by
            rw [hnext_val, if_pos (by omega)]
          simp only [cyc', hi0, hi1, hnv, ↓reduceIte, Nat.add_sub_cancel]
          rw [if_neg (by omega), if_neg (by omega)]
          have hstep : cSucc ((next^[i.val - 1]) u) = (next^[i.val]) u := by
            rw [cSucc_eq_next, ← Function.iterate_succ_apply' next (i.val - 1) u]
            have hm : (i.val - 1).succ = i.val := by omega
            rw [hm]
          have := hcyc_adj ((next^[i.val - 1]) u)
          rwa [hstep] at this
  have hEmb : IsCycleEmb G (L + 1) cyc' := ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  have hle := hmax.2 (L + 1) cyc' hEmb
  omega

/-- **Unconditional Zero-`hsingle` `r = 3`, `L = 8` Shared-`i0` Closure (Module #186):**
Rules out `r = 3, L = 8` with shared universal `i0` for **arbitrary off-cycle
components of `G - (C ∪ H)`** (NO `hsingle` assumption!). -/
theorem cone_L2r2_shared_i0_r3_false_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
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
    (hdeg : ∃ y1 y2 : V, y1 ≠ y2 ∧ y1 ≠ cyc i0 ∧ y2 ≠ cyc i0 ∧
      G.Adj (cyc (cPred i0)) y1 ∧ G.Adj (cyc (cPred i0)) y2) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hAtt3 : AttSet G cyc H = {a1, i0, b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_AttSet.mpr ha1_att
      · exact mem_AttSet.mpr hi0_att
      · exact mem_AttSet.mpr hb2_att
    · have h12 : a1 ≠ i0 := fun h => by rw [h, pos_self] at hp_i0; omega
      have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
      have h23 : i0 ≠ b2 := fun h => by rw [h, hp_b2] at hp_i0; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h23]
      · simp [h12, h13]
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred i0
  let u2 : Fin L := cSucc i0
  let s : Fin L := cSucc b2
  have hpos_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have hpos_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hpos_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt i0 (by omega)
    change pos a1 (cSucc i0) = 4; omega
  have hpos_s : pos a1 s = 7 := by
    have := hsucc_lt b2 (by omega)
    change pos a1 (cSucc b2) = 7; omega
  have hnot_att : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨ pos a1 t = 7 →
      t ∉ AttSet G cyc H := by
    intro t ht hm
    rw [hAtt3] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> (try rw [pos_self] at ht) <;> omega
  have hnotV : ∀ t : Fin L, pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4 ∨ pos a1 t = 7 →
      cyc t ∉ Vatt G cyc H := by
    intro t ht hv
    obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hv
    exact hnot_att t ht (hcyc hEq ▸ mem_AttSet.mpr hk)
  have hcs_eq : s = cPred a1 := by
    apply pos_injective a1
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  have hs_in_I : s ∈ (AttSet G cyc H).image (@cSucc L) ∩
      (AttSet G cyc H).image (@cPred L) :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hb2_att),
       hcs_eq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr ha1_att)⟩
  -- Step 1: get off-cycle neighbor `y1` of `w1`
  obtain ⟨y1, hy1C, hy1H, hw1_y1⟩ :=
    cone_L2r2_shared_i0_r3_w1_has_off_nbr hmax hconn hdisj hHno hHne
      hr hshort hL8 htough huniv ha1_att hi0_att hb2_att hp_i0 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne hdeg
  -- Step 2: `⟨h0, cyc s, y1, cyc u1, cyc u2⟩` forbids `¬ G.Adj y1 (cyc u1)`
  have hno_w1u2 := (cone_L2r2_shared_i0_forced_multi hmax hconn hdisj hHno hHne
    (by omega) hshort (by omega) htough huniv ha1_att hi0_att hb2_att hb2_att
    hp_i0 hp_b2 (by omega) (by omega) hu1 hu2 hu_ne hw1 hw2 hw_ne).1
  obtain ⟨h0, hh0⟩ := hHne
  have hno_h0_cyc : ∀ t : Fin L, t ∉ AttSet G cyc H → ¬ G.Adj h0 (cyc t) := by
    intro t ht hadj
    exact ht (mem_AttSet.mpr ⟨h0, hh0, hadj.symm⟩)
  have hno_h0_y1 : ¬ G.Adj h0 y1 := by
    intro hadj
    obtain ⟨k, hk⟩ := hHno h0 hh0 y1 hy1H hadj
    exact hy1C ⟨k, hk⟩
  have hno_s_other : ∀ t : Fin L, t ≠ s →
      (pos a1 t = 1 ∨ pos a1 t = 2 ∨ pos a1 t = 4) → ¬ G.Adj (cyc s) (cyc t) := by
    intro t hne ht hadj
    let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc s, hnotV s (by omega)⟩
    let vt : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc t, hnotV t (by rcases ht with h | h | h <;> omega)⟩
    let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vt :=
      Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vt from hadj) Walk.nil
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I w rfl rfl
    exact hne hEq.symm
  have hno_s_y1 : ¬ G.Adj (cyc s) y1 := by
    intro hadj
    have hy1V : y1 ∉ Vatt G cyc H := fun hv => by
      obtain ⟨k, _, hEq⟩ := mem_Vatt.mp hv; exact hy1C ⟨k, hEq⟩
    let vs : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc s, hnotV s (by omega)⟩
    let vy : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} := ⟨y1, hy1V⟩
    let vw : {z : V // z ∈ ((Vatt G cyc H : Finset V) : Set V)ᶜ} :=
      ⟨cyc w1, hnotV w1 (by omega)⟩
    let w : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk vs vw :=
      Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vs vy from hadj)
        (Walk.cons (show (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Adj vy vw from hw1_y1.symm)
          Walk.nil)
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I w rfl rfl
    have hp := congrArg (pos a1) hEq
    omega
  have hno_y1_u2 : ¬ G.Adj y1 (cyc u2) := by
    intro hadj
    have hne_w1u2 : cyc w1 ≠ cyc u2 := fun h => by
      have hp := congrArg (pos a1) (hcyc h); omega
    let B : Arc G cyc H (cyc w1) (cyc u2) :=
      { p := Walk.cons hw1_y1 (Walk.cons hadj Walk.nil)
        isPath := Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [show y1 ≠ cyc u2 from fun h => hy1C ⟨u2, h.symm⟩]))
          (by simp [show cyc w1 ≠ y1 from fun h => hy1C ⟨w1, h⟩, hne_w1u2])
        interior := fun z hz hzw hzu => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl hzw
          · exact ⟨hy1C, hy1H⟩
          · exact absurd rfl hzu }
    exact hno_w1u2.false B
  have hno_u1_u2 : ¬ G.Adj (cyc u1) (cyc u2) := by
    intro hadj
    have hU := comp_U_indep hmax hconn hdisj
    exact hU (mem_USucc.mpr ⟨a1, ha1_att, rfl⟩) (mem_USucc.mpr ⟨i0, hi0_att, rfl⟩)
      (G.ne_of_adj hadj) hadj
  have hy1_u1 : G.Adj y1 (cyc u1) := by
    by_contra hnot
    let I : Finset V := {h0, cyc s, y1, cyc u1, cyc u2}
    have hcard : I.card = 5 := by
      have hne_cyc : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → cyc x ≠ cyc y :=
        fun _ _ hxy he => hxy (congrArg (pos a1) (hcyc he))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne_cyc u1 u2 (by omega)]
      · simp [show y1 ≠ cyc u1 from fun h => hy1C ⟨u1, h.symm⟩,
              show y1 ≠ cyc u2 from fun h => hy1C ⟨u2, h.symm⟩]
      · simp [show cyc s ≠ y1 from fun h => hy1C ⟨s, h⟩,
              hne_cyc s u1 (by omega), hne_cyc s u2 (by omega)]
      · simp [hdisj h0 hh0 s, show h0 ≠ y1 from fun h => hy1H (h ▸ hh0),
              hdisj h0 hh0 u1, hdisj h0 hh0 u2]
    have hInd : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals try exact hxy rfl
      all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) hadj
      all_goals try exact hno_h0_cyc _ (hnot_att _ (by omega)) hadj.symm
      all_goals try exact hno_h0_y1 hadj
      all_goals try exact hno_h0_y1 hadj.symm
      all_goals try exact hno_s_y1 hadj
      all_goals try exact hno_s_y1 hadj.symm
      all_goals try exact hno_s_other _ (fun h => by have := congrArg (pos a1) h; omega) (by omega) hadj
      all_goals try exact hno_s_other _ (fun h => by have := congrArg (pos a1) h; omega) (by omega) hadj.symm
      all_goals try exact hno_y1_u2 hadj
      all_goals try exact hno_y1_u2 hadj.symm
      all_goals try exact hno_u1_u2 hadj
      all_goals try exact hno_u1_u2 hadj.symm
      all_goals try exact hnot hadj
      all_goals try exact hnot hadj.symm
    have hle := halpha I hInd
    omega
  -- Step 3: insert `y1` into the cycle edge `u1 — w1` (`cSucc u1 = w1`)
  have hcu1 : cSucc u1 = w1 := by
    apply pos_injective a1
    have := hsucc_lt u1 (by omega)
    omega
  exact false_of_insert_adj_cSucc hmax hy1C hy1_u1.symm (hcu1 ▸ hw1_y1.symm)

end ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
