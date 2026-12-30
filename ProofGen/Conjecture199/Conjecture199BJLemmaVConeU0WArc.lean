import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2AllRClose

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6`: Universal-Attachment `Arc` Obstructions (Module #198)

Upgrades Modules #123 (`cone_no_u0_adj_wj_of_len2`), #124 (`cone_no_w0_adj_uj_of_len2`),
and #127 (`cone_L2r2_forces_u2_w1_of_seg0`, `cone_L2r2_forces_u1_w2_of_segLast`) to
**arbitrary `Arc`s with ZERO `hsingle` assumption**!

1. **`cone_no_u0_arc_wj_of_len2`**:
   In ANY graph with universal `cyc i0` and ANY length-2 segment `(a, u_j, w_j, b)`
   avoiding `i0` (`1 < pos i0 a < pos i0 b < L`, `fdist a b = 3`):
   **`IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cPred b)))`**!
2. **`cone_no_w0_arc_uj_of_len2`**:
   Exact mirror under `cyc' j := cyc (-j)`:
   **`IsEmpty (Arc G cyc H (cyc (cPred i0)) (cyc (cSucc a)))`**!
3. **`cone_L2r2_forces_u2_w1_arc_of_seg0`**:
   Zero-`hsingle` upgrade of #127 pairing Module #170 (`short_len_2r_add_2_cross_arc_multi`)
   with `cone_no_u0_arc_wj_of_len2` ⇒ **`Nonempty (Arc G cyc H (cyc u2) (cyc w1))`**!
4. **`cone_L2r2_forces_u1_w2_arc_of_segLast`**:
   Exact mirror ⇒ **`Nonempty (Arc G cyc H (cyc u1) (cyc w2))`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeU0WArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6`:** `IsEmpty (Arc (cSucc i0) → (cPred b))` (Module #198). -/
theorem cone_no_u0_arc_wj_of_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a b : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a)
    (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_u0 : 1 < pos i0 a) :
    IsEmpty (Arc G cyc H (cyc (cSucc i0)) (cyc (cPred b))) := by
  refine ⟨fun B => ?_⟩
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hpos_b_lt : pos i0 b < L := pos_lt i0 b
  have hpos_b_eq : pos i0 b = pos i0 a + 3 := by
    have hfd : fdist a b = pos i0 b - pos i0 a := fdist_eq_sub_of_pos_le i0 a b (le_of_lt hord)
    omega
  let u0 : Fin L := cSucc i0
  let uj : Fin L := cSucc a
  let wj : Fin L := cPred b
  have hpos_u0_eq : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hpred_pos : pos i0 (cPred i0) = L - 1 := BJCompLemma5.pos_cPred_self hL i0
  have ha_succ_ne : cSucc a ≠ i0 := by
    intro he
    have : a = cPred i0 := by rw [← cPred_cSucc a, he]
    have := congrArg (pos i0) this; omega
  have hpos_uj : pos i0 uj = pos i0 a + 1 := pos_cSucc_of_ne (base := i0) ha_succ_ne
  have hpos_wj : pos i0 wj = pos i0 b - 1 := pos_cPred_of_ne (base := i0) hb_ne.symm
  have huj_eq : cSucc uj = wj := by
    have huj_succ_ne : cSucc uj ≠ i0 := by
      intro he
      have : uj = cPred i0 := by rw [← cPred_cSucc uj, he]
      have := congrArg (pos i0) this; omega
    exact pos_injective i0 (by rw [pos_cSucc_of_ne (base := i0) huj_succ_ne]; omega)
  have hab_ne : a ≠ b := fun he => by subst he; omega
  obtain ⟨hp_ab, hmid_ab⟩ := exists_HPath hcyc hconn hdisj ha_att hb_att hab_ne
  let s1 : G.Walk (cyc u0) (cyc a) := cycSegWalk hmax.1 u0 a
  let s2 : G.Walk (cyc b) (cyc i0) := cycSegWalk hmax.1 b i0
  have h0_uj : G.Adj (cyc i0) (cyc uj) := huniv uj (fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega)
  have huj_wj : G.Adj (cyc uj) (cyc wj) := by rw [← huj_eq]; exact hmax.1.2.2 uj
  let mid : G.Walk (cyc u0) (cyc i0) :=
    B.p.append (Walk.cons huj_wj.symm (Walk.cons h0_uj.symm Walk.nil))
  let P : G.Walk (cyc a) (cyc b) := (s1.reverse.append mid).append s2.reverse
  have hs1_len : s1.length = pos i0 a - 1 := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 u0 a (by omega), hpos_u0_eq]
  have hs2_len : s2.length = L - pos i0 b := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 b i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i0 u0 = pos i0 wj := congrArg (pos i0) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P, mid]
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil]
    omega
  have hQ_len : 2 ≤ hp_ab.p.length := by
    obtain ⟨z, hz, hza, hzb, _⟩ := hmid_ab
    have hsub : ({cyc a, cyc b, z} : Finset V) ⊆ hp_ab.p.support.toFinset := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact Walk.start_mem_support _
      · exact Walk.end_mem_support _
      · exact hz
    have hcard3 : ({cyc a, cyc b, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hab_ne, hza.symm]),
          Finset.card_insert_of_notMem (by simp [hzb.symm]), Finset.card_singleton]
    have hle : 3 ≤ hp_ab.p.support.length :=
      calc 3 = ({cyc a, cyc b, z} : Finset V).card := hcard3.symm
        _ ≤ hp_ab.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp_ab.p.support.length := List.toFinset_card_le _
    have := hp_ab.p.length_support; omega
  have hpos_iter : ∀ (x : Fin L) (s : ℕ), pos i0 x + s < L → pos i0 (next^[s] x) = pos i0 x + s := by
    intro x s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hlt; rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne_i0 : next (next^[s] x) ≠ i0 := by
        intro he
        have : next^[s] x = cPred i0 := by
          have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i0) this; omega
      rw [show next (next^[s] x) = cSucc (next^[s] x) from (cSucc_eq_next _).symm,
          pos_cSucc_of_ne (base := i0) hne_i0, hprev]; omega
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ 1 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 a := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hfd := fdist_eq_sub_of_pos_le i0 u0 a (by omega : pos i0 u0 ≤ pos i0 a)
    have hs_le : s ≤ pos i0 a - 1 := by have := List.mem_range.mp hs_lt; omega
    have hpk := hpos_iter u0 s (by omega)
    exact ⟨next^[s] u0, rfl, by omega, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ pos i0 b ≤ pos i0 k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist b i0 = L - pos i0 b := by
      have := fdist_eq_wrap_of_pos_gt i0 b i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hs_le : s ≤ L - pos i0 b := by have := List.mem_range.mp hs_lt; omega
    by_cases htop : s = L - pos i0 b
    · subst htop; exact ⟨next^[L - pos i0 b] b, rfl, Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter b s (by omega)
      exact ⟨next^[s] b, rfl, Or.inr (by omega)⟩
  have hmid_nd : mid.support.Nodup := by
    dsimp only [mid]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro he
        have hp : pos i0 uj = pos i0 i0 := congrArg (pos i0) (hcyc he)
        rw [pos_self] at hp; omega, List.nodup_singleton _⟩
    · intro z hz1 w hz2 hzw; subst hzw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hz1 ⟨uj, rfl⟩ with he | he
        · have hp : pos i0 uj = pos i0 u0 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 uj = pos i0 wj := congrArg (pos i0) (hcyc he); omega
      · rcases arc_mem_support_Cmem_eq B hz1 ⟨i0, rfl⟩ with he | he
        · have hp : pos i0 i0 = pos i0 u0 := congrArg (pos i0) (hcyc he); rw [pos_self] at hp; omega
        · have hp : pos i0 i0 = pos i0 wj := congrArg (pos i0) (hcyc he); rw [pos_self] at hp; omega
  have hsm_nd : (s1.reverse.append mid).support.Nodup := by
    rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hmax.1 u0 a).reverse.support_nodup, hmid_nd.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨k, rfl, hk⟩ := hs1_sup z hz1
    have hmem : cyc k ∈ mid.support := List.mem_of_mem_tail hz2
    dsimp only [mid] at hmem
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil] at hmem
    rcases List.mem_append.mp hmem with hB | hT
    · rcases arc_mem_support_Cmem_eq B hB ⟨k, rfl⟩ with he | he
      · have hku : k = u0 := hcyc he; subst hku
        exact start_not_mem_tail (Walk.IsPath.mk' hmid_nd) hz2
      · have hp : pos i0 k = pos i0 wj := congrArg (pos i0) (hcyc he); omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with he | he
      · have hp : pos i0 k = pos i0 uj := congrArg (pos i0) (hcyc he); omega
      · have hp : pos i0 k = pos i0 i0 := congrArg (pos i0) (hcyc he); rw [pos_self] at hp; omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]
    rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨hsm_nd, (cycSegWalk_isPath hmax.1 b i0).reverse.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse] at hz2
    have hmem2 : z ∈ s2.support := by
      have : z ∈ s2.support.reverse := List.mem_of_mem_tail hz2
      rwa [List.mem_reverse] at this
    obtain ⟨k2, rfl, hk2⟩ := hs2_sup z hmem2
    rw [Walk.support_append] at hz1
    rcases List.mem_append.mp hz1 with h1 | hM
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨k1, he, hk1⟩ := hs1_sup _ h1
      have hk := hcyc he; subst hk
      rcases hk2 with rfl | hge
      · rw [pos_self] at hk1; omega
      · omega
    · have hmemM : cyc k2 ∈ mid.support := List.mem_of_mem_tail hM
      dsimp only [mid] at hmemM
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil] at hmemM
      rcases List.mem_append.mp hmemM with hB | hT
      · rcases arc_mem_support_Cmem_eq B hB ⟨k2, rfl⟩ with he | he
        · have hp : pos i0 k2 = pos i0 u0 := congrArg (pos i0) (hcyc he)
          rcases hk2 with rfl | hge
          · rw [pos_self] at hp; omega
          · omega
        · have hp : pos i0 k2 = pos i0 wj := congrArg (pos i0) (hcyc he)
          rcases hk2 with rfl | hge
          · rw [pos_self] at hp; omega
          · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with he | he
        · have hp : pos i0 k2 = pos i0 uj := congrArg (pos i0) (hcyc he)
          rcases hk2 with rfl | hge
          · rw [pos_self] at hp; omega
          · omega
        · have hki : k2 = i0 := hcyc he
          subst hki
          have hs2_p : s2.reverse.IsPath := (cycSegWalk_isPath hmax.1 b k2).reverse
          exact start_not_mem_tail hs2_p (by simpa [Walk.support_reverse] using hz2)
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with hsm | h2
    · rw [Walk.support_append] at hsm
      rcases List.mem_append.mp hsm with h1 | hM
      · rw [Walk.support_reverse, List.mem_reverse] at h1
        obtain ⟨k, rfl, _⟩ := hs1_sup z h1; exact hdisj _ hzH k rfl
      · have hmemM : z ∈ mid.support := List.mem_of_mem_tail hM
        dsimp only [mid] at hmemM
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil] at hmemM
        rcases List.mem_append.mp hmemM with hB | hT
        · by_cases hzu : z = cyc u0
          · exact hdisj _ (hzu ▸ hzH) u0 rfl
          · by_cases hzw : z = cyc wj
            · exact hdisj _ (hzw ▸ hzH) wj rfl
            · exact (B.interior z hB hzu hzw).2 hzH
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl
          · exact hdisj _ hzH uj rfl
          · exact hdisj _ hzH i0 rfl
    · have hm : z ∈ s2.support := by
        have : z ∈ s2.reverse.support := List.mem_of_mem_tail h2
        rwa [Walk.support_reverse, List.mem_reverse] at this
      obtain ⟨k, rfl, _⟩ := hs2_sup z hm; exact hdisj _ hzH k rfl
  have hdisj_PQ : P.support.tail.Disjoint hp_ab.p.support.dropLast := by
    intro z hzP hzQ
    have hnea : z ≠ cyc a := fun he => by subst he; exact start_not_mem_tail hP_path hzP
    have hneb : z ≠ cyc b := fun he => by
      subst he
      have hnd := hp_ab.isPath.support_nodup
      have hlast : hp_ab.p.support.dropLast ++ [cyc b] = hp_ab.p.support := by simp
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    exact hP_not_H z (List.mem_of_mem_tail hzP)
      (hp_ab.interior_H z (List.mem_of_mem_dropLast hzQ) hnea hneb)
  exact false_of_two_paths hmax hP_path hp_ab.isPath hdisj_PQ (by omega) (by omega) (by omega)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6` mirror:** `IsEmpty (Arc (cPred i0) → (cSucc a))` (Module #198). -/
theorem cone_no_w0_arc_uj_of_len2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a b : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a)
    (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_w0 : pos i0 b < L - 1) :
    IsEmpty (Arc G cyc H (cyc (cPred i0)) (cyc (cSucc a))) := by
  let cyc' : Fin L → V := fun j => cyc (-j)
  have hneg_cSucc : ∀ x : Fin L, cSucc (-x) = -cPred x := by
    intro x; apply Fin.ext; have hL : 3 ≤ L := hmax.1.1
    simp only [cSucc, cPred, Fin.val_neg']
    by_cases hx0 : x.val = 0
    · simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      rw [show L - (L - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < L)]
    · by_cases hx1 : x.val = 1
      · simp only [hx1, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          show 1 + L - 1 = L by omega, Nat.mod_self, Nat.sub_zero]
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
            Nat.mod_eq_of_lt (by omega : L - x.val + 1 < L),
            show x.val + L - 1 = (x.val - 1) + L by omega,
            Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < L),
            Nat.mod_eq_of_lt (by omega : L - (x.val - 1) < L)]; omega
  have hneg_cPred : ∀ x : Fin L, cPred (-x) = -cSucc x := by
    intro x; have := congrArg Neg.neg (hneg_cSucc (-x))
    simpa [neg_neg] using this.symm
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun j => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc j) = -j := by rw [hneg_cSucc, cPred_cSucc]
    exact (hc ▸ hmax.1.2.2 (-cSucc j)).symm
  have hdisj' : ∀ x ∈ H, ∀ j : Fin L, x ≠ cyc' j := fun x hx j => hdisj x hx (-j)
  have huniv' : ∀ j : Fin L, j ≠ -i0 → G.Adj (cyc' (-i0)) (cyc' j) := fun j hj => by
    change G.Adj (cyc (-(-i0))) (cyc (-j)); rw [neg_neg]
    exact huniv (-j) (fun he => hj (by simpa using congrArg Neg.neg he))
  have ha_att' : AttIdx G cyc' H (-b) := by
    obtain ⟨x, hx, ha⟩ := hb_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using ha⟩
  have hb_att' : AttIdx G cyc' H (-a) := by
    obtain ⟨x, hx, ha⟩ := ha_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using ha⟩
  have hpos_neg : ∀ x y : Fin L, pos (-x) (-y) = fdist y x := by
    intro x y; have hL : 3 ≤ L := hmax.1.1
    rw [pos, fdist, fdist, Fin.val_neg', Fin.val_neg']
    by_cases hx0 : x.val = 0
    · by_cases hy0 : y.val = 0
      · simp [hx0, hy0]
      · simp only [hx0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega
    · by_cases hy0 : y.val = 0
      · simp only [hy0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L - x.val < L)]; split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
            Nat.mod_eq_of_lt (by omega : L - y.val < L)]; split_ifs <;> omega
  have hfb : fdist b i0 = L - pos i0 b := by
    have := fdist_eq_wrap_of_pos_gt i0 b i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hfa : fdist a i0 = L - pos i0 a := by
    have := fdist_eq_wrap_of_pos_gt i0 a i0 (by
      rw [pos_self]; by_contra h0; exact ha_ne (pos_injective i0 (by rw [pos_self]; omega)))
    rw [pos_self] at this; omega
  have hfd_ab : fdist a b = pos i0 b - pos i0 a := fdist_eq_sub_of_pos_le i0 a b (le_of_lt hord)
  have hf3' : fdist (-b) (-a) = 3 := by
    change pos (-b) (-a) = 3; rw [hpos_neg]; exact hf3
  have hord' : pos (-i0) (-b) < pos (-i0) (-a) := by
    rw [hpos_neg, hpos_neg]; omega
  have hpos_u0' : 1 < pos (-i0) (-b) := by
    rw [hpos_neg]; omega
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨j, hj⟩ => ⟨-j, by simpa [cyc'] using hj⟩⟩
  refine ⟨fun B => ?_⟩
  let B' : Arc G cyc' H (cyc' (cSucc (-i0))) (cyc' (cPred (-a))) :=
    { p := B.p.copy (by simp [cyc', hneg_cSucc, neg_neg]) (by simp [cyc', hneg_cPred, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.interior z hz (by simpa [cyc', hneg_cSucc, neg_neg] using h1)
                                  (by simpa [cyc', hneg_cPred, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  exact (cone_no_u0_arc_wj_of_len2 hmax' hconn hdisj' huniv' ha_att' hb_att'
    (fun h => hb_ne (neg_injective h)) (fun h => ha_ne (neg_injective h))
    hf3' hord' hpos_u0').false B'

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (seg 0):** forces `Nonempty (Arc u2 → w1)` (Module #198). -/
theorem cone_L2r2_forces_u2_w1_arc_of_seg0 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 a b u2 w1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a) (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_u0 : 1 < pos i0 a)
    (hu1 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ cPred b) :
    Nonempty (Arc G cyc H (cyc u2) (cyc w1)) := by
  have hcross := short_len_2r_add_2_cross_arc_multi hmax hconn hdisj hHno hHne hr2 hshort hL2r2
    htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hno := cone_no_u0_arc_wj_of_len2 hmax hconn hdisj huniv ha_att hb_att ha_ne hb_ne
    hf3 hord hpos_u0
  exact hcross.resolve_left (fun ⟨B⟩ => hno.false B)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (seg last):** forces `Nonempty (Arc u1 → w2)` (Module #198). -/
theorem cone_L2r2_forces_u1_w2_arc_of_segLast {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr2 : 2 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 a b u2 w1 : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a) (hb_att : AttIdx G cyc H b)
    (ha_ne : a ≠ i0) (hb_ne : b ≠ i0)
    (hf3 : fdist a b = 3)
    (hord : pos i0 a < pos i0 b)
    (hpos_w0 : pos i0 b < L - 1)
    (hu1 : cSucc a ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : u2 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a ≠ u2)
    (hw1 : w1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : w1 ≠ cPred i0) :
    Nonempty (Arc G cyc H (cyc u2) (cyc w1)) := by
  have hcross := short_len_2r_add_2_cross_arc_multi hmax hconn hdisj hHno hHne hr2 hshort hL2r2
    htough hu1 hu2 hu_ne hw1 hw2 hw_ne
  have hno := cone_no_w0_arc_uj_of_len2 hmax hconn hdisj huniv ha_att hb_att ha_ne hb_ne
    hf3 hord hpos_w0
  exact hcross.resolve_left (fun ⟨B⟩ => hno.false B.symm)

end ProofGen.Conjecture199.BJLemmaVConeU0WArc
