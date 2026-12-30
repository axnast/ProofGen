import ProofGen.Conjecture199.Conjecture199BJCompLemma7ABase

/-!
# WOWII Conjecture 199 — Bigalke–Jung Lemma 7, `v_1 = cyc a` Generalized (Module #205)

Drops the **`b = i`** restriction from Module #194 (`lemma7_a_adj_cycle_kill`) to
**`pos a b ≤ pos a i`** (covering ALL segments `(i, jn)` at or after `b`!), for
**ALL `L`**, **ALL `r ≥ 3`**, **ALL `fdist a b ≥ 4`**, **ALL `fdist i jn ≥ 4`**:

  `b — C[b, y0] — u_1 — w_1 — C[w_1, x] — a — C[a, u_l] (rev) — w_i — C[w_i, l] — HPath(l, b)`

Vertex count on `C` = **`L`** (since `C[b, y0]` automatically spans `C[b, i]`
and `C[i, y0]`), plus `≥ 1` interior vertex in `H` from `HPath(b, l)` ⇒ **`≥ L + 1 > L`**.

1. **`lemma7_a_adj_cycle_kill_gen`**: edge form with `pos a b ≤ pos a i`.
2. **`lemma7_a_adj_cycle_kill_arc`**: arbitrary `Arc` form for `B0, B1, B, harc6`
   (pairwise interior-disjoint, zero `hsingle`, with `pos a b ≤ pos a i`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma7ABGen

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

private lemma arc_length_ge_one {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : V}
    (huv : u ≠ v) (B : Arc G cyc H u v) :
    1 ≤ B.p.length := by
  by_contra hlt
  exact huv (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0))

/-- **Generalized `v_1 = cyc a` spanning-cycle contradiction (Module #205):**
Drops `b = i` from Module #194 to **`pos a b ≤ pos a i`** with arbitrary
pairwise-interior-disjoint `Arc`s `B0, B1, B, harc6` (zero `hsingle`). -/
theorem lemma7_a_adj_cycle_kill_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn l x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos a b ≤ pos a i)
    (hia : i ≠ a) (hja : jn ≠ a) (hla : l ≠ a)
    (hpos_il : pos a i < pos a l)
    (hx2 : pos a x = 2)
    (hfdist4 : 4 ≤ fdist a b)
    (hy0_eq : cSucc y0 = cPred jn)
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (B1 : Arc G cyc H (cyc (cSucc a)) (cyc y0))
    (harc6 : Arc G cyc H (cyc (cPred jn)) (cyc (cSucc l)))
    (B : Arc G cyc H (cyc x) (cyc a))
    (hdisj_10 : ∀ z ∈ B1.p.support.tail, z ∈ B0.p.support.tail → z = cyc (cSucc a))
    (hdisj_1B : ∀ z ∈ B1.p.support, z ∈ B.p.support → False)
    (hdisj_16 : ∀ z ∈ B1.p.support, z ∈ harc6.p.support → False)
    (hdisj_0B : ∀ z ∈ B0.p.support, z ∈ B.p.support → False)
    (hdisj_06 : ∀ z ∈ B0.p.support, z ∈ harc6.p.support → False)
    (hdisj_B6 : ∀ z ∈ B.p.support, z ∈ harc6.p.support → z = cyc a ∧ cSucc l = a) :
    False := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hpos_b : pos a b < L := fdist_lt a b
  have hpos_i : pos a i < L := fdist_lt a i
  have hpos_l : pos a l < L := fdist_lt a l
  have hge_b : 4 ≤ pos a b := hfdist4
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hp_jn_lt : pos a jn < L := fdist_lt a jn
  have hge_ijn : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hsum_ijn : pos a i + fdist i jn < L := by
    by_contra hge; push Not at hge
    have hle : fdist i jn ≤ fdist i a := hnexti.min hnext.att_a (Ne.symm hia)
    have hia_sum : pos a i + fdist i a = L := fdist_add_fdist_eq (Ne.symm hia)
    have heq : fdist i jn = fdist i a := by omega
    have hjna : jn = a := by
      have h1 : (ProofGen.Conjecture199.next^[fdist i jn]) i = jn := next_iter_fdist i jn
      have h2 : (ProofGen.Conjecture199.next^[fdist i a]) i = a := next_iter_fdist i a
      rw [heq] at h1; exact h1.symm.trans h2
    exact hja hjna
  have hpos_jn : pos a jn = pos a i + fdist i jn := by
    have hiter : (ProofGen.Conjecture199.next^[pos a i + fdist i jn]) a = jn := by
      rw [Nat.add_comm (pos a i) (fdist i jn), Function.iterate_add_apply]
      change (ProofGen.Conjecture199.next^[fdist i jn]) ((ProofGen.Conjecture199.next^[fdist a i]) a) = jn
      rw [next_iter_fdist a i, next_iter_fdist i jn]
    have h2 : (ProofGen.Conjecture199.next^[pos a jn]) a = jn := next_iter_fdist a jn
    exact ((next_iter_eq_iff (i := a) hsum_ijn hp_jn_lt).mp (hiter.trans h2.symm)).symm
  have hpos_wi : pos a (cPred jn) = pos a jn - 1 := pos_cPred_of_ne (base := a) (a := jn) hja.symm
  have hpos_y0 : pos a y0 = pos a jn - 2 := by
    have hne : cSucc y0 ≠ a := by
      rw [hy0_eq]
      intro h; have := congrArg (pos a) h
      rw [pos_self, hpos_wi] at this; omega
    have := pos_cSucc_of_ne (base := a) (a := y0) hne
    rw [hy0_eq, hpos_wi] at this
    change pos a y0 = pos a jn - 2; omega
  have hpos_jn_le_l : pos a jn ≤ pos a l := by
    have hil_ne' : l ≠ i := fun h => by rw [h] at hpos_il; omega
    have hle : fdist i jn ≤ fdist i l := hnexti.min hl_att hil_ne'
    have hfd_eq : fdist i l = pos a l - pos a i := fdist_eq_sub_of_pos_le a i l (by omega)
    omega
  have hbl_ne : b ≠ l := fun h => by rw [h] at hbi; omega
  obtain ⟨hp_bl, hmid_bl⟩ := exists_HPath hcyc hconn hdisj hnext.att_b hl_att hbl_ne
  let s1 : G.Walk (cyc b) (cyc y0) := cycSegWalk hc b y0
  let s2 : G.Walk (cyc (cPred b)) (cyc x) := (cycSegWalk hc x (cPred b)).reverse
  let s3 : G.Walk (cyc a) (cyc (cSucc l)) := (cycSegWalk hc (cSucc l) a).reverse
  let s4 : G.Walk (cyc (cPred jn)) (cyc l) := cycSegWalk hc (cPred jn) l
  let P : G.Walk (cyc b) (cyc l) :=
    s1.append (B1.symm.p.append (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4))))))
  have hfd_by0 : fdist b y0 = pos a y0 - pos a b :=
    fdist_eq_sub_of_pos_le a b y0 (by omega)
  have hfd_xw1 : fdist x (cPred b) = pos a (cPred b) - pos a x :=
    fdist_eq_sub_of_pos_le a x (cPred b) (by omega)
  have hfd_ula : fdist (cSucc l) a = L - pos a l - 1 := by
    by_cases hcl_eq : cSucc l = a
    · rw [hcl_eq, fdist_eq_zero_iff.mpr rfl]
      have hl_eq : l = cPred a := by have := congrArg cPred hcl_eq; simpa [cPred_cSucc] using this
      have hp_l_eq : pos a l = L - 1 := by rw [hl_eq]; exact BJCompLemma5.pos_cPred_self hL a
      omega
    · have hpos_ul : pos a (cSucc l) = pos a l + 1 := pos_cSucc_of_ne hcl_eq
      have hsum := fdist_add_fdist_eq (i := a) (j := cSucc l) (by
        intro h; rw [← h, pos_self] at hpos_ul; omega)
      change fdist (cSucc l) a = L - pos a l - 1
      change fdist a (cSucc l) = pos a l + 1 at hpos_ul
      omega
  have hfd_wil : fdist (cPred jn) l = pos a l - pos a jn + 1 := by
    have := fdist_eq_sub_of_pos_le a (cPred jn) l (by omega)
    omega
  have hB0_len : 1 ≤ B0.p.length := arc_length_ge_one (hcyc.ne (fun h => by
    have := congrArg (pos a) h; omega)) B0
  have hB1_len : 1 ≤ B1.p.length := arc_length_ge_one (hcyc.ne (fun h => by
    have := congrArg (pos a) h; omega)) B1
  have hB_len : 1 ≤ B.p.length := arc_length_ge_one (hcyc.ne (fun h => by
    have := congrArg (pos a) h; rw [pos_self] at this; omega)) B
  have h6_len : 1 ≤ harc6.p.length := arc_length_ge_one (hcyc.ne (fun h => by
    have := congrArg (pos a) h
    by_cases hcl : cSucc l = a
    · rw [hcl, pos_self] at this; omega
    · rw [pos_cSucc_of_ne hcl] at this; omega)) harc6
  have hPlen : L - 1 ≤ P.length := by
    dsimp only [P, s1, s2, s3, s4]
    simp only [Walk.length_append, Walk.length_reverse, cycSegWalk_length, Arc.symm]
    omega
  have hQlen : 2 ≤ hp_bl.p.length := by
    obtain ⟨z, hz, hzb, hzl, _⟩ := hmid_bl
    have hsub : ({cyc b, cyc l, z} : Finset V) ⊆ hp_bl.p.support.toFinset := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact Walk.start_mem_support _
      · exact Walk.end_mem_support _
      · exact hz
    have hcard3 : ({cyc b, cyc l, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hbl_ne, hzb.symm]),
          Finset.card_insert_of_notMem (by simp [hzl.symm]), Finset.card_singleton]
    have hle : 3 ≤ hp_bl.p.support.length :=
      calc 3 = ({cyc b, cyc l, z} : Finset V).card := hcard3.symm
        _ ≤ hp_bl.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp_bl.p.support.length := List.toFinset_card_le _
    have := hp_bl.p.length_support; omega
  -- Helper: position bounds on each cycle segment
  have hP_pos_mem : ∀ {s t : Fin L} {z : V},
      z ∈ (cycSegWalk hc s t).support →
      ∃ j : ℕ, j < fdist s t + 1 ∧ z = cyc ((ProofGen.Conjecture199.next^[j]) s) := by
    intro s t z hz
    rw [cycSegWalk_support] at hz
    obtain ⟨j, hj, hzj⟩ := List.mem_map.mp hz
    exact ⟨j, List.mem_range.mp hj, hzj.symm⟩
  have hpos_seg : ∀ {s t : Fin L} {z : V}, pos a s ≤ pos a t →
      z ∈ (cycSegWalk hc s t).support →
      ∃ k : Fin L, z = cyc k ∧ pos a s ≤ pos a k ∧ pos a k ≤ pos a t := by
    intro s t z hle hz
    obtain ⟨j, hj, hzj⟩ := hP_pos_mem hz
    have hfd : fdist s t = pos a t - pos a s := fdist_eq_sub_of_pos_le a s t hle
    have hiter : (ProofGen.Conjecture199.next^[pos a s + j]) a =
        (ProofGen.Conjecture199.next^[j]) s := by
      rw [Nat.add_comm (pos a s) j, Function.iterate_add_apply]
      change (ProofGen.Conjecture199.next^[j]) ((ProofGen.Conjecture199.next^[fdist a s]) a) = _
      rw [next_iter_fdist a s]
    have hlt : pos a s + j < L := by have := pos_lt a t; omega
    have hpk : pos a ((ProofGen.Conjecture199.next^[j]) s) = pos a s + j :=
      ((next_iter_eq_iff (i := a) hlt (pos_lt a _)).mp (hiter.trans (next_iter_fdist a _).symm)).symm
    exact ⟨_, hzj, by omega, by omega⟩
  have hpos_s3 : ∀ {z : V}, z ∈ (cycSegWalk hc (cSucc l) a).support →
      ∃ k : Fin L, z = cyc k ∧ (k = a ∨ pos a l + 1 ≤ pos a k) := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := hP_pos_mem hz
    by_cases hcl_eq : cSucc l = a
    · have hfd0 : fdist (cSucc l) a = 0 := hcl_eq ▸ fdist_eq_zero_iff.mpr rfl
      have hj0 : j = 0 := by omega
      subst hj0; exact ⟨a, by simpa [hcl_eq] using hzj, Or.inl rfl⟩
    · have hpos_ul : pos a (cSucc l) = pos a l + 1 := pos_cSucc_of_ne hcl_eq
      have hfd_eq : fdist (cSucc l) a = L - pos a l - 1 := hfd_ula
      by_cases htop : j = L - pos a l - 1
      · subst htop
        have hiter : (ProofGen.Conjecture199.next^[L - pos a l - 1]) (cSucc l) = a := by
          rw [← hfd_eq]; exact next_iter_fdist (cSucc l) a
        exact ⟨a, by simpa [hiter] using hzj, Or.inl rfl⟩
      · have hiter : (ProofGen.Conjecture199.next^[pos a (cSucc l) + j]) a =
            (ProofGen.Conjecture199.next^[j]) (cSucc l) := by
          rw [Nat.add_comm (pos a (cSucc l)) j, Function.iterate_add_apply]
          change (ProofGen.Conjecture199.next^[j]) ((ProofGen.Conjecture199.next^[fdist a (cSucc l)]) a) = _
          rw [next_iter_fdist a (cSucc l)]
        have hlt : pos a (cSucc l) + j < L := by omega
        have hpk : pos a ((ProofGen.Conjecture199.next^[j]) (cSucc l)) = pos a (cSucc l) + j :=
          ((next_iter_eq_iff (i := a) hlt (pos_lt a _)).mp
            (hiter.trans (next_iter_fdist a _).symm)).symm
        exact ⟨_, hzj, Or.inr (by omega)⟩
  -- Build `P.IsPath` bottom-up using `isPath_append_of_tail_disjoint`
  have hs1_p : s1.IsPath := cycSegWalk_isPath hc b y0
  have hs2_p : s2.IsPath := (cycSegWalk_isPath hc x (cPred b)).reverse
  have hs3_p : s3.IsPath := (cycSegWalk_isPath hc (cSucc l) a).reverse
  have hs4_p : s4.IsPath := cycSegWalk_isPath hc (cPred jn) l
  have hnot_s4 : ∀ z ∈ s4.support, ∃ k : Fin L, z = cyc k ∧ pos a (cPred jn) ≤ pos a k ∧ pos a k ≤ pos a l :=
    fun _ hz => hpos_seg (by omega) hz
  have hnot_s3 : ∀ z ∈ s3.support, ∃ k : Fin L, z = cyc k ∧ (k = a ∨ pos a l + 1 ≤ pos a k) :=
    fun _ hz => hpos_s3 (by simpa [s3, Walk.support_reverse] using hz)
  have hnot_s2 : ∀ z ∈ s2.support, ∃ k : Fin L, z = cyc k ∧ 2 ≤ pos a k ∧ pos a k ≤ pos a b - 1 :=
    fun _ hz => by
      have := hpos_seg (by omega : pos a x ≤ pos a (cPred b)) (by simpa [s2, Walk.support_reverse] using hz)
      obtain ⟨k, hk, h1, h2⟩ := this; exact ⟨k, hk, by omega, by omega⟩
  have hnot_s1 : ∀ z ∈ s1.support, ∃ k : Fin L, z = cyc k ∧ pos a b ≤ pos a k ∧ pos a k ≤ pos a y0 :=
    fun _ hz => hpos_seg (by omega) hz
  -- `p64 := harc6.symm.p.append s4`
  have hp64 : (harc6.symm.p.append s4).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨harc6.symm.isPath.support_nodup, hs4_p.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hk1, hk2⟩ := hnot_s4 z (List.mem_of_mem_tail hz2)
    have h6m : cyc k ∈ harc6.p.support := by simpa [Arc.symm, Walk.support_reverse] using hz1
    rcases arc_mem_support_Cmem_eq harc6 h6m ⟨k, rfl⟩ with he | he
    · have hkeq : k = cPred jn := hcyc he; subst hkeq
      exact start_not_mem_tail hs4_p hz2
    · have hkeq : k = cSucc l := hcyc he; subst hkeq
      by_cases hcl : cSucc l = a
      · rw [hcl, pos_self] at hk1; omega
      · have := pos_cSucc_of_ne hcl; omega
  -- `p364 := s3.append p64`
  have hp364 : (s3.append (harc6.symm.p.append s4)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨hs3_p.support_nodup, hp64.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hk3⟩ := hnot_s3 z hz1
    have hm : cyc k ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with h6 | h4
    · have h6m : cyc k ∈ harc6.p.support := by simpa [Arc.symm, Walk.support_reverse] using h6
      rcases arc_mem_support_Cmem_eq harc6 h6m ⟨k, rfl⟩ with he | he
      · have hp : pos a k = pos a (cPred jn) := congrArg (pos a) (hcyc he)
        rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
      · have hkeq : k = cSucc l := hcyc he; subst hkeq
        exact start_not_mem_tail hp64 hz2
    · obtain ⟨k', hk', h1, h2⟩ := hnot_s4 (cyc k) (List.mem_of_mem_tail h4)
      have hkeq : k' = k := hcyc hk'.symm; subst hkeq
      rcases hk3 with rfl | hge <;> [rw [pos_self] at h1; skip] <;> omega
  -- `pB364 := B.p.append p364`
  have hpB364 : (B.p.append (s3.append (harc6.symm.p.append s4))).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup, hp364.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    have hm : z ∈ (s3.append (harc6.symm.p.append s4)).support := List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with h3 | h64
    · obtain ⟨k, rfl, hk3⟩ := hnot_s3 z h3
      rcases arc_mem_support_Cmem_eq B hz1 ⟨k, rfl⟩ with he | he
      · have hp : pos a k = pos a x := congrArg (pos a) (hcyc he)
        rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
      · have hkeq : k = a := hcyc he; subst hkeq
        exact start_not_mem_tail hp364 hz2
    · have h64m : z ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail h64
      rw [Walk.support_append] at h64m
      rcases List.mem_append.mp h64m with h6 | h4
      · obtain ⟨hz_a, hcl_a⟩ := hdisj_B6 z hz1 (by simpa [Arc.symm, Walk.support_reverse] using h6)
        subst hz_a
        exact start_not_mem_tail hp364 hz2
      · obtain ⟨k, rfl, h1, h2⟩ := hnot_s4 z (List.mem_of_mem_tail h4)
        rcases arc_mem_support_Cmem_eq B hz1 ⟨k, rfl⟩ with he | he
        · have hp : pos a k = pos a x := congrArg (pos a) (hcyc he); omega
        · have hp : pos a k = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
  -- `p2B := s2.append pB364`
  have hp2B : (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨hs2_p.support_nodup, hpB364.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hk1, hk2⟩ := hnot_s2 z hz1
    have hm : cyc k ∈ (B.p.append (s3.append (harc6.symm.p.append s4))).support := List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with hB | h364
    · rcases arc_mem_support_Cmem_eq B hB ⟨k, rfl⟩ with he | he
      · have hkeq : k = x := hcyc he; subst hkeq
        exact start_not_mem_tail hpB364 hz2
      · have hp : pos a k = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
    · have h364m : cyc k ∈ (s3.append (harc6.symm.p.append s4)).support := List.mem_of_mem_tail h364
      rw [Walk.support_append] at h364m
      rcases List.mem_append.mp h364m with h3 | h64
      · obtain ⟨k', hk', hk3⟩ := hnot_s3 (cyc k) h3
        have hkeq : k' = k := hcyc hk'.symm; subst hkeq
        rcases hk3 with rfl | hge <;> [rw [pos_self] at hk1; skip] <;> omega
      · have h64m : cyc k ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail h64
        rw [Walk.support_append] at h64m
        rcases List.mem_append.mp h64m with h6 | h4
        · rcases arc_mem_support_Cmem_eq harc6 (by simpa [Arc.symm, Walk.support_reverse] using h6) ⟨k, rfl⟩ with he | he
          · have hp : pos a k = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
          · have hp : pos a k = pos a (cSucc l) := congrArg (pos a) (hcyc he)
            by_cases hcl : cSucc l = a
            · rw [hcl, pos_self] at hp; omega
            · rw [pos_cSucc_of_ne hcl] at hp; omega
        · obtain ⟨k', hk', h1, _⟩ := hnot_s4 (cyc k) (List.mem_of_mem_tail h4)
          have hkeq : k' = k := hcyc hk'.symm; subst hkeq; omega
  -- `p02 := B0.p.append p2B`
  have hp02 : (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4))))).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨B0.isPath.support_nodup, hp2B.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    have hm : z ∈ (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))).support := List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with h2 | hB364
    · obtain ⟨k, rfl, hk1, hk2⟩ := hnot_s2 z h2
      rcases arc_mem_support_Cmem_eq B0 hz1 ⟨k, rfl⟩ with he | he
      · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
      · have hkeq : k = cPred b := hcyc he; subst hkeq
        exact start_not_mem_tail hp2B hz2
    · have hB364m : z ∈ (B.p.append (s3.append (harc6.symm.p.append s4))).support := List.mem_of_mem_tail hB364
      rw [Walk.support_append] at hB364m
      rcases List.mem_append.mp hB364m with hB | h364
      · exact hdisj_0B z hz1 hB
      · have h364m : z ∈ (s3.append (harc6.symm.p.append s4)).support := List.mem_of_mem_tail h364
        rw [Walk.support_append] at h364m
        rcases List.mem_append.mp h364m with h3 | h64
        · obtain ⟨k, rfl, hk3⟩ := hnot_s3 z h3
          rcases arc_mem_support_Cmem_eq B0 hz1 ⟨k, rfl⟩ with he | he
          · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he)
            rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
          · have hp : pos a k = pos a (cPred b) := congrArg (pos a) (hcyc he)
            rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
        · have h64m : z ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail h64
          rw [Walk.support_append] at h64m
          rcases List.mem_append.mp h64m with h6 | h4
          · exact hdisj_06 z hz1 (by simpa [Arc.symm, Walk.support_reverse] using h6)
          · obtain ⟨k, rfl, h1, _⟩ := hnot_s4 z (List.mem_of_mem_tail h4)
            rcases arc_mem_support_Cmem_eq B0 hz1 ⟨k, rfl⟩ with he | he
            · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
            · have hp : pos a k = pos a (cPred b) := congrArg (pos a) (hcyc he); omega
  -- `p10 := B1.symm.p.append p02`
  have hp10 : (B1.symm.p.append (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))))).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨B1.symm.isPath.support_nodup, hp02.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    have h1m : z ∈ B1.p.support := by simpa [Arc.symm, Walk.support_reverse] using hz1
    have hm : z ∈ (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4))))).support := List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with h0 | h2B
    · by_cases hzu : z = cyc (cSucc a)
      · subst hzu; exact start_not_mem_tail hp02 hz2
      · exfalso
        have hmem_tail_of_ne : ∀ {u v : V} (p : G.Walk u v), z ∈ p.support → z ≠ u → z ∈ p.support.tail := by
          intro u v p hp hne
          cases p with
          | nil => exact absurd (List.mem_singleton.mp hp) hne
          | cons _ _ => rw [Walk.support_cons] at hp; exact (List.mem_cons.mp hp).resolve_left hne
        exact hzu (hdisj_10 z (hmem_tail_of_ne B1.p h1m hzu) (hmem_tail_of_ne B0.p h0 hzu))
    · have h2Bm : z ∈ (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))).support := List.mem_of_mem_tail h2B
      rw [Walk.support_append] at h2Bm
      rcases List.mem_append.mp h2Bm with h2 | hB364
      · obtain ⟨k, rfl, hk1, hk2⟩ := hnot_s2 z h2
        rcases arc_mem_support_Cmem_eq B1 h1m ⟨k, rfl⟩ with he | he
        · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
        · have hp : pos a k = pos a y0 := congrArg (pos a) (hcyc he); omega
      · have hB364m : z ∈ (B.p.append (s3.append (harc6.symm.p.append s4))).support := List.mem_of_mem_tail hB364
        rw [Walk.support_append] at hB364m
        rcases List.mem_append.mp hB364m with hB | h364
        · exact hdisj_1B z h1m hB
        · have h364m : z ∈ (s3.append (harc6.symm.p.append s4)).support := List.mem_of_mem_tail h364
          rw [Walk.support_append] at h364m
          rcases List.mem_append.mp h364m with h3 | h64
          · obtain ⟨k, rfl, hk3⟩ := hnot_s3 z h3
            rcases arc_mem_support_Cmem_eq B1 h1m ⟨k, rfl⟩ with he | he
            · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he)
              rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
            · have hp : pos a k = pos a y0 := congrArg (pos a) (hcyc he)
              rcases hk3 with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
          · have h64m : z ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail h64
            rw [Walk.support_append] at h64m
            rcases List.mem_append.mp h64m with h6 | h4
            · exact hdisj_16 z h1m (by simpa [Arc.symm, Walk.support_reverse] using h6)
            · obtain ⟨k, rfl, h1, _⟩ := hnot_s4 z (List.mem_of_mem_tail h4)
              rcases arc_mem_support_Cmem_eq B1 h1m ⟨k, rfl⟩ with he | he
              · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
              · have hp : pos a k = pos a y0 := congrArg (pos a) (hcyc he); omega
  -- Finally `P := s1.append p10`
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨hs1_p.support_nodup, hp10.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hk1, hk2⟩ := hnot_s1 z hz1
    have hm : cyc k ∈ (B1.symm.p.append (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))))).support :=
      List.mem_of_mem_tail hz2
    rw [Walk.support_append] at hm
    rcases List.mem_append.mp hm with h1 | h02
    · have h1m : cyc k ∈ B1.p.support := by simpa [Arc.symm, Walk.support_reverse] using h1
      rcases arc_mem_support_Cmem_eq B1 h1m ⟨k, rfl⟩ with he | he
      · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
      · have hkeq : k = y0 := hcyc he; subst hkeq
        exact start_not_mem_tail hp10 hz2
    · have h02m : cyc k ∈ (B0.p.append (s2.append (B.p.append (s3.append (harc6.symm.p.append s4))))).support :=
        List.mem_of_mem_tail h02
      rw [Walk.support_append] at h02m
      rcases List.mem_append.mp h02m with h0 | h2B
      · rcases arc_mem_support_Cmem_eq B0 h0 ⟨k, rfl⟩ with he | he
        · have hp : pos a k = pos a (cSucc a) := congrArg (pos a) (hcyc he); omega
        · have hp : pos a k = pos a (cPred b) := congrArg (pos a) (hcyc he); omega
      · have h2Bm : cyc k ∈ (s2.append (B.p.append (s3.append (harc6.symm.p.append s4)))).support :=
          List.mem_of_mem_tail h2B
        rw [Walk.support_append] at h2Bm
        rcases List.mem_append.mp h2Bm with h2 | hB364
        · obtain ⟨k', hk', _, h2'⟩ := hnot_s2 (cyc k) h2
          have hkeq : k' = k := hcyc hk'.symm; subst hkeq; omega
        · have hB364m : cyc k ∈ (B.p.append (s3.append (harc6.symm.p.append s4))).support :=
            List.mem_of_mem_tail hB364
          rw [Walk.support_append] at hB364m
          rcases List.mem_append.mp hB364m with hB | h364
          · rcases arc_mem_support_Cmem_eq B hB ⟨k, rfl⟩ with he | he
            · have hp : pos a k = pos a x := congrArg (pos a) (hcyc he); omega
            · have hp : pos a k = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
          · have h364m : cyc k ∈ (s3.append (harc6.symm.p.append s4)).support :=
              List.mem_of_mem_tail h364
            rw [Walk.support_append] at h364m
            rcases List.mem_append.mp h364m with h3 | h64
            · obtain ⟨k', hk', hk3⟩ := hnot_s3 (cyc k) h3
              have hkeq : k' = k := hcyc hk'.symm; subst hkeq
              rcases hk3 with rfl | hge <;> [rw [pos_self] at hk1; skip] <;> omega
            · have h64m : cyc k ∈ (harc6.symm.p.append s4).support := List.mem_of_mem_tail h64
              rw [Walk.support_append] at h64m
              rcases List.mem_append.mp h64m with h6 | h4
              · rcases arc_mem_support_Cmem_eq harc6 (by simpa [Arc.symm, Walk.support_reverse] using h6) ⟨k, rfl⟩ with he | he
                · have hp : pos a k = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
                · have hp : pos a k = pos a (cSucc l) := congrArg (pos a) (hcyc he)
                  by_cases hcl : cSucc l = a
                  · rw [hcl, pos_self] at hp; omega
                  · rw [pos_cSucc_of_ne hcl] at hp; omega
              · obtain ⟨k', hk', h1', _⟩ := hnot_s4 (cyc k) (List.mem_of_mem_tail h4)
                have hkeq : k' = k := hcyc hk'.symm; subst hkeq; omega
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    have hnot_arc : ∀ {u v : Fin L} (A' : Arc G cyc H (cyc u) (cyc v)), z ∈ A'.p.support → False :=
      fun {u v} A' hm => by
        by_cases h1 : z = cyc u
        · exact hdisj _ (h1 ▸ hzH) u rfl
        · by_cases h2 : z = cyc v
          · exact hdisj _ (h2 ▸ hzH) v rfl
          · exact (A'.interior z hm h1 h2).2 hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h10
    · obtain ⟨k, rfl, _⟩ := hnot_s1 z h1; exact hdisj _ hzH k rfl
    · have hm := List.mem_of_mem_tail h10; rw [Walk.support_append] at hm
      rcases List.mem_append.mp hm with h1' | h02
      · exact hnot_arc B1 (by simpa [Arc.symm, Walk.support_reverse] using h1')
      · have hm2 := List.mem_of_mem_tail h02; rw [Walk.support_append] at hm2
        rcases List.mem_append.mp hm2 with h0 | h2B
        · exact hnot_arc B0 h0
        · have hm3 := List.mem_of_mem_tail h2B; rw [Walk.support_append] at hm3
          rcases List.mem_append.mp hm3 with h2 | hB364
          · obtain ⟨k, rfl, _⟩ := hnot_s2 z h2; exact hdisj _ hzH k rfl
          · have hm4 := List.mem_of_mem_tail hB364; rw [Walk.support_append] at hm4
            rcases List.mem_append.mp hm4 with hB | h364
            · exact hnot_arc B hB
            · have hm5 := List.mem_of_mem_tail h364; rw [Walk.support_append] at hm5
              rcases List.mem_append.mp hm5 with h3 | h64
              · obtain ⟨k, rfl, _⟩ := hnot_s3 z h3; exact hdisj _ hzH k rfl
              · have hm6 := List.mem_of_mem_tail h64; rw [Walk.support_append] at hm6
                rcases List.mem_append.mp hm6 with h6 | h4
                · exact hnot_arc harc6 (by simpa [Arc.symm, Walk.support_reverse] using h6)
                · obtain ⟨k, rfl, _⟩ := hnot_s4 z (List.mem_of_mem_tail h4); exact hdisj _ hzH k rfl
  have hdisj_PQ : P.support.tail.Disjoint hp_bl.symm.p.support.tail := by
    intro z hzP hzQ
    have hQm : z ∈ hp_bl.p.support := by
      simpa [HPath.symm, Walk.support_reverse] using List.mem_of_mem_tail hzQ
    by_cases hzb : z = cyc b
    · subst z; exact start_not_mem_tail hP_path hzP
    · by_cases hzl : z = cyc l
      · subst z; exact start_not_mem_tail hp_bl.symm.isPath hzQ
      · exact hP_not_H z (List.mem_of_mem_tail hzP) (hp_bl.interior_H z hQm hzb hzl)
  exact false_of_two_paths' hmax hP_path hp_bl.symm.isPath hdisj_PQ
    (by omega) (by rw [HPath.symm, Walk.length_reverse]; omega)
    (by rw [HPath.symm, Walk.length_reverse]; omega)

/-- **Generalized edge-form `v_1 = cyc a` spanning-cycle contradiction (Module #205):**
Drops `b = i` from Module #194 to **`pos a b ≤ pos a i`**. -/
theorem lemma7_a_adj_cycle_kill_gen {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn l x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos a b ≤ pos a i)
    (hia : i ≠ a) (hja : jn ≠ a) (hla : l ≠ a)
    (hpos_il : pos a i < pos a l)
    (hx2 : pos a x = 2)
    (hfdist4 : 4 ≤ fdist a b)
    (hy0_eq : cSucc y0 = cPred jn)
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l)))
    (hB : G.Adj (cyc x) (cyc a)) :
    False := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hge_b : 4 ≤ pos a b := hfdist4
  have hp_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hge_ijn : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hsum_ijn : pos a i + fdist i jn < L := by
    by_contra hge; push Not at hge
    have hle : fdist i jn ≤ fdist i a := hnexti.min hnext.att_a (Ne.symm hia)
    have hia_sum : pos a i + fdist i a = L := fdist_add_fdist_eq (Ne.symm hia)
    have heq : fdist i jn = fdist i a := by omega
    have hjna : jn = a := by
      have h1 : (ProofGen.Conjecture199.next^[fdist i jn]) i = jn := next_iter_fdist i jn
      have h2 : (ProofGen.Conjecture199.next^[fdist i a]) i = a := next_iter_fdist i a
      rw [heq] at h1; exact h1.symm.trans h2
    exact hja hjna
  have hpos_jn : pos a jn = pos a i + fdist i jn := by
    have hiter : (ProofGen.Conjecture199.next^[pos a i + fdist i jn]) a = jn := by
      rw [Nat.add_comm (pos a i) (fdist i jn), Function.iterate_add_apply]
      change (ProofGen.Conjecture199.next^[fdist i jn]) ((ProofGen.Conjecture199.next^[fdist a i]) a) = jn
      rw [next_iter_fdist a i, next_iter_fdist i jn]
    exact ((next_iter_eq_iff (i := a) hsum_ijn (fdist_lt a jn)).mp (hiter.trans (next_iter_fdist a jn).symm)).symm
  have hp_wi : pos a (cPred jn) = pos a jn - 1 := pos_cPred_of_ne (base := a) (a := jn) hja.symm
  have hp_y0 : pos a y0 = pos a jn - 2 := by
    have hne : cSucc y0 ≠ a := by
      rw [hy0_eq]; intro h; have := congrArg (pos a) h; rw [pos_self, hp_wi] at this; omega
    have := pos_cSucc_of_ne (base := a) (a := y0) hne
    rw [hy0_eq, hp_wi] at this; change pos a y0 = pos a jn - 2; omega
  have hp_jn_le_l : pos a jn ≤ pos a l := by
    have hle : fdist i jn ≤ fdist i l := hnexti.min hl_att (fun h => by rw [h] at hpos_il; omega)
    have hfd_eq : fdist i l = pos a l - pos a i := fdist_eq_sub_of_pos_le a i l (by omega)
    omega
  have hp_ul : pos a (cSucc l) = 0 ∨ pos a l + 1 = pos a (cSucc l) := by
    by_cases hcl : cSucc l = a
    · exact Or.inl (by rw [hcl, pos_self])
    · exact Or.inr (pos_cSucc_of_ne hcl).symm
  exact lemma7_a_adj_cycle_kill_arc hmax hconn hdisj hnext hnexti hl_att hbi hia hja hla
    hpos_il hx2 hfdist4 hy0_eq
    (Arc.of_adj hB0) (Arc.of_adj hB1) (Arc.of_adj harc6) (Arc.of_adj hB)
    (fun z hz1 hz0 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hz1 hz0
      rw [hz1] at hz0
      have hp : pos a y0 = pos a (cPred b) := congrArg (pos a) (hcyc hz0); omega)
    (fun z hz1 hzB => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz1 hzB
      rcases hz1 with rfl | rfl <;> rcases hzB with he | he
      · have hp : pos a (cSucc a) = pos a x := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · have hp : pos a y0 = pos a x := congrArg (pos a) (hcyc he); omega
      · have hp : pos a y0 = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega)
    (fun z hz1 hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz1 hz6
      rcases hz1 with rfl | rfl <;> rcases hz6 with he | he
      · have hp : pos a (cSucc a) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
      · have hp : pos a y0 = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a y0 = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega)
    (fun z hz0 hzB => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz0 hzB
      rcases hz0 with rfl | rfl <;> rcases hzB with he | he
      · have hp : pos a (cSucc a) = pos a x := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · have hp : pos a (cPred b) = pos a x := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cPred b) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega)
    (fun z hz0 hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz0 hz6
      rcases hz0 with rfl | rfl <;> rcases hz6 with he | he
      · have hp : pos a (cSucc a) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
      · have hp : pos a (cPred b) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cPred b) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega)
    (fun z hzB hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hzB hz6
      rcases hzB with rfl | rfl <;> rcases hz6 with he | he
      · have hp : pos a x = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a x = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
      · have hp : pos a a = pos a (cPred jn) := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · exact ⟨rfl, hcyc he.symm⟩)

end ProofGen.Conjecture199.BJCompLemma7ABGen
