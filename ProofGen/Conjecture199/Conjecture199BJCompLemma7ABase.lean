import ProofGen.Conjecture199.Conjecture199BJCompLemma7A

/-!
# WOWII Conjecture 199 — Bigalke–Jung Lemma 7, `v_1 = cyc a` Main-Case Cycle Kill (Module #194)

Proves the exact spanning `L + 1`-cycle contradiction for the **main case**
(`y0 ≠ w_i`, `l ≠ a`, `pos a i < pos a l`) of Bigalke–Jung (1979) Lemma 7,
`v_1 = cyc a` half, whenever `b = i`, `pos a x = 2`, and `cSucc y0 = cPred jn`
(for ALL `L`, ALL `r ≥ 3`, ALL `fdist a b ≥ 4`, ALL `fdist i jn ≥ 4`):

  `a — x — C[x, w_1] — u_1 — y0 — C[y0, i] — HPath(i, l) — l — C[l, w_i] — u_l — C[u_l, a] — a`

Vertex count on `C`:
- `{a}` (1)
- `{u_1}` (1)
- `C[x, w_1]` (`pos a b - 2`)
- `C[i, y0]` (`fdist i jn - 1`, using `b = i` and `pos i y0 = fdist i jn - 2`)
- `C[w_i, l]` (`pos a l - pos a jn + 2`)
- `C[u_l, a)` (`L - pos a l - 1`)
Total on `C` = **`L`**, plus `≥ 1` interior vertex in `H` from `HPath(i, l)` ⇒ **`≥ L + 1 > L`**,
contradicting `IsLongestCycle G L cyc`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma7ABase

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

/-- **Main-case `v_1 = cyc a` spanning-cycle contradiction (Module #194):**
Given `hB0 : u_1 ~ w_1`, `hB1 : u_1 ~ y0`, `harc6 : w_i ~ u_l`, `hB : x ~ a`
with `b = i`, `pos a x = 2`, `cSucc y0 = cPred jn`, and `pos a i < pos a l`,
the cycle through `HPath(i, l)` has length `≥ L + 1 > L`. -/
theorem lemma7_a_adj_cycle_kill {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn l x y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : b = i)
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
  subst hbi
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hpos_b : pos a b < L := fdist_lt a b
  have hpos_l : pos a l < L := fdist_lt a l
  have hge_b : 4 ≤ pos a b := hfdist4
  -- We work with the strict position ordering on `pos a`:
  -- `0 = a < 1 = u_1 < 2 = x ≤ pos a w_1 = pos a b - 1 < pos a b = pos a i < pos a y0 < pos a w_i < pos a jn < pos a l < pos a u_l ≤ L - 1`
  have hp_b_pos : 3 ≤ pos a b := by omega
  have hpos_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hp_jn_lt : pos a jn < L := fdist_lt a jn
  have hge_ijn : 2 ≤ fdist b jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hsum_bjn : pos a b + fdist b jn < L := by
    by_contra hge; push_neg at hge
    have hle : fdist b jn ≤ fdist b a := hnexti.min hnext.att_a (Ne.symm hia)
    have hba : pos a b + fdist b a = L := fdist_add_fdist_eq (Ne.symm hia)
    have heq : fdist b jn = fdist b a := by omega
    have hjna : jn = a := by
      have h1 : (ProofGen.Conjecture199.next^[fdist b jn]) b = jn := next_iter_fdist b jn
      have h2 : (ProofGen.Conjecture199.next^[fdist b a]) b = a := next_iter_fdist b a
      rw [heq] at h1; exact h1.symm.trans h2
    exact hja hjna
  have hpos_jn : pos a jn = pos a b + fdist b jn := by
    have hiter : (ProofGen.Conjecture199.next^[pos a b + fdist b jn]) a = jn := by
      rw [Nat.add_comm (pos a b) (fdist b jn), Function.iterate_add_apply]
      change (ProofGen.Conjecture199.next^[fdist b jn]) ((ProofGen.Conjecture199.next^[fdist a b]) a) = jn
      rw [next_iter_fdist a b, next_iter_fdist b jn]
    have h2 : (ProofGen.Conjecture199.next^[pos a jn]) a = jn := next_iter_fdist a jn
    exact ((next_iter_eq_iff (i := a) hsum_bjn hp_jn_lt).mp (hiter.trans h2.symm)).symm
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
    have hbl_ne' : l ≠ b := fun h => by rw [h] at hpos_il; omega
    have hle : fdist b jn ≤ fdist b l := hnexti.min hl_att hbl_ne'
    have hsum_bl : pos a b + fdist b l = pos a l := by
      have hfd_eq : fdist b l = pos a l - pos a b := fdist_eq_sub_of_pos_le a b l (by omega)
      omega
    omega
  have hbl_ne : b ≠ l := fun h => by rw [h] at hpos_il; omega
  -- Extract `HPath` from `b` to `l` (has ≥ 1 interior vertex in `H`)
  obtain ⟨hp_bl, hmid_bl⟩ := exists_HPath hcyc hconn hdisj hnext.att_b hl_att hbl_ne
  -- Assemble the path `P : cyc b → cyc l` going around ALL of `C` via `B1, B0, B, harc6`:
  -- `b — C[b, y0] — B1.symm — u_1 — B0 — w_1 — C[w_1, x] — B — a — C[a, u_l] (rev) — u_l — harc6.symm — w_i — C[w_i, l] — l`
  let s1 : G.Walk (cyc b) (cyc y0) := cycSegWalk hc b y0
  let s2 : G.Walk (cyc (cPred b)) (cyc x) := (cycSegWalk hc x (cPred b)).reverse
  let s3 : G.Walk (cyc a) (cyc (cSucc l)) := (cycSegWalk hc (cSucc l) a).reverse
  let s4 : G.Walk (cyc (cPred jn)) (cyc l) := cycSegWalk hc (cPred jn) l
  let P : G.Walk (cyc b) (cyc l) :=
    s1.append (Walk.cons hB1.symm (Walk.cons hB0 (s2.append (Walk.cons hB (s3.append (Walk.cons harc6.symm s4))))))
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
  have hPlen : L - 1 ≤ P.length := by
    dsimp only [P, s1, s2, s3, s4]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, cycSegWalk_length]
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
          Finset.card_insert_of_notMem (by simp [hzl.symm]),
          Finset.card_singleton]
    have hle : 3 ≤ hp_bl.p.support.length :=
      calc 3 = ({cyc b, cyc l, z} : Finset V).card := hcard3.symm
        _ ≤ hp_bl.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp_bl.p.support.length := List.toFinset_card_le _
    have := hp_bl.p.length_support; omega
  -- Verify `P` is a simple path (all 4 segments + `u_1` occupy pairwise disjoint `pos a` intervals!)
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
    · have hlen : fdist (cSucc l) a = 0 := by rw [hcl_eq]; exact fdist_eq_zero_iff.mpr rfl
      have hj0 : j = 0 := by omega
      exact ⟨a, by rw [hzj, hj0, Function.iterate_zero, id_eq, hcl_eq], Or.inl rfl⟩
    · have hpos_ul : pos a (cSucc l) = pos a l + 1 := pos_cSucc_of_ne hcl_eq
      have hsum := fdist_add_fdist_eq (i := a) (j := cSucc l) (by
        intro h; rw [← h, pos_self] at hpos_ul; omega)
      change fdist a (cSucc l) = pos a l + 1 at hpos_ul
      by_cases hlast : j = fdist (cSucc l) a
      · exact ⟨a, by rw [hzj, hlast, next_iter_fdist (cSucc l) a], Or.inl rfl⟩
      · have hpos_ul' : pos a (cSucc l) = pos a l + 1 := pos_cSucc_of_ne hcl_eq
        have hlt : pos a (cSucc l) + j < L := by
          change fdist a (cSucc l) = pos a l + 1 at hpos_ul
          omega
        have hiter : (ProofGen.Conjecture199.next^[pos a (cSucc l) + j]) a =
            (ProofGen.Conjecture199.next^[j]) (cSucc l) := by
          rw [Nat.add_comm (pos a (cSucc l)) j, Function.iterate_add_apply]
          change (ProofGen.Conjecture199.next^[j]) ((ProofGen.Conjecture199.next^[fdist a (cSucc l)]) a) = _
          rw [next_iter_fdist a (cSucc l)]
        have hpk : pos a ((ProofGen.Conjecture199.next^[j]) (cSucc l)) = pos a (cSucc l) + j :=
          ((next_iter_eq_iff (i := a) hlt (pos_lt a _)).mp (hiter.trans (next_iter_fdist a _).symm)).symm
        exact ⟨_, hzj, Or.inr (by omega)⟩
  have hs1_p : s1.IsPath := cycSegWalk_isPath hc b y0
  have hs2_p : s2.IsPath := (cycSegWalk_isPath hc x (cPred b)).reverse
  have hs3_p : s3.IsPath := (cycSegWalk_isPath hc (cSucc l) a).reverse
  have hs4_p : s4.IsPath := cycSegWalk_isPath hc (cPred jn) l
  have hP_sup_C : ∀ z ∈ P.support, Cmem cyc z := by
    intro z hz
    dsimp only [P] at hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons] at hz
    rcases List.mem_append.mp hz with h1 | hrest
    · obtain ⟨j, _, rfl⟩ := hP_pos_mem h1; exact ⟨_, rfl⟩
    · rcases List.mem_cons.mp hrest with rfl | h234
      · exact ⟨cSucc a, rfl⟩
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h234
        rcases List.mem_append.mp h234 with h2 | h34
        · rw [show s2.support = (cycSegWalk hc x (cPred b)).support.reverse by
            simp [s2, Walk.support_reverse], List.mem_reverse] at h2
          obtain ⟨j, _, rfl⟩ := hP_pos_mem h2; exact ⟨_, rfl⟩
        · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h34
          rcases List.mem_append.mp h34 with h3 | h4
          · rw [show s3.support = (cycSegWalk hc (cSucc l) a).support.reverse by
              simp [s3, Walk.support_reverse], List.mem_reverse] at h3
            obtain ⟨j, _, rfl⟩ := hP_pos_mem h3; exact ⟨_, rfl⟩
          · obtain ⟨j, _, rfl⟩ := hP_pos_mem h4; exact ⟨_, rfl⟩
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]
    have hs1_in : ∀ z ∈ s1.support, ∃ k, z = cyc k ∧ pos a b ≤ pos a k ∧ pos a k ≤ pos a y0 :=
      fun _ hz => hpos_seg (by omega) hz
    have hs2_in : ∀ z ∈ s2.support, ∃ k, z = cyc k ∧ 2 ≤ pos a k ∧ pos a k ≤ pos a b - 1 := by
      intro z hz
      rw [show s2.support = (cycSegWalk hc x (cPred b)).support.reverse by simp [s2, Walk.support_reverse],
          List.mem_reverse] at hz
      obtain ⟨k, rfl, hk⟩ := hpos_seg (by omega) hz
      exact ⟨k, rfl, by omega, by omega⟩
    have hs3_in : ∀ z ∈ s3.support, ∃ k, z = cyc k ∧ (k = a ∨ pos a l + 1 ≤ pos a k) := by
      intro z hz
      rw [show s3.support = (cycSegWalk hc (cSucc l) a).support.reverse by simp [s3, Walk.support_reverse],
          List.mem_reverse] at hz
      exact hpos_s3 hz
    have hs4_in : ∀ z ∈ s4.support, ∃ k, z = cyc k ∧ pos a jn - 1 ≤ pos a k ∧ pos a k ≤ pos a l := by
      intro z hz
      obtain ⟨k, rfl, hk⟩ := hpos_seg (by omega) hz
      exact ⟨k, rfl, by omega, hk.2⟩
    have h34_nd : (s3.append (Walk.cons harc6.symm s4)).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      refine List.nodup_append.mpr ⟨hs3_p.support_nodup, hs4_p.support_nodup, ?_⟩
      intro z hz1 w hz2 hzw; subst hzw
      obtain ⟨k1, rfl, hk1⟩ := hs3_in z hz1
      obtain ⟨k2, heq, hk2⟩ := hs4_in (cyc k1) hz2
      have hk := hcyc heq; subst hk
      rcases hk1 with rfl | hge
      · rw [pos_self] at hk2; omega
      · omega
    have h234_nd : (s2.append (Walk.cons hB (s3.append (Walk.cons harc6.symm s4)))).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      refine List.nodup_append.mpr ⟨hs2_p.support_nodup, h34_nd, ?_⟩
      intro z hz1 w hz2 hzw; subst hzw
      obtain ⟨k1, rfl, hk1⟩ := hs2_in z hz1
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hz2
      rcases List.mem_append.mp hz2 with h3 | h4
      · obtain ⟨k2, heq, hk2⟩ := hs3_in (cyc k1) h3
        have hk := hcyc heq; subst hk
        rcases hk2 with rfl | hge
        · rw [pos_self] at hk1; omega
        · omega
      · obtain ⟨k2, heq, hk2⟩ := hs4_in (cyc k1) h4
        have hk := hcyc heq; subst hk; omega
    dsimp only [P]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons]
    refine List.nodup_append.mpr ⟨hs1_p.support_nodup, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, h234_nd⟩
      intro hm
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hm
      rcases List.mem_append.mp hm with h2 | h34
      · obtain ⟨k, heq, hk⟩ := hs2_in _ h2
        have := congrArg (pos a) (hcyc heq); omega
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h34
        rcases List.mem_append.mp h34 with h3 | h4
        · obtain ⟨k, heq, hk⟩ := hs3_in _ h3
          have hk' := hcyc heq; subst hk'
          rcases hk with hEq | hge
          · have := congrArg (pos a) hEq; rw [pos_self] at this; omega
          · omega
        · obtain ⟨k, heq, hk⟩ := hs4_in _ h4
          have := congrArg (pos a) (hcyc heq); omega
    · intro z hz1 w hz2 hzw; subst hzw
      obtain ⟨k1, rfl, hk1⟩ := hs1_in z hz1
      rcases List.mem_cons.mp hz2 with heq | hrest
      · have := congrArg (pos a) (hcyc heq); omega
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hrest
        rcases List.mem_append.mp hrest with h2 | h34
        · obtain ⟨k2, heq, hk2⟩ := hs2_in _ h2
          have hk := hcyc heq; subst hk; omega
        · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h34
          rcases List.mem_append.mp h34 with h3 | h4
          · obtain ⟨k2, heq, hk2⟩ := hs3_in _ h3
            have hk := hcyc heq; subst hk
            rcases hk2 with rfl | hge
            · rw [pos_self] at hk1; omega
            · omega
          · obtain ⟨k2, heq, hk2⟩ := hs4_in _ h4
            have hk := hcyc heq; subst hk; omega
  have hdisj_PQ : P.support.tail.Disjoint hp_bl.p.support.dropLast := by
    intro z hzP hzQ
    have hzP' : z ∈ P.support := List.mem_of_mem_tail hzP
    have hzQ' : z ∈ hp_bl.p.support := List.mem_of_mem_dropLast hzQ
    have hneb : z ≠ cyc b := fun he => by
      subst he; exact start_not_mem_tail hP_path hzP
    have hnel : z ≠ cyc l := fun he => by
      subst he
      have hnd := hp_bl.isPath.support_nodup
      have hlast : hp_bl.p.support.dropLast ++ [cyc l] = hp_bl.p.support := by
        simp
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    have hzH : z ∈ H := hp_bl.interior_H z hzQ' hneb hnel
    obtain ⟨k, rfl⟩ := hP_sup_C z hzP'
    exact hdisj (cyc k) hzH k rfl
  exact false_of_two_paths hmax hP_path hp_bl.isPath hdisj_PQ
    (by omega) (by omega) (by omega)

end ProofGen.Conjecture199.BJCompLemma7ABase
