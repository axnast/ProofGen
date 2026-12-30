import ProofGen.Conjecture199.Conjecture199BJLemmaVConeW0U

/-!
# WOWII Conjecture 199 — All-`r`, All-`L` `u0 ~ w_last` Obstruction (Module #125)

In **ANY** longest cycle `cyc : Fin L → V` with a universal attachment
`cyc i0` (`∀ i ≠ i0, G.Adj (cyc i0) (cyc i)`), if segment 0 starting at `i0`
has length 2 (`a ∈ AttSet`, `fdist i0 a = 3`, so `u0 = cSucc i0`,
`w0 = cSucc u0 = cPred a`), and there is ANY other attachment `b ∈ AttSet` with
`3 < pos i0 b < L`:

**`cone_no_u0_adj_w_last`**: **`¬ G.Adj (cyc (cSucc i0)) (cyc (cPred i0))`!**

Proof: explicit cycle of length `≥ L + 1`:
`i0 → w0 → u0 → w_last → (rev to b) → HPath(b, a) → (fwd to cPred b) → i0`!

Works for **ALL `L ≥ 6`**, **ALL `r ≥ 3`**, and **arbitrary off-cycle components**
(no `hsingle`, no `NotInK`, no `α` bound!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeU0WLast

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r`, all-`L` universal-attachment `u0 ~ w_last` obstruction (Module #125):**
If `cyc i0` is universal on `cyc`, `a` is at `pos i0 a = 3` (length-2 segment 0),
and `b` is ANY attachment with `3 < pos i0 b < L`, then `cyc (cSucc i0)` is NOT
adjacent to `cyc (cPred i0)`. -/
theorem cone_no_u0_adj_w_last {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a b : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha_att : AttIdx G cyc H a)
    (hb_att : AttIdx G cyc H b)
    (hpos_a : pos i0 a = 3)
    (hpos_b_gt : 3 < pos i0 b) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred i0)) := by
  intro hadj
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hpos_b_lt : pos i0 b < L := pos_lt i0 b
  let u0 : Fin L := cSucc i0
  let w0 : Fin L := cSucc u0
  let wlast : Fin L := cPred i0
  let pb : Fin L := cPred b
  have hpos_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hpos_w0 : pos i0 w0 = 2 := by
    have hu_succ_ne : cSucc u0 ≠ i0 := by
      intro he
      have hpred_eq : u0 = cPred i0 := by rw [← cPred_cSucc u0, he]
      have hne_pred : cPred i0 ≠ i0 := by
        intro h; have := congrArg cSucc h; rw [cSucc_cPred] at this
        exact cSucc_ne_self hL i0 this.symm
      have hgt : pos i0 (cPred i0) > pos i0 i0 := by
        rw [pos_self]; by_contra h0
        exact hne_pred (pos_injective i0 (by rw [pos_self]; omega))
      have h1 : fdist (cPred i0) i0 = 1 := by
        have := pos_cSucc_self hL (cPred i0); rwa [cSucc_cPred] at this
      have hw := fdist_eq_wrap_of_pos_gt i0 (cPred i0) i0 hgt
      rw [pos_self] at hw
      have := congrArg (pos i0) hpred_eq
      omega
    rw [pos_cSucc_of_ne (base := i0) hu_succ_ne, hpos_u0]
  have hpos_wlast : pos i0 wlast = L - 1 := by
    have hne_pred : cPred i0 ≠ i0 := by
      intro h; have := congrArg cSucc h; rw [cSucc_cPred] at this
      exact cSucc_ne_self hL i0 this.symm
    have hgt : pos i0 (cPred i0) > pos i0 i0 := by
      rw [pos_self]; by_contra h0
      exact hne_pred (pos_injective i0 (by rw [pos_self]; omega))
    have h1 : fdist (cPred i0) i0 = 1 := by
      have := pos_cSucc_self hL (cPred i0); rwa [cSucc_cPred] at this
    have hw := fdist_eq_wrap_of_pos_gt i0 (cPred i0) i0 hgt
    rw [pos_self] at hw
    change pos i0 (cPred i0) = L - 1; omega
  have hb_ne : b ≠ i0 := fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega
  have hpos_pb : pos i0 pb = pos i0 b - 1 := pos_cPred_of_ne (base := i0) hb_ne.symm
  have hpb_lt_wlast : pos i0 pb < pos i0 wlast := by omega
  have hab_ne : b ≠ a := fun he => by subst he; omega
  obtain ⟨hp_ba, hmid_ba⟩ := exists_HPath hcyc hconn hdisj hb_att ha_att hab_ne
  -- Build path `P : cyc b → cyc a`:
  -- `s1 : b → wlast`, then `mid : wlast → u0 → w0 → i0 → pb`, then `s2.reverse : pb → a`!
  let s1 : G.Walk (cyc b) (cyc wlast) := cycSegWalk hmax.1 b wlast
  let s2 : G.Walk (cyc a) (cyc pb) := cycSegWalk hmax.1 a pb
  have hw0_u0 : G.Adj (cyc w0) (cyc u0) := (hmax.1.2.2 u0).symm
  have h0_w0 : G.Adj (cyc i0) (cyc w0) := huniv w0 (fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega)
  have h0_pb : G.Adj (cyc i0) (cyc pb) := huniv pb (fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega)
  let mid : G.Walk (cyc wlast) (cyc pb) :=
    Walk.cons hadj.symm (Walk.cons hw0_u0.symm (Walk.cons h0_w0.symm (Walk.cons h0_pb Walk.nil)))
  let P : G.Walk (cyc b) (cyc a) := (s1.append mid).append s2.reverse
  have hs1_len : s1.length = L - 1 - pos i0 b := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 b wlast (by omega), hpos_wlast]
  have hs2_len : s2.length = pos i0 b - 4 := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 a pb (by omega), hpos_a, hpos_pb]
    omega
  have hP_len : P.length = L - 1 := by
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hs1_len, hs2_len]
    change (L - 1 - pos i0 b) + 4 + (pos i0 b - 4) = L - 1
    omega
  have hpos_iter : ∀ (x : Fin L) (s : ℕ), pos i0 x + s < L → pos i0 (next^[s] x) = pos i0 x + s := by
    intro x s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hlt
      rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne_i0 : next (next^[s] x) ≠ i0 := by
        intro he
        have : next^[s] x = cPred i0 := by
          have := congrArg cPred he
          rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i0) this
        change pos i0 (next^[s] x) = pos i0 wlast at this
        omega
      rw [(cSucc_eq_next _).symm, pos_cSucc_of_ne (base := i0) hne_i0, hprev]; omega
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ pos i0 b ≤ pos i0 k := by
    intro z hz
    rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hfd := fdist_eq_sub_of_pos_le i0 b wlast (by omega)
    have hs_le : s ≤ L - 1 - pos i0 b := by have := List.mem_range.mp hs_lt; omega
    have hpk := hpos_iter b s (by omega)
    exact ⟨next^[s] b, rfl, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ 3 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 b - 1 := by
    intro z hz
    rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hfd := fdist_eq_sub_of_pos_le i0 a pb (by omega)
    have hs_le : s ≤ pos i0 b - 4 := by have := List.mem_range.mp hs_lt; omega
    have hpk := hpos_iter a s (by omega)
    exact ⟨next^[s] a, rfl, by omega, by omega⟩
  have hP_path : P.IsPath := by
    have hs1_p : s1.IsPath := cycSegWalk_isPath hmax.1 b wlast
    have hs2_p : s2.reverse.IsPath := (cycSegWalk_isPath hmax.1 a pb).reverse
    have hmid_sup : mid.support = [cyc wlast, cyc u0, cyc w0, cyc i0, cyc pb] := rfl
    have hd : ∀ x y : Fin L, pos i0 x ≠ pos i0 y → cyc x ≠ cyc y :=
      fun x y hne he => hne (congrArg (pos i0) (hcyc he))
    have hmid_p : mid.IsPath := by
      rw [Walk.isPath_def, hmid_sup]
      refine List.nodup_cons.mpr ⟨by simp [hd wlast u0 (by omega), hd wlast w0 (by omega),
        hd wlast i0 (by rw [pos_self]; omega), hd wlast pb (by omega)], ?_⟩
      refine List.nodup_cons.mpr ⟨by simp [hd u0 w0 (by omega),
        hd u0 i0 (by rw [pos_self]; omega), hd u0 pb (by omega)], ?_⟩
      refine List.nodup_cons.mpr ⟨by simp [hd w0 i0 (by rw [pos_self]; omega), hd w0 pb (by omega)], ?_⟩
      refine List.nodup_cons.mpr ⟨by simp [hd i0 pb (by rw [pos_self]; omega)], List.nodup_singleton _⟩
    have htail_mid : mid.support.tail = [cyc u0, cyc w0, cyc i0, cyc pb] := rfl
    have hnd_s1m : (s1.append mid).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hs1_p.support_nodup, by rw [htail_mid]; exact (List.nodup_cons.mp hmid_p.support_nodup).2, ?_⟩
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨k, rfl, hkb⟩ := hs1_sup x hx1
      rw [htail_mid] at hy2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy2
      rcases hy2 with he | he | he | he
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); rw [pos_self] at this; omega
      · have := congrArg (pos i0) (hcyc he); omega
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hhead_cons : ∀ {u v : V} (w : G.Walk u v), w.length ≠ 0 →
        w.support = u :: w.support.tail := by
      intro u v w hw; cases w with | nil => exact absurd rfl hw | cons _ _ => rfl
    refine ⟨hnd_s1m.support_nodup, ?_, ?_⟩
    · by_cases hlen0 : s2.reverse.length = 0
      · have hs : s2.reverse.support.tail = [] := by
          have := s2.reverse.length_support; rw [hlen0] at this
          cases h : s2.reverse.support with
          | nil => rfl
          | cons _ t => simp [h] at this; exact this
        rw [hs]; exact List.nodup_nil
      · have hnd := hs2_p.support_nodup
        rw [hhead_cons s2.reverse hlen0, List.nodup_cons] at hnd
        exact hnd.2
    intro x hx1 y hy2 hxy; subst hxy
    have hx_ne_pb : x ≠ cyc pb := by
      intro he; subst he
      have hnd := hs2_p.support_nodup
      have hlen_ne : s2.reverse.length ≠ 0 := by
        intro h0; have := s2.reverse.length_support; rw [h0] at this
        cases hs : s2.reverse.support with
        | nil => simp [hs] at hy2
        | cons _ t => simp [hs] at this; simp [hs, this] at hy2
      rw [hhead_cons s2.reverse hlen_ne, List.nodup_cons] at hnd
      exact hnd.1 hy2
    obtain ⟨k, hk_eq, hk3, hkp⟩ := hs2_sup x (by simpa using List.mem_of_mem_tail hy2)
    rw [Walk.support_append] at hx1
    rcases List.mem_append.mp hx1 with hl | hr
    · obtain ⟨k', hk', hkb'⟩ := hs1_sup x hl
      have := congrArg (pos i0) (hcyc (hk_eq.trans hk'.symm)); omega
    · rw [htail_mid] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with he | he | he | he
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); omega
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); omega
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); rw [pos_self] at this; omega
      · exact hx_ne_pb he
  have hQ_len : 2 ≤ hp_ba.p.length := by
    obtain ⟨z, hz_mem, hzb, hza, _⟩ := hmid_ba
    have hsub : ({cyc b, cyc a, z} : Finset V) ⊆ hp_ba.p.support.toFinset := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact hp_ba.p.start_mem_support
      · exact hp_ba.p.end_mem_support
      · exact hz_mem
    have hcard3 : ({cyc b, cyc a, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hab_ne, hzb.symm]),
          Finset.card_insert_of_notMem (by simp [hza.symm]), Finset.card_singleton]
    have hle : 3 ≤ hp_ba.p.support.length := by
      calc 3 = ({cyc b, cyc a, z} : Finset V).card := hcard3.symm
        _ ≤ hp_ba.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp_ba.p.support.length := List.toFinset_card_le _
    have := hp_ba.p.length_support; omega
  have hdisj_PQ : P.support.tail.Disjoint hp_ba.p.support.dropLast := by
    intro z hzP hzQ
    have hzP' : z ∈ P.support := List.mem_of_mem_tail hzP
    have hzQ' : z ∈ hp_ba.p.support := List.mem_of_mem_dropLast hzQ
    have hne_b : z ≠ cyc b := by
      intro he; subst he
      have hnd := hP_path.support_nodup
      have hhead_cons : ∀ {u v : V} (w : G.Walk u v), w.length ≠ 0 →
          w.support = u :: w.support.tail := by
        intro u v w hw; cases w with | nil => exact absurd rfl hw | cons _ _ => rfl
      rw [hhead_cons P (by rw [hP_len]; omega), List.nodup_cons] at hnd
      exact hnd.1 hzP
    have hne_a : z ≠ cyc a := by
      intro he; subst he
      have hnd := hp_ba.isPath.support_nodup
      have hlast : hp_ba.p.support.dropLast ++ [cyc a] = hp_ba.p.support := by simp
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    have hzH : z ∈ H := hp_ba.interior_H z hzQ' hne_b hne_a
    rw [Walk.support_append, Walk.support_append] at hzP'
    rcases List.mem_append.mp hzP' with hl | hr
    · rcases List.mem_append.mp hl with h1 | h2
      · obtain ⟨k, hk, _⟩ := hs1_sup z h1; exact hdisj z hzH k hk.symm
      · have h2' : z ∈ mid.support := List.mem_of_mem_tail h2
        rw [show mid.support = [cyc wlast, cyc u0, cyc w0, cyc i0, cyc pb] from rfl] at h2'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with he | he | he | he | he
        · exact hdisj z hzH wlast he
        · exact hdisj z hzH u0 he
        · exact hdisj z hzH w0 he
        · exact hdisj z hzH i0 he
        · exact hdisj z hzH pb he
    · obtain ⟨k, hk, _, _⟩ := hs2_sup z (by simpa using List.mem_of_mem_tail hr)
      exact hdisj z hzH k hk.symm
  exact false_of_two_paths hmax hP_path hp_ba.isPath hdisj_PQ
    (by omega) (by omega) (by omega)

end ProofGen.Conjecture199.BJLemmaVConeU0WLast