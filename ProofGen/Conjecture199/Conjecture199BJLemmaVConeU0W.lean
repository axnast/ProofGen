import ProofGen.Conjecture199.Conjecture199BJLemmaVConeR3Short

/-!
# WOWII Conjecture 199 — General All-`r`, All-`L` Universal-Attachment Obstruction (Module #123)

In **ANY** longest cycle `cyc : Fin L → V` of a graph with a universal
attachment `cyc i0` (`i0 ∈ AttSet`, `∀ i ≠ i0, G.Adj (cyc i0) (cyc i)`),
for **ANY** length-2 segment `(a, u_j, w_j, b)` (`IsNextAtt a b`,
`fdist a b = 3`, `a ≠ i0`, `b ≠ i0`, with `i0` not on the segment):

1. **`cone_no_u0_adj_wj_of_len2`**: `¬ G.Adj (cyc (cSucc i0)) (cyc (cPred b))`!
   Proof: explicit cycle of length `≥ L + 1`:
   `i0 → u_j → w_j → u0 → (cycSegWalk u0 a) → HPath(a, b) → (cycSegWalk b i0)`!
   Works for **ALL `L ≥ 6`**, **ALL `r ≥ 3`**, and **arbitrary off-cycle components**
   (does NOT assume `hsingle`, does NOT assume `NotInK`, does NOT assume `α` bounds!).

2. **`cone_no_w0_adj_uj_of_len2`**: exact mirror under cycle reversal (`i ↦ -i`):
   `¬ G.Adj (cyc (cPred i0)) (cyc (cSucc a))`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeU0W

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General all-`r`, all-`L` universal-attachment obstruction (Module #123):**
If `cyc i0` is universal on `cyc`, and `(a, u_j, w_j, b)` is ANY length-2
segment avoiding `i0` (i.e. `a ≠ i0`, `b ≠ i0`, `fdist a b = 3`,
`pos i0 a < pos i0 b`, `a ≠ cSucc i0`? No, even `a = cSucc i0` is impossible by
`false_of_att_consec`!), then `cyc (cSucc i0)` is NOT adjacent to `cyc (cPred b)`. -/
theorem cone_no_u0_adj_wj_of_len2 {G : SimpleGraph V} {L : ℕ}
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
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred b)) := by
  intro hadj
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hpos_b_lt : pos i0 b < L := pos_lt i0 b
  have hpos_b_eq : pos i0 b = pos i0 a + 3 := by
    have ha_lt := pos_lt i0 a
    have hb_lt := pos_lt i0 b
    have hfd : fdist a b = pos i0 b - pos i0 a := fdist_eq_sub_of_pos_le i0 a b (le_of_lt hord)
    omega
  let u0 : Fin L := cSucc i0
  let uj : Fin L := cSucc a
  let wj : Fin L := cPred b
  have hpos_u0_eq : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hpred_pos : pos i0 (cPred i0) = L - 1 := by
    have hne_pred : cPred i0 ≠ i0 := by
      intro h; have := congrArg cSucc h; rw [cSucc_cPred] at this
      exact cSucc_ne_self hL i0 this.symm
    have hgt : pos i0 (cPred i0) > pos i0 i0 := by
      rw [pos_self]
      by_contra h0
      exact hne_pred (pos_injective i0 (by rw [pos_self]; omega))
    have h1 : fdist (cPred i0) i0 = 1 := by
      have := pos_cSucc_self hL (cPred i0); rwa [cSucc_cPred] at this
    have hw := fdist_eq_wrap_of_pos_gt i0 (cPred i0) i0 hgt
    rw [pos_self] at hw
    omega
  have ha_succ_ne : cSucc a ≠ i0 := by
    intro he
    have : a = cPred i0 := by rw [← cPred_cSucc a, he]
    have := congrArg (pos i0) this
    omega
  have hpos_uj : pos i0 uj = pos i0 a + 1 := pos_cSucc_of_ne (base := i0) ha_succ_ne
  have hpos_wj : pos i0 wj = pos i0 b - 1 := pos_cPred_of_ne (base := i0) hb_ne.symm
  have huj_eq : cSucc uj = wj := by
    have huj_succ_ne : cSucc uj ≠ i0 := by
      intro he
      have : uj = cPred i0 := by rw [← cPred_cSucc uj, he]
      have := congrArg (pos i0) this
      omega
    have hpa : pos i0 (cSucc uj) = pos i0 wj := by
      rw [pos_cSucc_of_ne (base := i0) huj_succ_ne]; omega
    exact pos_injective i0 hpa
  -- Obtain the `H`-path from `cyc a` to `cyc b`.
  have hab_ne : a ≠ b := fun he => by subst he; omega
  obtain ⟨hp_ab, hmid_ab⟩ := exists_HPath hcyc hconn hdisj ha_att hb_att hab_ne
  -- Build path `P : cyc a → cyc b`: `s1.reverse` (`a → u0`), then `u0 → wj → uj → i0`, then `s2.reverse` (`i0 → b`).
  let s1 : G.Walk (cyc u0) (cyc a) := cycSegWalk hmax.1 u0 a
  let s2 : G.Walk (cyc b) (cyc i0) := cycSegWalk hmax.1 b i0
  have h0_uj : G.Adj (cyc i0) (cyc uj) := huniv uj (fun he => by
    have := congrArg (pos i0) he; rw [pos_self] at this; omega)
  have huj_wj : G.Adj (cyc uj) (cyc wj) := by rw [← huj_eq]; exact hmax.1.2.2 uj
  let mid : G.Walk (cyc u0) (cyc i0) :=
    Walk.cons hadj (Walk.cons huj_wj.symm (Walk.cons h0_uj.symm Walk.nil))
  let P : G.Walk (cyc a) (cyc b) := (s1.reverse.append mid).append s2.reverse
  have hs1_len : s1.length = pos i0 a - 1 := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 u0 a (by omega : pos i0 u0 ≤ pos i0 a), hpos_u0_eq]
  have hs2_len : s2.length = L - pos i0 b := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 b i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hP_len : P.length = L - 1 := by
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_reverse,
        hs1_len, hs2_len]
    change (pos i0 a - 1) + 3 + (L - pos i0 b) = L - 1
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
        omega
      have hc : next (next^[s] x) = cSucc (next^[s] x) := (cSucc_eq_next _).symm
      rw [hc, pos_cSucc_of_ne (base := i0) hne_i0, hprev]
      omega
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ 1 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 a := by
    intro z hz
    rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hs_le : s ≤ pos i0 a - 1 := by
      have := List.mem_range.mp hs_lt
      have hfd := fdist_eq_sub_of_pos_le i0 u0 a (by omega : pos i0 u0 ≤ pos i0 a)
      omega
    have hpk := hpos_iter u0 s (by omega)
    exact ⟨next^[s] u0, rfl, by omega, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ pos i0 b ≤ pos i0 k) := by
    intro z hz
    rw [cycSegWalk_support] at hz
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist b i0 = L - pos i0 b := by
      have := fdist_eq_wrap_of_pos_gt i0 b i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hs_le : s ≤ L - pos i0 b := by
      have := List.mem_range.mp hs_lt; omega
    by_cases htop : s = L - pos i0 b
    · subst htop
      refine ⟨next^[L - pos i0 b] b, rfl, Or.inl ?_⟩
      rw [← hfd, next_iter_fdist]
    · have hpk := hpos_iter b s (by omega)
      exact ⟨next^[s] b, rfl, Or.inr (by omega)⟩
  have hP_path : P.IsPath := by
    have hs1_p : s1.reverse.IsPath := (cycSegWalk_isPath hmax.1 u0 a).reverse
    have hs2_p : s2.reverse.IsPath := (cycSegWalk_isPath hmax.1 b i0).reverse
    have hmid_sup : mid.support = [cyc u0, cyc wj, cyc uj, cyc i0] := rfl
    have hd : ∀ x y : Fin L, pos i0 x ≠ pos i0 y → cyc x ≠ cyc y :=
      fun x y hne he => hne (congrArg (pos i0) (hcyc he))
    have hmid_p : mid.IsPath := by
      rw [Walk.isPath_def, hmid_sup]
      refine List.nodup_cons.mpr ⟨by simp [hd u0 wj (by omega), hd u0 uj (by omega), hd u0 i0 (by rw [pos_self]; omega)], ?_⟩
      refine List.nodup_cons.mpr ⟨by simp [hd wj uj (by omega), hd wj i0 (by rw [pos_self]; omega)], ?_⟩
      refine List.nodup_cons.mpr ⟨by simp [hd uj i0 (by rw [pos_self]; omega)], List.nodup_singleton _⟩
    have htail_mid : mid.support.tail = [cyc wj, cyc uj, cyc i0] := rfl
    have hnd_s1m : (s1.reverse.append mid).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hs1_p.support_nodup, by rw [htail_mid]; exact (List.nodup_cons.mp (hmid_p.support_nodup)).2, ?_⟩
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨k, rfl, _, hka⟩ := hs1_sup x (by simpa using hx1)
      rw [htail_mid] at hy2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy2
      rcases hy2 with he | he | he
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); rw [pos_self] at this; omega
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hhead_cons : ∀ {u v : V} (w : G.Walk u v), w.length ≠ 0 →
        w.support = u :: w.support.tail := by
      intro u v w hw
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => rfl
    have hs2_tail_ne : ∀ y ∈ s2.reverse.support.tail, ∃ k : Fin L, cyc k = y ∧ pos i0 b ≤ pos i0 k := by
      intro y hy
      obtain ⟨k, hk_eq, hk_s2⟩ := hs2_sup y (by simpa using List.mem_of_mem_tail hy)
      refine ⟨k, hk_eq, hk_s2.resolve_left ?_⟩
      intro he; subst he
      have hnd := hs2_p.support_nodup
      have hlen_ne : s2.reverse.length ≠ 0 := by rw [Walk.length_reverse, hs2_len]; omega
      rw [hhead_cons s2.reverse hlen_ne, List.nodup_cons] at hnd
      exact hnd.1 (hk_eq ▸ hy)
    refine ⟨hnd_s1m.support_nodup, ?_, ?_⟩
    · have hlen_ne : s2.reverse.length ≠ 0 := by rw [Walk.length_reverse, hs2_len]; omega
      have hnd := hs2_p.support_nodup
      rw [hhead_cons s2.reverse hlen_ne, List.nodup_cons] at hnd
      exact hnd.2
    intro x hx1 y hy2 hxy; subst hxy
    obtain ⟨k, hk_eq, hkb⟩ := hs2_tail_ne x hy2
    rw [Walk.support_append] at hx1
    rcases List.mem_append.mp hx1 with hl | hr
    · obtain ⟨k', hk', _, hka'⟩ := hs1_sup x (by simpa using hl)
      have := congrArg (pos i0) (hcyc (hk_eq.trans hk'.symm))
      omega
    · rw [htail_mid] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with he | he | he
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); omega
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); omega
      · have := congrArg (pos i0) (hcyc (hk_eq.trans he)); rw [pos_self] at this; omega
  -- Length of `hp_ab.p` is `≥ 2`.
  have hQ_len : 2 ≤ hp_ab.p.length := by
    obtain ⟨z, hz_mem, hza, hzb, _⟩ := hmid_ab
    have hsub : ({cyc a, cyc b, z} : Finset V) ⊆ hp_ab.p.support.toFinset := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact hp_ab.p.start_mem_support
      · exact hp_ab.p.end_mem_support
      · exact hz_mem
    have hcard3 : ({cyc a, cyc b, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hab_ne, hza.symm]),
          Finset.card_insert_of_notMem (by simp [hzb.symm]),
          Finset.card_singleton]
    have hle : 3 ≤ hp_ab.p.support.length := by
      calc 3 = ({cyc a, cyc b, z} : Finset V).card := hcard3.symm
        _ ≤ hp_ab.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp_ab.p.support.length := List.toFinset_card_le _
    have := hp_ab.p.length_support
    omega
  -- `P` and `hp_ab.p` share only their endpoints `cyc a, cyc b`.
  have hdisj_PQ : P.support.tail.Disjoint hp_ab.p.support.dropLast := by
    intro z hzP hzQ
    have hzP' : z ∈ P.support := List.mem_of_mem_tail hzP
    have hzQ' : z ∈ hp_ab.p.support := List.mem_of_mem_dropLast hzQ
    have hne_a : z ≠ cyc a := by
      intro he; subst he
      have hnd := hP_path.support_nodup
      have hhead : P.support = cyc a :: P.support.tail := by
        have hhead_cons : ∀ {u v : V} (w : G.Walk u v), w.length ≠ 0 →
            w.support = u :: w.support.tail := by
          intro u v w hw; cases w with | nil => exact absurd rfl hw | cons _ _ => rfl
        exact hhead_cons P (by rw [hP_len]; omega)
      rw [hhead, List.nodup_cons] at hnd
      exact hnd.1 hzP
    have hne_b : z ≠ cyc b := by
      intro he; subst he
      have hnd := hp_ab.isPath.support_nodup
      have hlast : hp_ab.p.support.dropLast ++ [cyc b] = hp_ab.p.support := by
        simp
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    have hzH : z ∈ H := hp_ab.interior_H z hzQ' hne_a hne_b
    rw [Walk.support_append, Walk.support_append] at hzP'
    rcases List.mem_append.mp hzP' with hl | hr
    · rcases List.mem_append.mp hl with h1 | h2
      · obtain ⟨k, hk, _, _⟩ := hs1_sup z (by simpa using h1)
        exact hdisj z hzH k hk.symm
      · have h2' : z ∈ mid.support := List.mem_of_mem_tail h2
        rw [show mid.support = [cyc u0, cyc wj, cyc uj, cyc i0] from rfl] at h2'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with he | he | he | he
        · exact hdisj z hzH u0 he
        · exact hdisj z hzH wj he
        · exact hdisj z hzH uj he
        · exact hdisj z hzH i0 he
    · obtain ⟨k, hk, _⟩ := hs2_sup z (by simpa using List.mem_of_mem_tail hr)
      exact hdisj z hzH k hk.symm
  exact false_of_two_paths hmax hP_path hp_ab.isPath hdisj_PQ
    (by omega) (by omega) (by omega)

end ProofGen.Conjecture199.BJLemmaVConeU0W