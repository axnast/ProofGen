import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9Arc

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `Cone G`, `r = 3, L = 9`: No Off-Cycle Neighbors of `1, 8` & Kill of `Arc 7 → 2` (Module #192)

Builds directly on Module #191 (`BJLemmaVConeL9Arc`) and Module #186
(`false_of_insert_adj_cSucc`):

1. **`false_of_univ_zero_eight_arc`**:
   In `Cone G, L = 9` with universal `cyc 0` (`huniv0`, `hunivH`), any cycle
   `0 - h - i1 - i2 - i3 - i4 - i5 - i6 - B - i7 - i8 - 0` where `h ∈ H`,
   `[0, i1..i8]` is nodup, and `B : Arc G cyc H (cyc i6) (cyc i7)` has length
   `≥ 10 > 9`, contradicting `hmax`.
2. **`r3_len9_u1_no_off_nbr`**:
   In `Cone G, r = 3, L = 9` with `α ≤ 4` (ZERO `hsingle`!), `cyc 1` has NO
   neighbor `y ∉ C ∪ H`.
   Proof: `y ~ 2` contradicts `false_of_insert_adj_cSucc`; `y ~ 5` gives
   `Arc 1 → 5` contradicting `no_cross_arc_15_cone` (#191); `y ~ 8` gives
   `Arc 1 → 8` contradicting `no_cross_arc_18_cone` (#191); otherwise
   `{h0, y, cyc 2, cyc 5, cyc 8}` is an independent set of size 5!
3. **`r3_len9_w8_no_off_nbr`**:
   Exact mirror under `i ↦ -i`: `cyc 8` has NO neighbor `y ∉ C ∪ H`.
4. **`no_cross_arc_72_cone`**:
   Zero-`hsingle` kill of **`IsEmpty (Arc G cyc H (cyc 7) (cyc 2))`** using
   `r3_len9_u1_no_off_nbr`, `no_cross_arc_15_cone`, `no_cross_arc_18_cone`,
   and `false_of_univ_zero_eight_arc`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL9NoOff18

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
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedR3Close
open ProofGen.Conjecture199.BJLemmaVConeL9Arc
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h
  push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

private lemma arc_mem_support_not_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (B : Arc G cyc H u v) (huC : Cmem cyc u) (hvC : Cmem cyc v)
    (hz : z ∈ B.p.support) : z ∉ H := by
  intro hzH
  by_cases hzu : z = u
  · obtain ⟨i, hi⟩ := huC; exact hdisj z hzH i (hzu.trans hi.symm)
  · by_cases hzv : z = v
    · obtain ⟨i, hi⟩ := hvC; exact hdisj z hzH i (hzv.trans hi.symm)
    · exact (B.interior z hz hzu hzv).2 hzH

private theorem false_of_closed_walk_len_ge_10 {G : SimpleGraph V}
    {cyc : Fin 9 → V} (hmax : IsLongestCycle G 9 cyc)
    {x : V} (W : G.Walk x x)
    (hWlen : 10 ≤ W.length)
    (htail_nd : W.support.tail.Nodup) : False := by
  let M : ℕ := W.length
  let cyc' : Fin M → V := fun i => W.getVert i.val
  have hM3 : 3 ≤ M := by omega
  have hlen_t : W.support.tail.length = M := by
    rw [List.length_tail, W.length_support]; dsimp only [M]; omega
  have hget : ∀ k : ℕ, (hk : k < M) → W.support.tail.get ⟨k, by rw [hlen_t]; exact hk⟩ = W.getVert (k + 1) := by
    intro k hk
    have h := Walk.getVert_eq_support_getElem W (n := k + 1) (by omega)
    simp only [List.get_eq_getElem, List.getElem_tail, h]
  have hcyc'_inj : Function.Injective cyc' := by
    intro i j hij
    have hnodup_get : ∀ a b : ℕ, a < M → b < M → W.getVert a = W.getVert b → a = b := by
      intro a b ha hb hab
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · omega
        · have h1 : W.getVert 0 = W.getVert M := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          have he : W.support.tail.get ⟨M - 1, by rw [hlen_t]; omega⟩ =
              W.support.tail.get ⟨b - 1, by rw [hlen_t]; omega⟩ := by
            rw [hget (M - 1) (by omega), hget (b - 1) (by omega),
              show M - 1 + 1 = M by omega, show b - 1 + 1 = b by omega, ← h1, ← ha0, hab]
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp htail_nd) he)
          dsimp only at this; omega
      · by_cases hb0 : b = 0
        · have h1 : W.getVert 0 = W.getVert M := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          have he : W.support.tail.get ⟨a - 1, by rw [hlen_t]; omega⟩ =
              W.support.tail.get ⟨M - 1, by rw [hlen_t]; omega⟩ := by
            rw [hget (a - 1) (by omega), hget (M - 1) (by omega),
              show a - 1 + 1 = a by omega, show M - 1 + 1 = M by omega, ← h1, ← hb0, hab]
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp htail_nd) he)
          dsimp only at this; omega
        · have he : W.support.tail.get ⟨a - 1, by rw [hlen_t]; omega⟩ =
              W.support.tail.get ⟨b - 1, by rw [hlen_t]; omega⟩ := by
            rw [hget (a - 1) (by omega), hget (b - 1) (by omega),
              show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, hab]
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp htail_nd) he)
          dsimp only at this; omega
    exact Fin.ext (hnodup_get i.val j.val i.isLt j.isLt hij)
  have hcyc'_adj : ∀ i : Fin M, G.Adj (cyc' i) (cyc' (next i)) := by
    intro i
    dsimp only [cyc']
    by_cases hlast : i.val + 1 = M
    · have hnv : (next i).val = 0 := by
        simp only [next, Fin.val_mk, hlast, Nat.mod_self]
      have h1 : W.getVert M = x := Walk.getVert_length W
      have hadj := W.adj_getVert_succ (by omega : i.val < M)
      rw [hlast, h1] at hadj
      rw [hnv, Walk.getVert_zero]
      exact hadj
    · have hnv : (next i).val = i.val + 1 := by
        simp only [next, Fin.val_mk, Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
      rw [hnv]
      exact W.adj_getVert_succ (by omega)
  have hle := hmax.2 M cyc' ⟨hM3, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Zero-`hsingle` `L = 9` universal-`0` + `h ∈ H` + 8-vertex path with an `Arc` between `i6` and `i7` (Module #192):**
`0 — h — i1 — i2 — i3 — i4 — i5 — i6 — B — i7 — i8 — 0` has length `≥ 10 > 9`. -/
theorem false_of_univ_zero_eight_arc {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    {h : V} (hhH : h ∈ H) (h0h : G.Adj (cyc 0) h)
    {i1 i2 i3 i4 i5 i6 i7 i8 : Fin 9}
    (hnodup : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)).Nodup)
    (h1h : G.Adj h (cyc i1))
    (e12 : G.Adj (cyc i1) (cyc i2))
    (e23 : G.Adj (cyc i2) (cyc i3))
    (e34 : G.Adj (cyc i3) (cyc i4))
    (e45 : G.Adj (cyc i4) (cyc i5))
    (e56 : G.Adj (cyc i5) (cyc i6))
    (B : Arc G cyc H (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8)) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro he; subst he; simp [List.nodup_cons] at hnodup)).symm
  let prefix1 : G.Walk (cyc i7) (cyc i6) :=
    Walk.cons e78 (Walk.cons h80 (Walk.cons h0h (Walk.cons h1h
      (Walk.cons e12 (Walk.cons e23 (Walk.cons e34 (Walk.cons e45 (Walk.cons e56 Walk.nil))))))))
  let W : G.Walk (cyc i6) (cyc i6) := B.p.append prefix1
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have h0 : B.p.length = 0 := by omega
    have h67 : cyc i6 = cyc i7 := Walk.eq_of_length_eq_zero h0
    have := hcyc h67; subst this; simp [List.nodup_cons] at hnodup
  have hWlen : 10 ≤ W.length := by
    dsimp only [W, prefix1]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega
  have htail_nd : W.support.tail.Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08⟩,
            ⟨h12, h13, h14, h15, h16, h17, h18⟩,
            ⟨h23, h24, h25, h26, h27, h28⟩,
            ⟨h34, h35, h36, h37, h38⟩,
            ⟨h45, h46, h47, h48⟩,
            ⟨h56, h57, h58⟩,
            ⟨h67, h68⟩, h78, _⟩ := hnodup
    have hne : ∀ x y : Fin 9, x ≠ y → cyc x ≠ cyc y := fun _ _ h he => h (hcyc he)
    have hpre_t : prefix1.support.tail =
        [cyc i8, cyc 0, h, cyc i1, cyc i2, cyc i3, cyc i4, cyc i5, cyc i6] := rfl
    have hpre_nd : prefix1.support.tail.Nodup := by
      rw [hpre_t]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      have hne_h : ∀ k : Fin 9, h ≠ cyc k := hdisj h hhH
      have hne_h' : ∀ k : Fin 9, cyc k ≠ h := fun k he => hdisj h hhH k he.symm
      exact ⟨⟨hne _ _ (Ne.symm h08), hne_h' i8, hne _ _ (Ne.symm h18), hne _ _ (Ne.symm h28),
              hne _ _ (Ne.symm h38), hne _ _ (Ne.symm h48), hne _ _ (Ne.symm h58), hne _ _ (Ne.symm h68)⟩,
             ⟨hne_h' 0, hne _ _ h01, hne _ _ h02, hne _ _ h03, hne _ _ h04, hne _ _ h05, hne _ _ h06⟩,
             ⟨hne_h i1, hne_h i2, hne_h i3, hne_h i4, hne_h i5, hne_h i6⟩,
             ⟨hne _ _ h12, hne _ _ h13, hne _ _ h14, hne _ _ h15, hne _ _ h16⟩,
             ⟨hne _ _ h23, hne _ _ h24, hne _ _ h25, hne _ _ h26⟩,
             ⟨hne _ _ h34, hne _ _ h35, hne _ _ h36⟩,
             ⟨hne _ _ h45, hne _ _ h46⟩, hne _ _ h56, id⟩
    dsimp only [W]
    rw [Walk.support_append]
    have hcons : B.p.support = cyc i6 :: B.p.support.tail :=
      (Walk.cons_tail_support B.p).symm
    rw [hcons, List.cons_append, List.tail_cons]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup.tail, hpre_nd, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    rw [hpre_t] at hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    have hmemB : x ∈ B.p.support := List.mem_of_mem_tail hx1
    rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i8, rfl⟩ with he | he
      · exact h68 (hcyc he).symm
      · exact h78 (hcyc he).symm
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨0, rfl⟩ with he | he
      · exact h06 (hcyc he)
      · exact h07 (hcyc he)
    · exact arc_mem_support_not_H hdisj B ⟨i6, rfl⟩ ⟨i7, rfl⟩ hmemB hhH
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i1, rfl⟩ with he | he
      · exact h16 (hcyc he)
      · exact h17 (hcyc he)
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i2, rfl⟩ with he | he
      · exact h26 (hcyc he)
      · exact h27 (hcyc he)
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i3, rfl⟩ with he | he
      · exact h36 (hcyc he)
      · exact h37 (hcyc he)
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i4, rfl⟩ with he | he
      · exact h46 (hcyc he)
      · exact h47 (hcyc he)
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i5, rfl⟩ with he | he
      · exact h56 (hcyc he)
      · exact h57 (hcyc he)
    · exact start_not_mem_tail B.isPath hx1
  exact false_of_closed_walk_len_ge_10 hmax W hWlen htail_nd

/-- Build a length-2 `Arc` `u — y — v` from an off-cycle vertex `y ∉ C ∪ H`. -/
private def arc_len2_of_off {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    {u v : Fin 9} (huv : u ≠ v) (hcyc : Function.Injective cyc)
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H)
    (huy : G.Adj (cyc u) y) (hyv : G.Adj y (cyc v)) :
    Arc G cyc H (cyc u) (cyc v) :=
  { p := Walk.cons huy (Walk.cons hyv Walk.nil)
    isPath := by
      rw [Walk.isPath_def]
      show ([cyc u, y, cyc v] : List V).Nodup
      simp [show cyc u ≠ y from fun h => hyC ⟨u, h⟩,
            show y ≠ cyc v from fun h => hyC ⟨v, h.symm⟩,
            hcyc.ne huv]
    interior := fun z hz hzu hzv => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact ⟨hyC, hyH⟩
      · exact absurd rfl hzv }

/-- **Zero-`hsingle`: in `Cone G`, `r = 3, L = 9`, `cyc 1` has NO neighbor outside `C ∪ H` (Module #192).** -/
theorem r3_len9_u1_no_off_nbr {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc 1) y := by
  intro h1y
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have hno_y2 : ¬ G.Adj y (cyc 2) := fun hy2 =>
    false_of_insert_adj_cSucc hmax hyC h1y (by rwa [show cSucc (1 : Fin 9) = 2 by decide])
  have hno_y5 : ¬ G.Adj y (cyc 5) := fun hy5 =>
    (no_cross_arc_15_cone hmax hconn hdisj huniv0 h3A h6A).false
      (arc_len2_of_off (by decide) hcyc hyC hyH h1y hy5)
  have hno_y8 : ¬ G.Adj y (cyc 8) := fun hy8 =>
    (no_cross_arc_18_cone hmax hconn hdisj huniv0 h3A h6A).false
      (arc_len2_of_off (by decide) hcyc hyC hyH h1y hy8)
  obtain ⟨h0, hh0⟩ := hHne
  have hnot_att : ∀ t : Fin 9, t ∈ ({2, 5, 8} : Finset (Fin 9)) → t ∉ AttSet G cyc H := by
    intro t ht hm; rw [hA] at hm; fin_cases t <;> simp_all
  have hno_h0_cyc : ∀ t : Fin 9, t ∉ AttSet G cyc H → ¬ G.Adj h0 (cyc t) :=
    fun t ht h => ht (mem_AttSet.mpr ⟨h0, hh0, h.symm⟩)
  have hno_h0_y : ¬ G.Adj h0 y := fun h => by
    obtain ⟨k, hk⟩ := hHno h0 hh0 y hyH h; exact hyC ⟨k, hk⟩
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hmemW : ∀ k : Fin 9, k ∈ ({2, 5, 8} : Finset (Fin 9)) → cyc k ∈ WPred G cyc H := by
    intro k hk
    have hC : (AttSet G cyc H).image (@cPred 9) = ({8, 2, 5} : Finset (Fin 9)) := by
      rw [hA]; decide
    have hk' : k ∈ ({8, 2, 5} : Finset (Fin 9)) := by fin_cases k <;> simp_all
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hk')
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  let I : Finset V := {h0, y, cyc 2, cyc 5, cyc 8}
  have hcard : I.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcyc.ne (by decide : (5 : Fin 9) ≠ 8)]
    · simp [hcyc.ne (by decide : (2 : Fin 9) ≠ 5), hcyc.ne (by decide : (2 : Fin 9) ≠ 8)]
    · simp [show y ≠ cyc 2 from fun h => hyC ⟨2, h.symm⟩,
            show y ≠ cyc 5 from fun h => hyC ⟨5, h.symm⟩,
            show y ≠ cyc 8 from fun h => hyC ⟨8, h.symm⟩]
    · simp [show h0 ≠ y from fun h => hyH (h ▸ hh0),
            hdisj h0 hh0 2, hdisj h0 hh0 5, hdisj h0 hh0 8]
  have hInd : G.IsIndepSet (I : Set V) := by
    intro x hx z hz hxz h
    simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals try exact hxz rfl
    all_goals try exact hno_h0_y h
    all_goals try exact hno_h0_y h.symm
    all_goals try exact hno_h0_cyc _ (hnot_att _ (by decide)) h
    all_goals try exact hno_h0_cyc _ (hnot_att _ (by decide)) h.symm
    all_goals try exact hno_y2 h
    all_goals try exact hno_y2 h.symm
    all_goals try exact hno_y5 h
    all_goals try exact hno_y5 h.symm
    all_goals try exact hno_y8 h
    all_goals try exact hno_y8 h.symm
    all_goals exact hW_indep (hmemW _ (by decide)) (hmemW _ (by decide)) hxz h
  have hle := halpha I hInd
  have hcardA : (AttSet G cyc H).card = 3 := by rw [hA]; decide
  omega

/-- **Zero-`hsingle` mirror: `cyc 8` has NO neighbor outside `C ∪ H` (Module #192).** -/
theorem r3_len9_w8_no_off_nbr {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ¬ G.Adj (cyc 8) y := by
  let cyc' : Fin 9 → V := fun i => cyc (-i)
  have hmax' : IsLongestCycle G 9 cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun i => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc i) = -i := by
      have : ∀ j : Fin 9, cSucc (-cSucc j) = -j := by decide
      exact this i
    exact (hc ▸ hmax.1.2.2 (-cSucc i)).symm
  have hdisj' : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc' i := fun x hx i => hdisj x hx (-i)
  have hHno' : ∀ x ∈ H, ∀ z : V, z ∉ H → G.Adj x z → ∃ i : Fin 9, cyc' i = z := fun x hx z hz ha => by
    obtain ⟨i, hi⟩ := hHno x hx z hz ha; exact ⟨-i, by simpa [cyc'] using hi⟩
  have huniv0' : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc' 0) (cyc' i) := by
    intro i hi
    change G.Adj (cyc (-0)) (cyc (-i))
    rw [show (-0 : Fin 9) = 0 by decide]
    exact huniv0 (-i) (fun he => hi (by simpa using congrArg Neg.neg he))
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
  have halpha' : AlphaLe G ((AttSet G cyc' H).card + 1) := by rw [hA', ← hA]; exact halpha
  have hyC' : ¬ Cmem cyc' y := fun ⟨i, hi⟩ => hyC ⟨-i, hi⟩
  have h := r3_len9_u1_no_off_nbr hmax' hconn hdisj' hHno' hHne huniv0' hA' halpha' hyC' hyH
  simpa [cyc', show (-1 : Fin 9) = 8 by decide] using h

/-- **Zero-`hsingle` kill of `Arc 7 → 2` in `Cone G`, `r = 3, L = 9` (Module #192).** -/
theorem no_cross_arc_72_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y) :
    IsEmpty (Arc G cyc H (cyc 7) (cyc 2)) := by
  refine ⟨fun B => ?_⟩
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have hno15 : ¬ G.Adj (cyc 1) (cyc 5) := fun h =>
    (no_cross_arc_15_cone hmax hconn hdisj huniv0 h3A h6A).false (Arc.of_adj h)
  have hno18 : ¬ G.Adj (cyc 1) (cyc 8) := fun h =>
    (no_cross_arc_18_cone hmax hconn hdisj huniv0 h3A h6A).false (Arc.of_adj h)
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hB : (AttSet G cyc H).image (@cSucc 9) = ({1, 4, 7} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hmemU : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) → cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  -- `1 ~ 3` ⇒ `0 - h6 - 6 - 5 - 4 - 3 - 1 - 2 - B.symm - 7 - 8 - 0`.
  have hno13 : ¬ G.Adj (cyc 1) (cyc 3) := by
    intro h13
    obtain ⟨h6, hh6H, h6h⟩ := h6A
    exact false_of_univ_zero_eight_arc hmax hdisj huniv0 hh6H (hunivH h6 hh6H)
      (i1 := 6) (i2 := 5) (i3 := 4) (i4 := 3) (i5 := 1) (i6 := 2) (i7 := 7) (i8 := 8)
      (by decide)
      h6h.symm (hcyc_adj 5).symm (hcyc_adj 4).symm (hcyc_adj 3).symm h13.symm
      (hcyc_adj 1) B.symm (hcyc_adj 7)
  -- `1 ~ 6` ⇒ `0 - h3 - 3 - 4 - 5 - 6 - 1 - 2 - B.symm - 7 - 8 - 0`.
  have hno16 : ¬ G.Adj (cyc 1) (cyc 6) := by
    intro h16
    obtain ⟨h3, hh3H, h3h⟩ := h3A
    exact false_of_univ_zero_eight_arc hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 4) (i3 := 5) (i4 := 6) (i5 := 1) (i6 := 2) (i7 := 7) (i8 := 8)
      (by decide)
      h3h.symm (hcyc_adj 3) (hcyc_adj 4) (hcyc_adj 5) h16.symm
      (hcyc_adj 1) B.symm (hcyc_adj 7)
  obtain ⟨S, hScard, hS⟩ := hdeg2_1
  have hsub : S ⊆ ({cyc 2} : Finset V) := by
    intro y hy
    obtain ⟨hne0, h1y⟩ := hS y hy
    by_cases hyH : y ∈ H
    · exact absurd (false_of_att_consec hmax hconn hdisj h0A ⟨y, hyH, h1y⟩) id
    · by_cases hyC : Cmem cyc y
      · obtain ⟨t, rfl⟩ := hyC
        fin_cases t
        · exact (hne0 rfl).elim
        · exact (G.loopless.irrefl (cyc 1) h1y).elim
        · simp
        · exact (hno13 h1y).elim
        · exact (hU_indep (hmemU 1 (by decide)) (hmemU 4 (by decide))
            (G.ne_of_adj h1y) h1y).elim
        · exact (hno15 h1y).elim
        · exact (hno16 h1y).elim
        · exact (hU_indep (hmemU 1 (by decide)) (hmemU 7 (by decide))
            (G.ne_of_adj h1y) h1y).elim
        · exact (hno18 h1y).elim
      · exact (r3_len9_u1_no_off_nbr hmax hconn hdisj hHno hHne huniv0 hA halpha hyC hyH h1y).elim
  have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

end ProofGen.Conjecture199.BJLemmaVConeL9NoOff18
