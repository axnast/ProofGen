import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9NoOff18

/-!
# WOWII Conjecture 199 — **UNCONDITIONAL** Zero-`hsingle` Closure of `Cone G`, `r = 3, L = 9` (Module #193)

**COMPLETELY AND UNCONDITIONALLY CLOSES `Cone G`, `r = 3, L = 9`** for ALL graphs
(ZERO `hsingle` assumption, arbitrary off-cycle components of `G - (C ∪ H)`)!

1. **`no_cross_arc_42_cone`**: `IsEmpty (Arc G cyc H (cyc 4) (cyc 2))` (zero `hsingle`).
2. **`no_cross_arc_75_cone`**: `IsEmpty (Arc G cyc H (cyc 7) (cyc 5))` (mirror under `i ↦ -i`).
3. **`cone_r3_L9_impossible_multi`**: combines Modules #191 (`1↔5`, `4↔8`, `1↔8`),
   #192 (`no_off_nbr` on `1, 8`, `7↔2`), `no_cross_arc_42_cone`, `no_cross_arc_75_cone`,
   `no_arc_USucc_distinct`, `no_arc_WPred_distinct`, and `NotInK G` to prove `False`
   with **ZERO `hsingle` assumption**!

Combined with Module #190 (`r3_len8_false_multi`), **ALL `r = 3` short-segment
cases (`L = 6, 7, 8, 9`) of `Cone G` are now 100% unconditionally closed with zero `hsingle`!**

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL9ClosedMulti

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
open ProofGen.Conjecture199.BJLemmaVConeL9Arc
open ProofGen.Conjecture199.BJLemmaVConeL9NoOff18
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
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

/-- Helper: `0 — h — i1 — i2 — i3 — B — i4 — i5 — i6 — i7 — i8 — 0` has length `≥ 10`. -/
private theorem false_of_univ_zero_eight_arc_34 {G : SimpleGraph V}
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
    (B : Arc G cyc H (cyc i3) (cyc i4))
    (e45 : G.Adj (cyc i4) (cyc i5))
    (e56 : G.Adj (cyc i5) (cyc i6))
    (e67 : G.Adj (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8)) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro he; subst he; simp [List.nodup_cons] at hnodup)).symm
  let prefix1 : G.Walk (cyc i4) (cyc i3) :=
    Walk.cons e45 (Walk.cons e56 (Walk.cons e67 (Walk.cons e78 (Walk.cons h80
      (Walk.cons h0h (Walk.cons h1h (Walk.cons e12 (Walk.cons e23 Walk.nil))))))))
  let W : G.Walk (cyc i3) (cyc i3) := B.p.append prefix1
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have h0 : B.p.length = 0 := by omega
    have := hcyc (Walk.eq_of_length_eq_zero h0); subst this; simp [List.nodup_cons] at hnodup
  have hWlen : 10 ≤ W.length := by
    dsimp only [W, prefix1]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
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
    have hne_h : ∀ k : Fin 9, h ≠ cyc k := hdisj h hhH
    have hne_h' : ∀ k : Fin 9, cyc k ≠ h := fun k he => hdisj h hhH k he.symm
    have hpre_t : prefix1.support.tail =
        [cyc i5, cyc i6, cyc i7, cyc i8, cyc 0, h, cyc i1, cyc i2, cyc i3] := rfl
    have hpre_nd : prefix1.support.tail.Nodup := by
      rw [hpre_t]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨hne _ _ h56, hne _ _ h57, hne _ _ h58, hne _ _ (Ne.symm h05), hne_h' i5,
              hne _ _ (Ne.symm h15), hne _ _ (Ne.symm h25), hne _ _ (Ne.symm h35)⟩,
             ⟨hne _ _ h67, hne _ _ h68, hne _ _ (Ne.symm h06), hne_h' i6,
              hne _ _ (Ne.symm h16), hne _ _ (Ne.symm h26), hne _ _ (Ne.symm h36)⟩,
             ⟨hne _ _ h78, hne _ _ (Ne.symm h07), hne_h' i7,
              hne _ _ (Ne.symm h17), hne _ _ (Ne.symm h27), hne _ _ (Ne.symm h37)⟩,
             ⟨hne _ _ (Ne.symm h08), hne_h' i8,
              hne _ _ (Ne.symm h18), hne _ _ (Ne.symm h28), hne _ _ (Ne.symm h38)⟩,
             ⟨hne_h' 0, hne _ _ h01, hne _ _ h02, hne _ _ h03⟩,
             ⟨hne_h i1, hne_h i2, hne_h i3⟩,
             ⟨hne _ _ h12, hne _ _ h13⟩, hne _ _ h23, id⟩
    dsimp only [W]
    rw [Walk.support_append]
    have hcons : B.p.support = cyc i3 :: B.p.support.tail := (Walk.cons_tail_support B.p).symm
    rw [hcons, List.cons_append, List.tail_cons]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup.tail, hpre_nd, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    rw [hpre_t] at hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    have hmemB : x ∈ B.p.support := List.mem_of_mem_tail hx1
    rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i5, rfl⟩ with he | he
      · exact h35 (hcyc he).symm
      · exact h45 (hcyc he).symm
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i6, rfl⟩ with he | he
      · exact h36 (hcyc he).symm
      · exact h46 (hcyc he).symm
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i7, rfl⟩ with he | he
      · exact h37 (hcyc he).symm
      · exact h47 (hcyc he).symm
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i8, rfl⟩ with he | he
      · exact h38 (hcyc he).symm
      · exact h48 (hcyc he).symm
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨0, rfl⟩ with he | he
      · exact h03 (hcyc he)
      · exact h04 (hcyc he)
    · exact arc_mem_support_not_H hdisj B ⟨i3, rfl⟩ ⟨i4, rfl⟩ hmemB hhH
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i1, rfl⟩ with he | he
      · exact h13 (hcyc he)
      · exact h14 (hcyc he)
    · rcases arc_mem_support_Cmem_eq B hmemB ⟨i2, rfl⟩ with he | he
      · exact h23 (hcyc he)
      · exact h24 (hcyc he)
    · exact start_not_mem_tail B.isPath hx1
  exact false_of_closed_walk_len_ge_10 hmax W hWlen htail_nd

/-- Helper: `0 — h — i1 — A — i2 — i3 — i4 — i5 — i6 — B — i7 — i8 — 0`
for two internally disjoint `Arc`s `A` and `B`, length `≥ 10`. -/
private theorem false_of_univ_zero_two_arcs_12_67 {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    {h : V} (hhH : h ∈ H) (h0h : G.Adj (cyc 0) h)
    {i1 i2 i3 i4 i5 i6 i7 i8 : Fin 9}
    (hnodup : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)).Nodup)
    (h1h : G.Adj h (cyc i1))
    (A : Arc G cyc H (cyc i1) (cyc i2))
    (e23 : G.Adj (cyc i2) (cyc i3))
    (e34 : G.Adj (cyc i3) (cyc i4))
    (e45 : G.Adj (cyc i4) (cyc i5))
    (e56 : G.Adj (cyc i5) (cyc i6))
    (B : Arc G cyc H (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8))
    (hAB_disj : ∀ z ∈ A.p.support, z ∈ B.p.support → False) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro he; subst he; simp [List.nodup_cons] at hnodup)).symm
  let mid : G.Walk (cyc i2) (cyc i6) :=
    Walk.cons e23 (Walk.cons e34 (Walk.cons e45 (Walk.cons e56 Walk.nil)))
  let tail1 : G.Walk (cyc i7) (cyc i1) :=
    Walk.cons e78 (Walk.cons h80 (Walk.cons h0h (Walk.cons h1h Walk.nil)))
  let W : G.Walk (cyc i1) (cyc i1) := A.p.append (mid.append (B.p.append tail1))
  have hAlen : 1 ≤ A.p.length := by
    by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : A.p.length = 0))
    subst this; simp [List.nodup_cons] at hnodup
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0))
    subst this; simp [List.nodup_cons] at hnodup
  have hWlen : 10 ≤ W.length := by
    dsimp only [W, mid, tail1]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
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
    have hne_h : ∀ k : Fin 9, h ≠ cyc k := hdisj h hhH
    have hne_h' : ∀ k : Fin 9, cyc k ≠ h := fun k he => hdisj h hhH k he.symm
    have hmid_t : mid.support.tail = [cyc i3, cyc i4, cyc i5, cyc i6] := rfl
    have htail_t : tail1.support.tail = [cyc i8, cyc 0, h, cyc i1] := rfl
    have hBt_nd : (B.p.append tail1).support.Nodup := by
      rw [Walk.support_append]
      have htn : tail1.support.tail.Nodup := by
        rw [htail_t]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne _ _ (Ne.symm h08), hne_h' i8, hne _ _ (Ne.symm h18)⟩,
               ⟨hne_h' 0, hne _ _ h01⟩, hne_h i1, id⟩
      refine List.nodup_append.mpr ⟨B.isPath.support_nodup, htn, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      rw [htail_t] at hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hx1 ⟨i8, rfl⟩ with he | he
        · exact h68 (hcyc he).symm
        · exact h78 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hx1 ⟨0, rfl⟩ with he | he
        · exact h06 (hcyc he)
        · exact h07 (hcyc he)
      · exact arc_mem_support_not_H hdisj B ⟨i6, rfl⟩ ⟨i7, rfl⟩ hx1 hhH
      · rcases arc_mem_support_Cmem_eq B hx1 ⟨i1, rfl⟩ with he | he
        · exact h16 (hcyc he)
        · exact h17 (hcyc he)
    have hrest_nd : (mid.append (B.p.append tail1)).support.tail.Nodup := by
      rw [Walk.support_append]
      have hmc : mid.support = cyc i2 :: mid.support.tail := (Walk.cons_tail_support mid).symm
      rw [hmc, List.cons_append, List.tail_cons]
      have hmtn : mid.support.tail.Nodup := by
        rw [hmid_t]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne _ _ h34, hne _ _ h35, hne _ _ h36⟩, ⟨hne _ _ h45, hne _ _ h46⟩, hne _ _ h56, id⟩
      refine List.nodup_append.mpr ⟨hmtn, hBt_nd.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      rw [hmid_t] at hx1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      have hmemBt : x ∈ (B.p.append tail1).support := List.mem_of_mem_tail hx2
      rw [Walk.support_append] at hmemBt
      rcases List.mem_append.mp hmemBt with hB | hT
      · rcases hx1 with rfl | rfl | rfl | rfl
        · rcases arc_mem_support_Cmem_eq B hB ⟨i3, rfl⟩ with he | he
          · exact h36 (hcyc he)
          · exact h37 (hcyc he)
        · rcases arc_mem_support_Cmem_eq B hB ⟨i4, rfl⟩ with he | he
          · exact h46 (hcyc he)
          · exact h47 (hcyc he)
        · rcases arc_mem_support_Cmem_eq B hB ⟨i5, rfl⟩ with he | he
          · exact h56 (hcyc he)
          · exact h57 (hcyc he)
        · exact start_not_mem_tail (Walk.IsPath.mk' hBt_nd) hx2
      · rw [htail_t] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hT with he | he | he | he
        · exact h38 (hcyc he)
        · exact h03 (hcyc he).symm
        · exact hdisj h hhH i3 he.symm
        · exact h13 (hcyc he).symm
        · exact h48 (hcyc he)
        · exact h04 (hcyc he).symm
        · exact hdisj h hhH i4 he.symm
        · exact h14 (hcyc he).symm
        · exact h58 (hcyc he)
        · exact h05 (hcyc he).symm
        · exact hdisj h hhH i5 he.symm
        · exact h15 (hcyc he).symm
        · exact h68 (hcyc he)
        · exact h06 (hcyc he).symm
        · exact hdisj h hhH i6 he.symm
        · exact h16 (hcyc he).symm
    dsimp only [W]
    rw [Walk.support_append]
    have hAc : A.p.support = cyc i1 :: A.p.support.tail := (Walk.cons_tail_support A.p).symm
    rw [hAc, List.cons_append, List.tail_cons]
    refine List.nodup_append.mpr ⟨A.isPath.support_nodup.tail, hrest_nd, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hmemA : x ∈ A.p.support := List.mem_of_mem_tail hx1
    have hmc : mid.support = cyc i2 :: mid.support.tail := (Walk.cons_tail_support mid).symm
    rw [Walk.support_append, hmc, List.cons_append, List.tail_cons] at hx2
    rcases List.mem_append.mp hx2 with hm | hbt
    · rw [hmid_t] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rcases arc_mem_support_Cmem_eq A hmemA ⟨i3, rfl⟩ with he | he
        · exact h13 (hcyc he).symm
        · exact h23 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq A hmemA ⟨i4, rfl⟩ with he | he
        · exact h14 (hcyc he).symm
        · exact h24 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq A hmemA ⟨i5, rfl⟩ with he | he
        · exact h15 (hcyc he).symm
        · exact h25 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq A hmemA ⟨i6, rfl⟩ with he | he
        · exact h16 (hcyc he).symm
        · exact h26 (hcyc he).symm
    · have hmemBt : x ∈ (B.p.append tail1).support := List.mem_of_mem_tail hbt
      rw [Walk.support_append] at hmemBt
      rcases List.mem_append.mp hmemBt with hB | hT
      · exact hAB_disj x hmemA hB
      · rw [htail_t] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl
        · rcases arc_mem_support_Cmem_eq A hmemA ⟨i8, rfl⟩ with he | he
          · exact h18 (hcyc he).symm
          · exact h28 (hcyc he).symm
        · rcases arc_mem_support_Cmem_eq A hmemA ⟨0, rfl⟩ with he | he
          · exact h01 (hcyc he)
          · exact h02 (hcyc he)
        · exact arc_mem_support_not_H hdisj A ⟨i1, rfl⟩ ⟨i2, rfl⟩ hmemA hhH
        · exact start_not_mem_tail A.isPath hx1
  exact false_of_closed_walk_len_ge_10 hmax W hWlen htail_nd

/-- Helper: `0 — h — i1 — i2 — B — i3 — i4 — i5 — i6 — A — i7 — i8 — 0`
for two internally disjoint `Arc`s `B` and `A`, length `≥ 10`. -/
private theorem false_of_univ_zero_two_arcs_23_67 {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    {h : V} (hhH : h ∈ H) (h0h : G.Adj (cyc 0) h)
    {i1 i2 i3 i4 i5 i6 i7 i8 : Fin 9}
    (hnodup : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)).Nodup)
    (h1h : G.Adj h (cyc i1))
    (e12 : G.Adj (cyc i1) (cyc i2))
    (B : Arc G cyc H (cyc i2) (cyc i3))
    (e34 : G.Adj (cyc i3) (cyc i4))
    (e45 : G.Adj (cyc i4) (cyc i5))
    (e56 : G.Adj (cyc i5) (cyc i6))
    (A : Arc G cyc H (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8))
    (hAB_disj : ∀ z ∈ B.p.support, z ∈ A.p.support → False) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro he; subst he; simp [List.nodup_cons] at hnodup)).symm
  let mid : G.Walk (cyc i3) (cyc i6) :=
    Walk.cons e34 (Walk.cons e45 (Walk.cons e56 Walk.nil))
  let tail1 : G.Walk (cyc i7) (cyc i2) :=
    Walk.cons e78 (Walk.cons h80 (Walk.cons h0h (Walk.cons h1h (Walk.cons e12 Walk.nil))))
  let W : G.Walk (cyc i2) (cyc i2) := B.p.append (mid.append (A.p.append tail1))
  have hAlen : 1 ≤ A.p.length := by
    by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : A.p.length = 0))
    subst this; simp [List.nodup_cons] at hnodup
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt; have := hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0))
    subst this; simp [List.nodup_cons] at hnodup
  have hWlen : 10 ≤ W.length := by
    dsimp only [W, mid, tail1]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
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
    have hne_h : ∀ k : Fin 9, h ≠ cyc k := hdisj h hhH
    have hne_h' : ∀ k : Fin 9, cyc k ≠ h := fun k he => hdisj h hhH k he.symm
    have hmid_t : mid.support.tail = [cyc i4, cyc i5, cyc i6] := rfl
    have htail_t : tail1.support.tail = [cyc i8, cyc 0, h, cyc i1, cyc i2] := rfl
    have hAt_nd : (A.p.append tail1).support.Nodup := by
      rw [Walk.support_append]
      have htn : tail1.support.tail.Nodup := by
        rw [htail_t]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne _ _ (Ne.symm h08), hne_h' i8, hne _ _ (Ne.symm h18), hne _ _ (Ne.symm h28)⟩,
               ⟨hne_h' 0, hne _ _ h01, hne _ _ h02⟩,
               ⟨hne_h i1, hne_h i2⟩, hne _ _ h12, id⟩
      refine List.nodup_append.mpr ⟨A.isPath.support_nodup, htn, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      rw [htail_t] at hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl | rfl
      · rcases arc_mem_support_Cmem_eq A hx1 ⟨i8, rfl⟩ with he | he
        · exact h68 (hcyc he).symm
        · exact h78 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq A hx1 ⟨0, rfl⟩ with he | he
        · exact h06 (hcyc he)
        · exact h07 (hcyc he)
      · exact arc_mem_support_not_H hdisj A ⟨i6, rfl⟩ ⟨i7, rfl⟩ hx1 hhH
      · rcases arc_mem_support_Cmem_eq A hx1 ⟨i1, rfl⟩ with he | he
        · exact h16 (hcyc he)
        · exact h17 (hcyc he)
      · rcases arc_mem_support_Cmem_eq A hx1 ⟨i2, rfl⟩ with he | he
        · exact h26 (hcyc he)
        · exact h27 (hcyc he)
    have hrest_nd : (mid.append (A.p.append tail1)).support.tail.Nodup := by
      rw [Walk.support_append]
      have hmc : mid.support = cyc i3 :: mid.support.tail := (Walk.cons_tail_support mid).symm
      rw [hmc, List.cons_append, List.tail_cons]
      have hmtn : mid.support.tail.Nodup := by
        rw [hmid_t]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne _ _ h45, hne _ _ h46⟩, hne _ _ h56, id⟩
      refine List.nodup_append.mpr ⟨hmtn, hAt_nd.tail, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      rw [hmid_t] at hx1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      have hmemAt : x ∈ (A.p.append tail1).support := List.mem_of_mem_tail hx2
      rw [Walk.support_append] at hmemAt
      rcases List.mem_append.mp hmemAt with hA | hT
      · rcases hx1 with rfl | rfl | rfl
        · rcases arc_mem_support_Cmem_eq A hA ⟨i4, rfl⟩ with he | he
          · exact h46 (hcyc he)
          · exact h47 (hcyc he)
        · rcases arc_mem_support_Cmem_eq A hA ⟨i5, rfl⟩ with he | he
          · exact h56 (hcyc he)
          · exact h57 (hcyc he)
        · exact start_not_mem_tail (Walk.IsPath.mk' hAt_nd) hx2
      · rw [htail_t] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hx1 with rfl | rfl | rfl <;> rcases hT with he | he | he | he | he
        · exact h48 (hcyc he)
        · exact h04 (hcyc he).symm
        · exact hdisj h hhH i4 he.symm
        · exact h14 (hcyc he).symm
        · exact h24 (hcyc he).symm
        · exact h58 (hcyc he)
        · exact h05 (hcyc he).symm
        · exact hdisj h hhH i5 he.symm
        · exact h15 (hcyc he).symm
        · exact h25 (hcyc he).symm
        · exact h68 (hcyc he)
        · exact h06 (hcyc he).symm
        · exact hdisj h hhH i6 he.symm
        · exact h16 (hcyc he).symm
        · exact h26 (hcyc he).symm
    dsimp only [W]
    rw [Walk.support_append]
    have hBc : B.p.support = cyc i2 :: B.p.support.tail := (Walk.cons_tail_support B.p).symm
    rw [hBc, List.cons_append, List.tail_cons]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup.tail, hrest_nd, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hmemB : x ∈ B.p.support := List.mem_of_mem_tail hx1
    have hmc : mid.support = cyc i3 :: mid.support.tail := (Walk.cons_tail_support mid).symm
    rw [Walk.support_append, hmc, List.cons_append, List.tail_cons] at hx2
    rcases List.mem_append.mp hx2 with hm | hat
    · rw [hmid_t] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hmemB ⟨i4, rfl⟩ with he | he
        · exact h24 (hcyc he).symm
        · exact h34 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hmemB ⟨i5, rfl⟩ with he | he
        · exact h25 (hcyc he).symm
        · exact h35 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hmemB ⟨i6, rfl⟩ with he | he
        · exact h26 (hcyc he).symm
        · exact h36 (hcyc he).symm
    · have hmemAt : x ∈ (A.p.append tail1).support := List.mem_of_mem_tail hat
      rw [Walk.support_append] at hmemAt
      rcases List.mem_append.mp hmemAt with hA | hT
      · exact hAB_disj x hmemB hA
      · rw [htail_t] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · rcases arc_mem_support_Cmem_eq B hmemB ⟨i8, rfl⟩ with he | he
          · exact h28 (hcyc he).symm
          · exact h38 (hcyc he).symm
        · rcases arc_mem_support_Cmem_eq B hmemB ⟨0, rfl⟩ with he | he
          · exact h02 (hcyc he)
          · exact h03 (hcyc he)
        · exact arc_mem_support_not_H hdisj B ⟨i2, rfl⟩ ⟨i3, rfl⟩ hmemB hhH
        · rcases arc_mem_support_Cmem_eq B hmemB ⟨i1, rfl⟩ with he | he
          · exact h12 (hcyc he)
          · exact h13 (hcyc he)
        · exact start_not_mem_tail B.isPath hx1
  exact false_of_closed_walk_len_ge_10 hmax W hWlen htail_nd

/-- Clean version of `nonempty_arc_of_inter` assuming all 4 endpoints lie on `C`. -/
private theorem nonempty_arc_of_inter_C {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    {u v w x : Fin 9}
    (hcyc : Function.Injective cyc)
    (A : Arc G cyc H (cyc u) (cyc v)) (B : Arc G cyc H (cyc w) (cyc x))
    (hduw : u ≠ w) (hdux : u ≠ x) (hdvw : v ≠ w) (hdvx : v ≠ x)
    {z : V} (hzA : z ∈ A.p.support) (hzB : z ∈ B.p.support) :
    Nonempty (Arc G cyc H (cyc u) (cyc x)) := by
  have hz_notC : ¬ Cmem cyc z := by
    intro hzC
    rcases arc_mem_support_Cmem_eq A hzA hzC with rfl | rfl <;>
      rcases arc_mem_support_Cmem_eq B hzB hzC with h | h
    · exact hduw (hcyc h)
    · exact hdux (hcyc h)
    · exact hdvw (hcyc h)
    · exact hdvx (hcyc h)
  have hz_ne_v : z ≠ cyc v := fun h => hz_notC ⟨v, h.symm⟩
  have hz_ne_w : z ≠ cyc w := fun h => hz_notC ⟨w, h.symm⟩
  let p1 := A.p.takeUntil z hzA
  let p2 := B.p.dropUntil z hzB
  let q := (p1.append p2).toPath
  refine ⟨{ p := q.val, isPath := q.property, interior := ?_ }⟩
  intro y hy hyu hyx
  have h1 := Walk.support_toPath_subset (p1.append p2) hy
  rw [Walk.support_append] at h1
  rcases List.mem_append.mp h1 with hl | hr
  · have hyA : y ∈ A.p.support := Walk.support_takeUntil_subset A.p hzA hl
    have hyv : y ≠ cyc v := by
      intro he; subst he
      have hnd := A.isPath.support_nodup
      have hsp := Walk.take_spec A.p hzA
      rw [← hsp, Walk.support_append] at hnd
      have hv_in : cyc v ∈ (A.p.dropUntil z hzA).support := Walk.end_mem_support _
      have hv_tail : cyc v ∈ (A.p.dropUntil z hzA).support.tail := by
        have hcons := (Walk.cons_tail_support (A.p.dropUntil z hzA)).symm
        rw [hcons] at hv_in
        exact (List.mem_cons.mp hv_in).resolve_left hz_ne_v.symm
      exact (List.nodup_append.mp hnd).2.2 _ hl _ hv_tail rfl
    exact A.interior y hyA hyu hyv
  · have hyB : y ∈ B.p.support :=
      Walk.support_dropUntil_subset B.p hzB (List.mem_of_mem_tail hr)
    have hyw : y ≠ cyc w := by
      intro he; subst he
      have hnd := B.isPath.support_nodup
      have hsp := Walk.take_spec B.p hzB
      rw [← hsp, Walk.support_append] at hnd
      have hw_in : cyc w ∈ (B.p.takeUntil z hzB).support := Walk.start_mem_support _
      exact (List.nodup_append.mp hnd).2.2 _ hw_in _ hr rfl
    exact B.interior y hyB hyw hyx

/-- **Generic clean `Arc` extraction:**
Given a simple walk `q : cyc s → cyc t` in `G - {cyc 0, cyc 6}` where `cyc s ∈ S`
and `cyc t ∉ S` (with `S = {cyc 7, cyc 8}`), extract an `Arc G cyc H (cyc p) (cyc t')`
with `p ∈ {7, 8}` and `t' ∈ {1, 2, 3, 4, 5}`! -/
private theorem exists_arc_out_of_78 {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    ∃ (p t : Fin 9), (p = 7 ∨ p = 8) ∧ t ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9)) ∧
      Nonempty (Arc G cyc H (cyc p) (cyc t)) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  let S06 : Finset V := {cyc 0, cyc 6}
  have h7_notS : cyc 7 ∉ S06 := by
    simp [S06, hcyc.ne (by decide : (7 : Fin 9) ≠ 0), hcyc.ne (by decide : (7 : Fin 9) ≠ 6)]
  have h1_notS : cyc 1 ∉ S06 := by
    simp [S06, hcyc.ne (by decide : (1 : Fin 9) ≠ 0), hcyc.ne (by decide : (1 : Fin 9) ≠ 6)]
  obtain ⟨w0⟩ := hconn_m06 ⟨cyc 7, h7_notS⟩ ⟨cyc 1, h1_notS⟩
  have hmap : ∀ {u v : {x : V // x ∈ (S06 : Set V)ᶜ}}
      (q : (G.induce ((S06 : Set V)ᶜ)).Walk u v),
      ∀ z ∈ (q.map (Embedding.induce (G := G) _).toHom).support,
        z ≠ cyc 0 ∧ z ≠ cyc 6 := by
    intro u v q
    induction q with
    | nil =>
      rename_i a; intro z hz
      simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz; subst hz
      have := a.property
      simp only [S06, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at this; exact this
    | @cons a _ _ _ _ ih =>
      intro z hz
      simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
      rcases hz with he | hr
      · have hp := a.property
        simp only [S06, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hp
        rw [he]; exact hp
      · exact ih z hr
  -- First, from any simple path `q : u → cyc 1` avoiding `{0, 6}` with `u ∈ {7, 8}`,
  -- strong induction on `q.length` finds a suffix starting in `{7, 8}` whose tail avoids `{7, 8}`!
  have hlast_78 : ∀ (n : ℕ) {u : V} (q : G.Walk u (cyc 1)),
      q.length ≤ n → q.IsPath →
      (∀ z ∈ q.support, z ≠ cyc 0 ∧ z ≠ cyc 6) →
      (u = cyc 7 ∨ u = cyc 8) →
      ∃ (p : Fin 9) (y : V) (rest : G.Walk y (cyc 1)),
        (p = 7 ∨ p = 8) ∧ G.Adj (cyc p) y ∧ rest.IsPath ∧
        (∀ z ∈ rest.support, z ≠ cyc 0 ∧ z ≠ cyc 6 ∧ z ≠ cyc 7 ∧ z ≠ cyc 8) := by
    intro n
    induction n with
    | zero =>
      intro u q hlen _ _ hu
      have h0 : q.length = 0 := by omega
      have : u = cyc 1 := Walk.eq_of_length_eq_zero h0
      rcases hu with h | h <;> exact absurd (hcyc (this.symm.trans h)) (by decide)
    | succ k ih =>
      intro u q hlen hq hav hu
      cases q with
      | nil =>
        rcases hu with h | h <;> exact absurd (hcyc h) (by decide)
      | cons hadj rest =>
        rename_i y
        have hrest_p : rest.IsPath := ((Walk.cons_isPath_iff hadj rest).mp hq).1
        have hrest_av : ∀ z ∈ rest.support, z ≠ cyc 0 ∧ z ≠ cyc 6 :=
          fun z hz => hav z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
        have hrest_len : rest.length ≤ k := by simp only [Walk.length_cons] at hlen; omega
        by_cases hh : cyc 7 ∈ rest.support ∨ cyc 8 ∈ rest.support
        · -- Jump to whichever of `cyc 7, cyc 8` lies in `rest` via `dropUntil`!
          have hjump : ∃ (w : V) (hw : w ∈ rest.support), w = cyc 7 ∨ w = cyc 8 := by
            rcases hh with h7 | h8
            · exact ⟨cyc 7, h7, Or.inl rfl⟩
            · exact ⟨cyc 8, h8, Or.inr rfl⟩
          obtain ⟨w, hw, hw78⟩ := hjump
          let r' := rest.dropUntil w hw
          have hr'_len : r'.length ≤ k := by
            have := congrArg Walk.length (Walk.take_spec rest hw)
            rw [Walk.length_append] at this
            dsimp only [r']; omega
          have hr'_p : r'.IsPath := hrest_p.dropUntil hw
          have hr'_av : ∀ z ∈ r'.support, z ≠ cyc 0 ∧ z ≠ cyc 6 :=
            fun z hz => hrest_av z (Walk.support_dropUntil_subset_support rest hw hz)
          exact ih r' hr'_len hr'_p hr'_av hw78
        · push Not at hh
          obtain ⟨p, hp78, hup⟩ : ∃ p : Fin 9, (p = 7 ∨ p = 8) ∧ u = cyc p := by
            rcases hu with h | h
            · exact ⟨7, Or.inl rfl, h⟩
            · exact ⟨8, Or.inr rfl, h⟩
          exact ⟨p, y, rest, hp78, hup ▸ hadj, hrest_p,
            fun z hz => ⟨(hrest_av z hz).1, (hrest_av z hz).2,
              fun he => hh.1 (he ▸ hz), fun he => hh.2 (he ▸ hz)⟩⟩
  let pG : G.Walk (cyc 7) (cyc 1) :=
    w0.toPath.val.map (Embedding.induce (G := G) _).toHom
  have hpG_p : pG.IsPath := w0.toPath.property.map (Embedding.induce (G := G) _).injective
  have hpG_av : ∀ z ∈ pG.support, z ≠ cyc 0 ∧ z ≠ cyc 6 := hmap w0.toPath.val
  obtain ⟨p, y, rest, hp78, hpy, hrest_p, hrest_av4⟩ :=
    hlast_78 pG.length pG le_rfl hpG_p hpG_av (Or.inl rfl)
  by_cases hyH : y ∈ H
  · rcases hp78 with rfl | rfl
    · exact absurd (false_of_att_consec hmax hconn hdisj h6A ⟨y, hyH, hpy⟩) id
    · exact absurd (false_of_att_consec hmax hconn hdisj ⟨y, hyH, hpy⟩
        (by rw [show cSucc (8 : Fin 9) = 0 by decide]; exact h0A)) id
  · have hfirst_C : ∀ {a b : V} (r : G.Walk a b), b = cyc 1 → r.IsPath →
        a ∉ H → (∀ z ∈ r.support, z ≠ cyc 0 ∧ z ≠ cyc 6 ∧ z ≠ cyc 7 ∧ z ≠ cyc 8) →
        ∃ (t : Fin 9) (r0 : G.Walk a (cyc t)),
          t ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9)) ∧ r0.IsPath ∧
          (∀ z ∈ r0.support, z ∈ r.support) ∧
          (∀ z ∈ r0.support, z ≠ cyc t → ¬ Cmem cyc z ∧ z ∉ H) := by
      intro a b r
      induction r with
      | nil =>
        intro hb _ _ _
        subst hb
        exact ⟨1, Walk.nil, by decide, Walk.IsPath.nil, fun _ h => h,
          fun z hz hne => by simp at hz; exact absurd hz hne⟩
      | cons h1 r1 ihr =>
        rename_i a1 b1 _
        intro hb hr ha1H hr_av
        by_cases ha1C : Cmem cyc a1
        · obtain ⟨t, ht⟩ := ha1C
          have hne := hr_av a1 (Walk.start_mem_support _)
          have ht15 : t ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9)) := by
            fin_cases t
            · exact absurd ht.symm hne.1
            · decide
            · decide
            · decide
            · decide
            · decide
            · exact absurd ht.symm hne.2.1
            · exact absurd ht.symm hne.2.2.1
            · exact absurd ht.symm hne.2.2.2
          exact ⟨t, Walk.nil.copy rfl ht.symm, ht15, by rw [Walk.isPath_copy]; exact Walk.IsPath.nil,
            fun z hz => by
              rw [Walk.support_copy] at hz
              simp only [Walk.support_nil, List.mem_singleton] at hz
              subst hz; exact Walk.start_mem_support _,
            fun z hz hne => by
              rw [Walk.support_copy] at hz
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact absurd (hz.trans ht.symm) hne⟩
        · by_cases hb1H : b1 ∈ H
          · obtain ⟨k, hk⟩ := hHno b1 hb1H a1 ha1H h1.symm
            exact (ha1C ⟨k, hk⟩).elim
          · have hr1_p : r1.IsPath := ((Walk.cons_isPath_iff h1 r1).mp hr).1
            have hr1_av : ∀ z ∈ r1.support, z ≠ cyc 0 ∧ z ≠ cyc 6 ∧ z ≠ cyc 7 ∧ z ≠ cyc 8 :=
              fun z hz => hr_av z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
            obtain ⟨t, r0, ht15, hr0_p, hr0_sub, hr0_clean⟩ := ihr hb hr1_p hb1H hr1_av
            have ha1_not : a1 ∉ r0.support := fun hm =>
              ((Walk.cons_isPath_iff h1 r1).mp hr).2 (hr0_sub a1 hm)
            refine ⟨t, Walk.cons h1 r0, ht15, Walk.IsPath.cons hr0_p ha1_not, ?_, ?_⟩
            · intro z hz
              rw [Walk.support_cons] at hz ⊢
              rcases List.mem_cons.mp hz with rfl | h
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hr0_sub z h)
            · intro z hz hzt
              rw [Walk.support_cons] at hz
              rcases List.mem_cons.mp hz with rfl | h
              · exact ⟨ha1C, ha1H⟩
              · exact hr0_clean z h hzt
    obtain ⟨t, r0, ht15, hr0_p, hr0_sub, hr0_clean⟩ := hfirst_C rest rfl hrest_p hyH hrest_av4
    have hnot_p : cyc p ∉ r0.support := fun hm => by
      have h := hrest_av4 (cyc p) (hr0_sub (cyc p) hm)
      rcases hp78 with rfl | rfl
      · exact h.2.2.1 rfl
      · exact h.2.2.2 rfl
    exact ⟨p, t, hp78, ht15, ⟨{
      p := Walk.cons hpy r0
      isPath := Walk.IsPath.cons hr0_p hnot_p
      interior := fun z hz hzp hzt => by
        rw [Walk.support_cons] at hz
        exact hr0_clean z ((List.mem_cons.mp hz).resolve_left hzp) hzt }⟩⟩

/-- **Zero-`hsingle` kill of `Arc 4 → 2` in `Cone G`, `r = 3, L = 9` (Module #193).** -/
theorem no_cross_arc_42_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    IsEmpty (Arc G cyc H (cyc 4) (cyc 2)) := by
  refine ⟨fun B => ?_⟩
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have ⟨h3, hh3H, h3h⟩ := h3A
  have hno15 := no_cross_arc_15_cone hmax hconn hdisj huniv0 h3A h6A
  have hno48 := no_cross_arc_48_cone hmax hconn hdisj huniv0 h3A h6A
  have hno18 := no_cross_arc_18_cone hmax hconn hdisj huniv0 h3A h6A
  have hno72 := no_cross_arc_72_cone hmax hconn hdisj hHno hHne huniv0 hunivH hA halpha hdeg2_1
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hB : (AttSet G cyc H).image (@cSucc 9) = ({1, 4, 7} : Finset (Fin 9)) := by rw [hA]; decide
  have hC : (AttSet G cyc H).image (@cPred 9) = ({8, 2, 5} : Finset (Fin 9)) := by rw [hA]; decide
  have hmemU : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) → cyc k ∈ USucc G cyc H := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k : Fin 9, k ∈ ({8, 2, 5} : Finset (Fin 9)) → cyc k ∈ WPred G cyc H := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hk)
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  -- Step 1: `1 ~ 3` ⇒ `0 - h3 - 3 - 1 - 2 - B.symm - 4 - 5 - 6 - 7 - 8 - 0`.
  have hno13 : ¬ G.Adj (cyc 1) (cyc 3) := fun h13 =>
    false_of_univ_zero_eight_arc_34 hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 1) (i3 := 2) (i4 := 4) (i5 := 5) (i6 := 6) (i7 := 7) (i8 := 8)
      (by decide) h3h.symm h13.symm (hcyc_adj 1) B.symm (hcyc_adj 4) (hcyc_adj 5)
      (hcyc_adj 6) (hcyc_adj 7)
  -- Step 2: `8 ~ 3` ⇒ `0 - h3 - 3 - 8 - 7 - 6 - 5 - 4 - B - 2 - 1 - 0`.
  have hno83 : ¬ G.Adj (cyc 8) (cyc 3) := fun h83 =>
    false_of_univ_zero_eight_arc hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 8) (i3 := 7) (i4 := 6) (i5 := 5) (i6 := 4) (i7 := 2) (i8 := 1)
      (by decide) h3h.symm h83.symm (hcyc_adj 7).symm (hcyc_adj 6).symm (hcyc_adj 5).symm
      (hcyc_adj 4).symm B (hcyc_adj 1).symm
  -- Step 3: `deg_{G - {0}}(1) ≥ 2` + `no_off_nbr` forces `1 ~ 6`.
  have h16 : G.Adj (cyc 1) (cyc 6) := by
    by_contra hno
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
          · exact (hU_indep (hmemU 1 (by decide)) (hmemU 4 (by decide)) (G.ne_of_adj h1y) h1y).elim
          · exact (hno15.false (Arc.of_adj h1y)).elim
          · exact (hno h1y).elim
          · exact (hU_indep (hmemU 1 (by decide)) (hmemU 7 (by decide)) (G.ne_of_adj h1y) h1y).elim
          · exact (hno18.false (Arc.of_adj h1y)).elim
        · exact (r3_len9_u1_no_off_nbr hmax hconn hdisj hHno hHne huniv0 hA halpha hyC hyH h1y).elim
    have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Step 4: `deg_{G - {0}}(8) ≥ 2` + `no_off_nbr` forces `8 ~ 6`.
  have h86 : G.Adj (cyc 8) (cyc 6) := by
    by_contra hno
    obtain ⟨S, hScard, hS⟩ := hdeg2_8
    have hsub : S ⊆ ({cyc 7} : Finset V) := by
      intro y hy
      obtain ⟨hne0, h8y⟩ := hS y hy
      by_cases hyH : y ∈ H
      · exact absurd (false_of_att_consec hmax hconn hdisj ⟨y, hyH, h8y⟩
          (by rw [show cSucc (8 : Fin 9) = 0 by decide]; exact h0A)) id
      · by_cases hyC : Cmem cyc y
        · obtain ⟨t, rfl⟩ := hyC
          fin_cases t
          · exact (hne0 rfl).elim
          · exact (hno18.false (Arc.of_adj h8y.symm)).elim
          · exact (hW_indep (hmemW 8 (by decide)) (hmemW 2 (by decide)) (G.ne_of_adj h8y) h8y).elim
          · exact (hno83 h8y).elim
          · exact (hno48.false (Arc.of_adj h8y.symm)).elim
          · exact (hW_indep (hmemW 8 (by decide)) (hmemW 5 (by decide)) (G.ne_of_adj h8y) h8y).elim
          · exact (hno h8y).elim
          · simp
          · exact (G.loopless.irrefl (cyc 8) h8y).elim
        · exact (r3_len9_w8_no_off_nbr hmax hconn hdisj hHno hHne huniv0 hA halpha hyC hyH h8y).elim
    have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Step 5: Connectivity of `G - {0, 6}` gives `Arc p → t` (`p ∈ {7, 8}`, `t ∈ {1..5}`).
  obtain ⟨p, t, hp78, ht15, ⟨A⟩⟩ :=
    exists_arc_out_of_78 hmax hconn hdisj hHno hA hconn_m06
  rcases hp78 with rfl | rfl
  · -- `p = 7`
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by fin_cases t <;> simp_all
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl
    · exact no_arc_USucc_distinct hmax hconn hdisj (by decide : (6 : Fin 9) ≠ 0) h6A h0A
        (by simpa [show cSucc (6 : Fin 9) = 7 by decide, show cSucc (0 : Fin 9) = 1 by decide] using A)
    · exact hno72.false A
    · -- `t = 3`: `0 - h3 - 3 - A.symm - 7 - 8 - 6 - 5 - 4 - B - 2 - 1 - 0`
      by_cases hdisjAB : ∀ z ∈ A.symm.p.support, z ∈ B.p.support → False
      · exact false_of_univ_zero_two_arcs_12_67 hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
          (i1 := 3) (i2 := 7) (i3 := 8) (i4 := 6) (i5 := 5) (i6 := 4) (i7 := 2) (i8 := 1)
          (by decide) h3h.symm A.symm (hcyc_adj 7) h86 (hcyc_adj 5).symm (hcyc_adj 4).symm
          B (hcyc_adj 1).symm hdisjAB
      · push Not at hdisjAB
        obtain ⟨z, hzA, hzB, _⟩ := hdisjAB
        have hzA' : z ∈ A.p.support := by simpa [Arc.symm, Walk.support_reverse] using hzA
        exact (hno72.false (Classical.choice (nonempty_arc_of_inter_C hcyc A B
          (by decide) (by decide) (by decide) (by decide) hzA' hzB)))
    · exact no_arc_USucc_distinct hmax hconn hdisj (by decide : (6 : Fin 9) ≠ 3) h6A h3A
        (by simpa [show cSucc (6 : Fin 9) = 7 by decide, show cSucc (3 : Fin 9) = 4 by decide] using A)
    · -- `t = 5`: `0 - h3 - 3 - 4 - B - 2 - 1 - 6 - 5 - A.symm - 7 - 8 - 0`
      by_cases hdisjBA : ∀ z ∈ B.p.support, z ∈ A.symm.p.support → False
      · exact false_of_univ_zero_two_arcs_23_67 hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
          (i1 := 3) (i2 := 4) (i3 := 2) (i4 := 1) (i5 := 6) (i6 := 5) (i7 := 7) (i8 := 8)
          (by decide) h3h.symm (hcyc_adj 3) B (hcyc_adj 1).symm h16 (hcyc_adj 5).symm
          A.symm (hcyc_adj 7) hdisjBA
      · push Not at hdisjBA
        obtain ⟨z, hzB, hzA⟩ := hdisjBA
        have hzA' : z ∈ A.p.support := by simpa [Arc.symm, Walk.support_reverse] using hzA
        exact (hno72.false (Classical.choice (nonempty_arc_of_inter_C hcyc A B
          (by decide) (by decide) (by decide) (by decide) hzA' hzB)))
  · -- `p = 8`: all 5 targets forbidden!
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by fin_cases t <;> simp_all
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl
    · exact hno18.false A.symm
    · exact no_arc_WPred_distinct hmax hconn hdisj (by decide : (0 : Fin 9) ≠ 3) h0A h3A
        (by simpa [show cPred (0 : Fin 9) = 8 by decide, show cPred (3 : Fin 9) = 2 by decide] using A)
    · -- `t = 3`: `Arc 8 → 3`
      have hfirst83 : ∀ {u v : V} (q : G.Walk u v), u = cyc 8 → v = cyc 3 →
          (∀ z ∈ q.support, z ≠ cyc 8 → z ≠ cyc 3 → ¬ Cmem cyc z ∧ z ∉ H) → False := by
        intro u v q hu hv hint
        cases q with
        | nil => exact absurd (hcyc (hu.symm.trans hv)) (by decide)
        | cons hadj rest =>
          rename_i y
          have hy_mem : y ∈ (Walk.cons hadj rest).support := by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
          by_cases hyC : Cmem cyc y
          · by_cases hy8 : y = cyc 8
            · exact G.loopless.irrefl _ (hu ▸ hy8 ▸ hadj)
            · have hy3 : y = cyc 3 := by
                by_contra hy3; exact (hint y hy_mem hy8 hy3).1 hyC
              exact hno83 (hu ▸ hy3 ▸ hadj)
          · have hyH : y ∉ H := (hint y hy_mem (fun h => hyC ⟨8, h.symm⟩) (fun h => hyC ⟨3, h.symm⟩)).2
            exact r3_len9_w8_no_off_nbr hmax hconn hdisj hHno hHne huniv0 hA halpha hyC hyH (hu ▸ hadj)
      exact hfirst83 A.p rfl rfl A.interior
    · exact hno48.false A.symm
    · exact no_arc_WPred_distinct hmax hconn hdisj (by decide : (0 : Fin 9) ≠ 6) h0A h6A
        (by simpa [show cPred (0 : Fin 9) = 8 by decide, show cPred (6 : Fin 9) = 5 by decide] using A)

/-- **Zero-`hsingle` mirror: `IsEmpty (Arc G cyc H (cyc 7) (cyc 5))` (Module #193).** -/
theorem no_cross_arc_75_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m03 : (G.induce (({cyc 0, cyc 3} : Finset V) : Set V)ᶜ).Connected) :
    IsEmpty (Arc G cyc H (cyc 7) (cyc 5)) := by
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
  have halpha' : AlphaLe G ((AttSet G cyc' H).card + 1) := by rw [hA', ← hA]; exact halpha
  have hdeg2_1' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 1) y := by
    simpa [cyc', show (-0 : Fin 9) = 0 by decide, show (-1 : Fin 9) = 8 by decide] using hdeg2_8
  have hdeg2_8' : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc' 0 ∧ G.Adj (cyc' 8) y := by
    simpa [cyc', show (-0 : Fin 9) = 0 by decide, show (-8 : Fin 9) = 1 by decide] using hdeg2_1
  have hconn_m06' : (G.induce (({cyc' 0, cyc' 6} : Finset V) : Set V)ᶜ).Connected := by
    change (G.induce (({cyc (-0), cyc (-6)} : Finset V) : Set V)ᶜ).Connected
    rw [show (-0 : Fin 9) = 0 by decide, show (-6 : Fin 9) = 3 by decide]
    exact hconn_m03
  refine ⟨fun B => ?_⟩
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨i, hi⟩ => ⟨-i, hi⟩, fun ⟨i, hi⟩ => ⟨-i, by simpa [cyc'] using hi⟩⟩
  let B' : Arc G cyc' H (cyc' 4) (cyc' 2) :=
    { p := B.symm.p.copy (by simp [cyc', show (-4 : Fin 9) = 5 by decide])
                         (by simp [cyc', show (-2 : Fin 9) = 7 by decide])
      isPath := by rw [Walk.isPath_copy]; exact B.symm.isPath
      interior := fun z hz h4 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.symm.interior z hz (by simpa [cyc', show (-4 : Fin 9) = 5 by decide] using h4)
                                       (by simpa [cyc', show (-2 : Fin 9) = 7 by decide] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  exact (no_cross_arc_42_cone hmax' hconn hdisj' hHno' hHne huniv0' hunivH' hA' halpha'
    hdeg2_1' hdeg2_8' hconn_m06').false B'

/-- **COMPLETE UNCONDITIONAL, ZERO-`hsingle` CLOSURE OF `Cone G`, `r = 3, L = 9` (Module #193):**
For ANY graph with universal `cyc 0` (`huniv0`, `hunivH`), `A = {0, 3, 6}`,
`AlphaLe G 4`, `NotInK G`, `deg_{G - {0}} ≥ 2` on `{1, 8}`, and
`G - {0, 3}`, `G - {0, 6}` connected — **with arbitrary off-cycle components of
`G - (C ∪ H)`** — a contradiction follows unconditionally! -/
theorem cone_r3_L9_impossible_multi {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin 9, cyc i = y)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (htough : NotInK G)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y)
    (hdeg2_8 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 8) y)
    (hconn_m03 : (G.induce (({cyc 0, cyc 3} : Finset V) : Set V)ᶜ).Connected)
    (hconn_m06 : (G.induce (({cyc 0, cyc 6} : Finset V) : Set V)ᶜ).Connected) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have hno15 := no_cross_arc_15_cone hmax hconn hdisj huniv0 h3A h6A
  have hno48 := no_cross_arc_48_cone hmax hconn hdisj huniv0 h3A h6A
  have hno18 := no_cross_arc_18_cone hmax hconn hdisj huniv0 h3A h6A
  have hno72 := no_cross_arc_72_cone hmax hconn hdisj hHno hHne huniv0 hunivH hA halpha hdeg2_1
  have hno42 := no_cross_arc_42_cone hmax hconn hdisj hHno hHne huniv0 hunivH hA halpha
    hdeg2_1 hdeg2_8 hconn_m06
  have hno75 := no_cross_arc_75_cone hmax hconn hdisj hHno hHne huniv0 hunivH hA halpha
    hdeg2_1 hdeg2_8 hconn_m03
  -- Helper: NO `Arc` exists between distinct segments `{1,2}`, `{4,5}`, `{7,8}`!
  have hno_cross_arc : ∀ (a b : Fin 9),
      (a ∈ ({1, 2} : Finset (Fin 9)) ∧ b ∈ ({4, 5, 7, 8} : Finset (Fin 9))) ∨
      (a ∈ ({4, 5} : Finset (Fin 9)) ∧ b ∈ ({1, 2, 7, 8} : Finset (Fin 9))) ∨
      (a ∈ ({7, 8} : Finset (Fin 9)) ∧ b ∈ ({1, 2, 4, 5} : Finset (Fin 9))) →
      IsEmpty (Arc G cyc H (cyc a) (cyc b)) := by
    intro a b hseg
    have hnoU : ∀ i j : Fin 9, i ≠ j → AttIdx G cyc H i → AttIdx G cyc H j →
        IsEmpty (Arc G cyc H (cyc (cSucc i)) (cyc (cSucc j))) :=
      fun _ _ hne hi hj => ⟨fun B => no_arc_USucc_distinct hmax hconn hdisj hne hi hj B⟩
    have hnoW : ∀ i j : Fin 9, i ≠ j → AttIdx G cyc H i → AttIdx G cyc H j →
        IsEmpty (Arc G cyc H (cyc (cPred i)) (cyc (cPred j))) :=
      fun _ _ hne hi hj => ⟨fun B => no_arc_WPred_distinct hmax hconn hdisj hne hi hj B⟩
    rcases hseg with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · fin_cases a <;> (try exact absurd ha (by decide)) <;>
      fin_cases b <;> (try exact absurd hb (by decide))
      · exact hnoU 0 3 (by decide) h0A h3A
      · exact hno15
      · exact hnoU 0 6 (by decide) h0A h6A
      · exact hno18
      · exact ⟨fun B => hno42.false B.symm⟩
      · exact hnoW 3 6 (by decide) h3A h6A
      · exact ⟨fun B => hno72.false B.symm⟩
      · exact hnoW 3 0 (by decide) h3A h0A
    · fin_cases a <;> (try exact absurd ha (by decide)) <;>
      fin_cases b <;> (try exact absurd hb (by decide))
      · exact hnoU 3 0 (by decide) h3A h0A
      · exact hno42
      · exact hnoU 3 6 (by decide) h3A h6A
      · exact hno48
      · exact ⟨fun B => hno15.false B.symm⟩
      · exact hnoW 6 3 (by decide) h6A h3A
      · exact ⟨fun B => hno75.false B.symm⟩
      · exact hnoW 6 0 (by decide) h6A h0A
    · fin_cases a <;> (try exact absurd ha (by decide)) <;>
      fin_cases b <;> (try exact absurd hb (by decide))
      · exact hnoU 6 0 (by decide) h6A h0A
      · exact hno72
      · exact hnoU 6 3 (by decide) h6A h3A
      · exact hno75
      · exact ⟨fun B => hno18.false B.symm⟩
      · exact hnoW 0 3 (by decide) h0A h3A
      · exact ⟨fun B => hno48.false B.symm⟩
      · exact hnoW 0 6 (by decide) h0A h6A
  -- Now prove `G - Vset` separates `{h0, cyc 1, cyc 4, cyc 7}` into 4 distinct components!
  let Vset : Finset V := Vatt G cyc H
  have hV_eq : Vset = ({cyc 0, cyc 3, cyc 6} : Finset V) := by
    ext y; rw [mem_Vatt]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hm : i ∈ ({0, 3, 6} : Finset (Fin 9)) := hA ▸ mem_AttSet.mpr hi
      fin_cases i <;> simp_all
    · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, h0A, rfl⟩
      · exact ⟨3, h3A, rfl⟩
      · exact ⟨6, h6A, rfl⟩
  have hno_walk_seg : ∀ (p q : Fin 9),
      (p = 1 ∧ q = 2) ∨ (p = 4 ∧ q = 5) ∨ (p = 7 ∧ q = 8) →
      ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b →
      a.val = cyc p → b.val ∉ H →
      (∀ t : Fin 9, t ≠ p → t ≠ q → b.val ≠ cyc t) := by
    intro p q hpq a b w ha hbH t htp htq hbt
    have hnotV_map : ∀ {u v : {x : V // x ∈ (Vset : Set V)ᶜ}}
        (r : (G.induce ((Vset : Set V)ᶜ)).Walk u v),
        ∀ z ∈ (r.map (Embedding.induce (G := G) _).toHom).support, z ∉ Vset := by
      intro u v r
      induction r with
      | nil =>
        rename_i x; intro z hz
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ x.property
      | @cons x _ _ _ _ ih =>
        intro z hz
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
        rcases hz with he | hr
        · rw [he]; exact x.property
        · exact ih z hr
    let qG : G.Walk (cyc p) (cyc t) :=
      (w.toPath.val.map (Embedding.induce (G := G) _).toHom).copy
        (by simpa using ha) (by simpa using hbt)
    have hqG_p : qG.IsPath :=
      (Walk.isPath_copy _ _ _).mpr (w.toPath.property.map (Embedding.induce (G := G) _).injective)
    have hqG_notV : ∀ z ∈ qG.support, z ∉ Vset := fun z hz => by
      have hz' : z ∈ (w.toPath.val.map (Embedding.induce (G := G) _).toHom).support := by
        dsimp only [qG] at hz
        rwa [Walk.support_copy] at hz
      exact hnotV_map w.toPath.val z hz'
    -- Walk `qG` from `cyc p` to `cyc t` (`t ∉ {0,3,6,p,q}`) avoids `Vset` and cannot hit `H`!
    -- Therefore taking the LAST vertex in `{cyc p, cyc q}` and FIRST hit on `C \ {p, q}` yields a forbidden `Arc`!
    have ht_notA : t ≠ 0 ∧ t ≠ 3 ∧ t ≠ 6 := by
      have hb_notV : cyc t ∉ Vset := hbt ▸ b.property
      rw [hV_eq] at hb_notV
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_notV
      exact ⟨fun h => hb_notV.1 (congrArg cyc h),
             fun h => hb_notV.2.1 (congrArg cyc h),
             fun h => hb_notV.2.2 (congrArg cyc h)⟩
    have hno_hit_H : ∀ {x y : V} (r : G.Walk x y),
        (∀ z ∈ r.support, z ∉ Vset) →
        x ∉ H → ∀ z ∈ r.support, z ∉ H := by
      intro x y r
      induction r with
      | nil =>
        intro _ hxH z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hxH
      | cons hadj r1 ih =>
        rename_i x1 y1 _
        intro hr_notV hx1H z hz
        rw [Walk.support_cons] at hz
        have hy1H : y1 ∉ H := fun hh => by
          obtain ⟨k, hk⟩ := hHno y1 hh x1 hx1H hadj.symm
          exact hr_notV (cyc k) (by rw [hk]; exact Walk.start_mem_support _)
            (mem_Vatt.mpr ⟨k, ⟨y1, hh, hk ▸ hadj⟩, rfl⟩)
        rcases List.mem_cons.mp hz with rfl | h
        · exact hx1H
        · exact ih (fun w hw => hr_notV w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)) hy1H z h
    have hqG_notH : ∀ z ∈ qG.support, z ∉ H :=
      hno_hit_H qG hqG_notV (fun hh => hdisj _ hh p rfl)
    have hlast_pq : ∀ (n : ℕ) {u : V} (r : G.Walk u (cyc t)),
        r.length ≤ n → r.IsPath → (∀ z ∈ r.support, z ∉ H) →
        (∀ z ∈ r.support, z ∉ Vset) → (u = cyc p ∨ u = cyc q) →
        ∃ (p' t' : Fin 9), (p' = p ∨ p' = q) ∧ t' ≠ 0 ∧ t' ≠ 3 ∧ t' ≠ 6 ∧ t' ≠ p ∧ t' ≠ q ∧
          Nonempty (Arc G cyc H (cyc p') (cyc t')) := by
      intro n
      induction n with
      | zero =>
        intro u r hlen _ _ _ hu
        have : u = cyc t := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        rcases hu with h | h
        · exact absurd (hcyc (this.symm.trans h)) htp
        · exact absurd (hcyc (this.symm.trans h)) htq
      | succ k ih =>
        intro u r hlen hr hrH hrV hu
        cases r with
        | nil =>
          rcases hu with h | h
          · exact absurd (hcyc h) htp
          · exact absurd (hcyc h) htq
        | cons hadj r1 =>
          rename_i y
          have hr1_p : r1.IsPath := ((Walk.cons_isPath_iff hadj r1).mp hr).1
          have hr1_H : ∀ z ∈ r1.support, z ∉ H := fun z hz => hrH z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
          have hr1_V : ∀ z ∈ r1.support, z ∉ Vset := fun z hz => hrV z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
          have hr1_len : r1.length ≤ k := by simp only [Walk.length_cons] at hlen; omega
          by_cases hh : cyc p ∈ r1.support ∨ cyc q ∈ r1.support
          · obtain ⟨w', hw', hw'pq⟩ : ∃ w' ∈ r1.support, w' = cyc p ∨ w' = cyc q := by
              rcases hh with h1 | h2
              · exact ⟨cyc p, h1, Or.inl rfl⟩
              · exact ⟨cyc q, h2, Or.inr rfl⟩
            let r' := r1.dropUntil w' hw'
            have hr'_len : r'.length ≤ k := by
              have := congrArg Walk.length (Walk.take_spec r1 hw')
              rw [Walk.length_append] at this; dsimp only [r']; omega
            exact ih r' hr'_len (hr1_p.dropUntil hw')
              (fun z hz => hr1_H z (Walk.support_dropUntil_subset_support r1 hw' hz))
              (fun z hz => hr1_V z (Walk.support_dropUntil_subset_support r1 hw' hz)) hw'pq
          · push Not at hh
            obtain ⟨p', hp'pq, hup'⟩ : ∃ p' : Fin 9, (p' = p ∨ p' = q) ∧ u = cyc p' := by
              rcases hu with h | h
              · exact ⟨p, Or.inl rfl, h⟩
              · exact ⟨q, Or.inr rfl, h⟩
            have hfirst : ∀ {v w : V} (s : G.Walk v w), w = cyc t → s.IsPath →
                (∀ z ∈ s.support, z ∉ H) → (∀ z ∈ s.support, z ∉ Vset) →
                (∀ z ∈ s.support, z ≠ cyc p ∧ z ≠ cyc q) →
                ∃ (t' : Fin 9) (s0 : G.Walk v (cyc t')),
                  t' ≠ 0 ∧ t' ≠ 3 ∧ t' ≠ 6 ∧ t' ≠ p ∧ t' ≠ q ∧ s0.IsPath ∧
                  (∀ z ∈ s0.support, z ∈ s.support) ∧
                  (∀ z ∈ s0.support, z ≠ cyc t' → ¬ Cmem cyc z ∧ z ∉ H) := by
              intro v w s
              induction s with
              | nil =>
                intro hw _ _ _ _
                subst hw
                exact ⟨t, Walk.nil, ht_notA.1, ht_notA.2.1, ht_notA.2.2, htp, htq,
                  Walk.IsPath.nil, fun _ h => h, fun z hz hne => by simp at hz; exact absurd hz hne⟩
              | cons h1 s1 ihs =>
                rename_i v1 v2 _
                intro hw hs hsH hsV hspq
                by_cases hv1C : Cmem cyc v1
                · obtain ⟨t', ht'⟩ := hv1C
                  have hneV : cyc t' ∉ Vset := ht' ▸ hsV v1 (Walk.start_mem_support _)
                  rw [hV_eq] at hneV
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hneV
                  have hnepq := hspq v1 (Walk.start_mem_support _)
                  exact ⟨t', Walk.nil.copy rfl ht'.symm,
                    fun h => hneV.1 (congrArg cyc h),
                    fun h => hneV.2.1 (congrArg cyc h),
                    fun h => hneV.2.2 (congrArg cyc h),
                    fun h => hnepq.1 (ht'.symm.trans (congrArg cyc h)),
                    fun h => hnepq.2 (ht'.symm.trans (congrArg cyc h)),
                    by rw [Walk.isPath_copy]; exact Walk.IsPath.nil,
                    fun z hz => by
                      rw [Walk.support_copy] at hz
                      simp only [Walk.support_nil, List.mem_singleton] at hz
                      subst hz; exact Walk.start_mem_support _,
                    fun z hz hne => by
                      rw [Walk.support_copy] at hz
                      simp only [Walk.support_nil, List.mem_singleton] at hz
                      exact absurd (hz.trans ht'.symm) hne⟩
                · obtain ⟨t', s0, h0', h3', h6', hp', hq', hs0p, hs0sub, hs0cl⟩ :=
                    ihs hw ((Walk.cons_isPath_iff h1 s1).mp hs).1
                      (fun z hz => hsH z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
                      (fun z hz => hsV z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
                      (fun z hz => hspq z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
                  have hv1_not : v1 ∉ s0.support := fun hm =>
                    ((Walk.cons_isPath_iff h1 s1).mp hs).2 (hs0sub v1 hm)
                  refine ⟨t', Walk.cons h1 s0, h0', h3', h6', hp', hq',
                    Walk.IsPath.cons hs0p hv1_not, ?_, ?_⟩
                  · intro z hz; rw [Walk.support_cons] at hz ⊢
                    rcases List.mem_cons.mp hz with rfl | h
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hs0sub z h)
                  · intro z hz hzt'; rw [Walk.support_cons] at hz
                    rcases List.mem_cons.mp hz with he | h
                    · exact ⟨he ▸ hv1C, he ▸ hsH v1 (Walk.start_mem_support _)⟩
                    · exact hs0cl z h hzt'
            obtain ⟨t', s0, h0', h3', h6', hp', hq', hs0p, hs0sub, hs0cl⟩ :=
              hfirst r1 rfl hr1_p hr1_H hr1_V (fun z hz => ⟨fun he => hh.1 (he ▸ hz), fun he => hh.2 (he ▸ hz)⟩)
            have hnot_p' : cyc p' ∉ s0.support := fun hm => by
              have hz := hs0sub (cyc p') hm
              rcases hp'pq with rfl | rfl
              · exact hh.1 hz
              · exact hh.2 hz
            exact ⟨p', t', hp'pq, h0', h3', h6', hp', hq', ⟨{
              p := Walk.cons (hup' ▸ hadj) s0
              isPath := Walk.IsPath.cons hs0p hnot_p'
              interior := fun z hz hzp' hzt' => by
                rw [Walk.support_cons] at hz
                exact hs0cl z ((List.mem_cons.mp hz).resolve_left hzp') hzt' }⟩⟩
    obtain ⟨p', t', hp'pq, h0', h3', h6', hp', hq', ⟨Arc'⟩⟩ :=
      hlast_pq qG.length qG le_rfl hqG_p hqG_notH hqG_notV (Or.inl rfl)
    have hseg : (p' ∈ ({1, 2} : Finset (Fin 9)) ∧ t' ∈ ({4, 5, 7, 8} : Finset (Fin 9))) ∨
        (p' ∈ ({4, 5} : Finset (Fin 9)) ∧ t' ∈ ({1, 2, 7, 8} : Finset (Fin 9))) ∨
        (p' ∈ ({7, 8} : Finset (Fin 9)) ∧ t' ∈ ({1, 2, 4, 5} : Finset (Fin 9))) := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hp'pq with rfl | rfl <;> fin_cases t'
      all_goals first
        | exact absurd rfl h0'
        | exact absurd rfl h3'
        | exact absurd rfl h6'
        | exact absurd rfl hp'
        | exact absurd rfl hq'
        | decide
    exact (hno_cross_arc p' t' hseg).false Arc'
  have hno_walk_to_H : ∀ (p : Fin 9), p ∈ ({1, 4, 7} : Finset (Fin 9)) →
      ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b → a.val = cyc p → b.val ∉ H := by
    intro p hp a b w ha hbH
    have hnotV_r : ∀ {u v : {x : V // x ∈ (Vset : Set V)ᶜ}}
        (r : (G.induce ((Vset : Set V)ᶜ)).Walk u v), u.val ∉ H → v.val ∉ H := by
      intro u v r
      induction r with
      | nil => exact id
      | @cons x y _ hadj _ ih =>
        intro hxH; apply ih
        intro hyH
        obtain ⟨k, hk⟩ := hHno y.val hyH x.val hxH hadj.symm
        exact x.property (mem_Vatt.mpr ⟨k, ⟨y.val, hyH, by rwa [hk]⟩, hk⟩)
    exact hnotV_r w (fun hh => hdisj _ hh p ha) hbH
  obtain ⟨h0, hh0⟩ := hHne
  have hh0_notV : h0 ∉ Vset := not_mem_Vatt_of_mem_H hdisj hh0
  have hnotV : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → k ≠ 6 → cyc k ∉ Vset := fun k h0' h3' h6' hm => by
    rw [hV_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he | he
    · exact h0' (hcyc he)
    · exact h3' (hcyc he)
    · exact h6' (hcyc he)
  let S : Finset V := {h0, cyc 1, cyc 4, cyc 7}
  have hS_notV : ∀ x ∈ S, x ∉ Vset := fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hh0_notV
    · exact hnotV 1 (by decide) (by decide) (by decide)
    · exact hnotV 4 (by decide) (by decide) (by decide)
    · exact hnotV 7 (by decide) (by decide) (by decide)
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hdisj h0 hh0 1, hdisj h0 hh0 4, hdisj h0 hh0 7]),
        Finset.card_insert_of_notMem (by simp [hcyc.ne (by decide : (1 : Fin 9) ≠ 4),
          hcyc.ne (by decide : (1 : Fin 9) ≠ 7)]),
        Finset.card_insert_of_notMem (by simp [hcyc.ne (by decide : (4 : Fin 9) ≠ 7)]),
        Finset.card_singleton]
  have hVcard : Vset.card = 3 := by
    rw [hV_eq, Finset.card_insert_of_notMem (by simp [hcyc.ne (by decide : (0 : Fin 9) ≠ 3),
          hcyc.ne (by decide : (0 : Fin 9) ≠ 6)]),
        Finset.card_insert_of_notMem (by simp [hcyc.ne (by decide : (3 : Fin 9) ≠ 6)]),
        Finset.card_singleton]
  let f : {x : V // x ∈ S} → (G.induce ((Vset : Set V)ᶜ)).ConnectedComponent :=
    fun ⟨x, hx⟩ => (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk ⟨x, hS_notV x hx⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    change (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ =
      (G.induce ((Vset : Set V)ᶜ)).connectedComponentMk _ at hxy
    rw [SimpleGraph.ConnectedComponent.eq] at hxy
    obtain ⟨w⟩ := hxy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hh0 (hno_walk_to_H 1 (by decide) w.reverse rfl)
    · exact absurd hh0 (hno_walk_to_H 4 (by decide) w.reverse rfl)
    · exact absurd hh0 (hno_walk_to_H 7 (by decide) w.reverse rfl)
    · exact absurd hh0 (hno_walk_to_H 1 (by decide) w rfl)
    · rfl
    · exact absurd rfl (hno_walk_seg 1 2 (Or.inl ⟨rfl, rfl⟩) w rfl (fun h => hdisj _ h 4 rfl) 4 (by decide) (by decide))
    · exact absurd rfl (hno_walk_seg 1 2 (Or.inl ⟨rfl, rfl⟩) w rfl (fun h => hdisj _ h 7 rfl) 7 (by decide) (by decide))
    · exact absurd hh0 (hno_walk_to_H 4 (by decide) w rfl)
    · exact absurd rfl (hno_walk_seg 4 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) w rfl (fun h => hdisj _ h 1 rfl) 1 (by decide) (by decide))
    · rfl
    · exact absurd rfl (hno_walk_seg 4 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) w rfl (fun h => hdisj _ h 7 rfl) 7 (by decide) (by decide))
    · exact absurd hh0 (hno_walk_to_H 7 (by decide) w rfl)
    · exact absurd rfl (hno_walk_seg 7 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) w rfl (fun h => hdisj _ h 1 rfl) 1 (by decide) (by decide))
    · exact absurd rfl (hno_walk_seg 7 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)) w rfl (fun h => hdisj _ h 4 rfl) 4 (by decide) (by decide))
    · rfl
  have hle_comp := Nat.card_le_card_of_injective f hf_inj
  have hdom_card : Nat.card {x : V // x ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdom_card, hScard] at hle_comp
  have ht := htough Vset (by rw [hV_eq]; simp)
  omega

end ProofGen.Conjecture199.BJLemmaVConeL9ClosedMulti
