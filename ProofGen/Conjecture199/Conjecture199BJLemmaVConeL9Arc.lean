import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL9Close
import ProofGen.Conjecture199.Conjecture199BJCompR3Len8Closed

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `Cone G`, `r = 3, L = 9` Cross-Arc Kills (Module #191)

Upgrades Module #120 (`BJLemmaVConeL9`) to **arbitrary off-cycle components of
`G - (C ∪ H)` (ZERO `hsingle` assumption!)**:

1. **`false_of_univ_zero_arc_and_HPath`**:
   General `L = 9` universal-`0` helper: given 8 distinct nonzero indices
   `i1..i8`, an `Arc B : cyc i2 → cyc i3`, and an `HPath hp : cyc i5 → cyc i6`
   with at least one interior vertex in `H`, splicing through `cyc 0` gives a
   simple cycle of length `≥ 10 > 9`, contradicting `hmax`!
2. **`no_cross_arc_15_cone`**: `IsEmpty (Arc G cyc H (cyc 1) (cyc 5))`.
3. **`no_cross_arc_48_cone`**: `IsEmpty (Arc G cyc H (cyc 4) (cyc 8))`.
4. **`no_cross_arc_18_cone`**: `IsEmpty (Arc G cyc H (cyc 1) (cyc 8))`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL9Arc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma9V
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

/-- **Generic `L = 9` closed-walk maximality contradiction via `Walk.getVert`.** -/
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
          dsimp only at this
          omega
      · by_cases hb0 : b = 0
        · have h1 : W.getVert 0 = W.getVert M := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          have he : W.support.tail.get ⟨a - 1, by rw [hlen_t]; omega⟩ =
              W.support.tail.get ⟨M - 1, by rw [hlen_t]; omega⟩ := by
            rw [hget (a - 1) (by omega), hget (M - 1) (by omega),
              show a - 1 + 1 = a by omega, show M - 1 + 1 = M by omega, ← h1, ← hb0, hab]
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp htail_nd) he)
          dsimp only at this
          omega
        · have he : W.support.tail.get ⟨a - 1, by rw [hlen_t]; omega⟩ =
              W.support.tail.get ⟨b - 1, by rw [hlen_t]; omega⟩ := by
            rw [hget (a - 1) (by omega), hget (b - 1) (by omega),
              show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, hab]
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp htail_nd) he)
          dsimp only at this
          omega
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

/-- **Zero-`hsingle` `L = 9` universal-`0` + `Arc` + `HPath` contradiction (Module #191):**
`0 — i1 — i2 — B — i3 — i4 — i5 — hp — i6 — i7 — i8 — 0` has length `≥ 10 > 9`. -/
theorem false_of_univ_zero_arc_and_HPath {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    {i1 i2 i3 i4 i5 i6 i7 i8 : Fin 9}
    (hnodup : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)).Nodup)
    (e12 : G.Adj (cyc i1) (cyc i2))
    (B : Arc G cyc H (cyc i2) (cyc i3))
    (e34 : G.Adj (cyc i3) (cyc i4))
    (e45 : G.Adj (cyc i4) (cyc i5))
    (hp : HPath G cyc H (cyc i5) (cyc i6))
    (hmid : ∃ z, z ∈ hp.p.support ∧ z ≠ cyc i5 ∧ z ≠ cyc i6 ∧ z ∈ H)
    (e67 : G.Adj (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8)) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h01 : G.Adj (cyc 0) (cyc i1) := huniv0 i1 (by
    intro h; subst h; simp [List.nodup_cons] at hnodup)
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro h; subst h; simp [List.nodup_cons] at hnodup)).symm
  -- Build closed walk `W` starting and ending at `cyc i5`:
  -- `hp.p : i5 → i6`, then `cycSeg : i6 → i7 → i8 → 0 → i1 → i2 → B → i3 → i4 → i5`
  let tail2 : G.Walk (cyc i3) (cyc i5) := Walk.cons e34 (Walk.cons e45 Walk.nil)
  let prefix1 : G.Walk (cyc i6) (cyc i2) :=
    Walk.cons e67 (Walk.cons e78 (Walk.cons h80 (Walk.cons h01 (Walk.cons e12 Walk.nil))))
  let Q : G.Walk (cyc i6) (cyc i5) := prefix1.append (B.p.append tail2)
  let W : G.Walk (cyc i5) (cyc i5) := hp.p.append Q
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have h0 : B.p.length = 0 := by omega
    have h23 : cyc i2 = cyc i3 := Walk.eq_of_length_eq_zero h0
    have := hcyc h23
    subst this; simp [List.nodup_cons] at hnodup
  have hhplen : 2 ≤ hp.p.length := by
    obtain ⟨z, hz, hz5, hz6, _⟩ := hmid
    have hlen_sup : hp.p.support.length = hp.p.length + 1 := hp.p.length_support
    have h3 : 3 ≤ hp.p.support.length := by
      have hne56 : cyc i5 ≠ cyc i6 := fun h => by
        have := hcyc h; subst this; simp [List.nodup_cons] at hnodup
      have hsub : ({cyc i5, cyc i6, z} : Finset V) ⊆ hp.p.support.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [List.mem_toFinset]
        rcases hw with rfl | rfl | rfl
        · exact Walk.start_mem_support hp.p
        · exact Walk.end_mem_support hp.p
        · exact hz
      have hcard3 : ({cyc i5, cyc i6, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hz6.symm]
        · simp [hne56, hz5.symm]
      calc 3 = ({cyc i5, cyc i6, z} : Finset V).card := hcard3.symm
        _ ≤ hp.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp.p.support.length := List.toFinset_card_le _
    omega
  have hWlen : 10 ≤ W.length := by
    dsimp only [W, Q, prefix1, tail2]
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega
  -- Check `W.support.tail.Nodup`
  have hQ_nd : Q.support.Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    obtain ⟨⟨_, h02, h03, h04, h05, h06, h07, h08⟩,
            ⟨h12, h13, h14, h15, h16, h17, h18⟩,
            ⟨h23, h24, h25, h26, h27, h28⟩,
            ⟨h34, h35, h36, h37, h38⟩,
            ⟨h45, h46, h47, h48⟩,
            ⟨h56, h57, h58⟩,
            ⟨h67, h68⟩, h78, _⟩ := hnodup
    have h01' : (0 : Fin 9) ≠ i1 := by
      intro h; exact absurd h.symm (by
        have := G.ne_of_adj h01; exact fun he => this (congrArg cyc he.symm))
    have hne : ∀ x y : Fin 9, x ≠ y → cyc x ≠ cyc y := fun _ _ h he => h (hcyc he)
    have hpre_nd : prefix1.support.Nodup := by
      have : prefix1.support = [cyc i6, cyc i7, cyc i8, cyc 0, cyc i1, cyc i2] := rfl
      rw [this]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨hne _ _ h67, hne _ _ h68, hne _ _ (Ne.symm h06), hne _ _ (Ne.symm h16), hne _ _ (Ne.symm h26)⟩,
             ⟨hne _ _ h78, hne _ _ (Ne.symm h07), hne _ _ (Ne.symm h17), hne _ _ (Ne.symm h27)⟩,
             ⟨hne _ _ (Ne.symm h08), hne _ _ (Ne.symm h18), hne _ _ (Ne.symm h28)⟩,
             ⟨hne _ _ h01', hne _ _ h02⟩, hne _ _ h12, id⟩
    have ht2_nd : tail2.support.tail.Nodup := by
      have h : tail2.support.tail = [cyc i4, cyc i5] := rfl
      rw [h]; simp [hne _ _ h45]
    have hBt_nd : (B.p.append tail2).support.Nodup := by
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨B.isPath.support_nodup, ht2_nd, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      have ht : tail2.support.tail = [cyc i4, cyc i5] := rfl
      rw [ht] at hx2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hx1 ⟨i4, rfl⟩ with he | he
        · exact h24 (hcyc he).symm
        · exact h34 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hx1 ⟨i5, rfl⟩ with he | he
        · exact h25 (hcyc he).symm
        · exact h35 (hcyc he).symm
    dsimp only [Q]
    rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨hpre_nd, hBt_nd.tail, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hps : prefix1.support = [cyc i6, cyc i7, cyc i8, cyc 0, cyc i1, cyc i2] := rfl
    rw [hps] at hx1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
    have hmem_Bt : x ∈ (B.p.append tail2).support := List.mem_of_mem_tail hx2
    rw [Walk.support_append] at hmem_Bt
    rcases List.mem_append.mp hmem_Bt with hB | hT
    · rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hB ⟨i6, rfl⟩ with he | he
        · exact h26 (hcyc he).symm
        · exact h36 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hB ⟨i7, rfl⟩ with he | he
        · exact h27 (hcyc he).symm
        · exact h37 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hB ⟨i8, rfl⟩ with he | he
        · exact h28 (hcyc he).symm
        · exact h38 (hcyc he).symm
      · rcases arc_mem_support_Cmem_eq B hB ⟨0, rfl⟩ with he | he
        · exact h02 (hcyc he)
        · exact h03 (hcyc he)
      · rcases arc_mem_support_Cmem_eq B hB ⟨i1, rfl⟩ with he | he
        · exact h12 (hcyc he)
        · exact h13 (hcyc he)
      · exact start_not_mem_tail (Walk.IsPath.mk' hBt_nd) hx2
    · have ht : tail2.support.tail = [cyc i4, cyc i5] := rfl
      rw [ht] at hT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hT with he | he
      · exact h46 (hcyc he).symm
      · exact h56 (hcyc he).symm
      · exact h47 (hcyc he).symm
      · exact h57 (hcyc he).symm
      · exact h48 (hcyc he).symm
      · exact h58 (hcyc he).symm
      · exact h04 (hcyc he)
      · exact h05 (hcyc he)
      · exact h14 (hcyc he)
      · exact h15 (hcyc he)
      · exact h24 (hcyc he)
      · exact h25 (hcyc he)
  have htail_nd : W.support.tail.Nodup := by
    dsimp only [W]
    rw [Walk.support_append]
    have hcons : hp.p.support = cyc i5 :: hp.p.support.tail :=
      (Walk.cons_tail_support hp.p).symm
    rw [hcons, List.cons_append, List.tail_cons]
    refine List.nodup_append.mpr ⟨hp.isPath.support_nodup.tail, hQ_nd.tail, ?_⟩
    intro x hx1 y hx2 hxy; subst hxy
    have hmemQ : x ∈ Q.support := List.mem_of_mem_tail hx2
    have hQnotH : x ∉ H := by
      dsimp only [Q] at hmemQ
      rw [Walk.support_append] at hmemQ
      rcases List.mem_append.mp hmemQ with hP | hBT
      · have hps : prefix1.support = [cyc i6, cyc i7, cyc i8, cyc 0, cyc i1, cyc i2] := rfl
        rw [hps] at hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact fun hxH => hdisj _ hxH _ rfl
      · have hmemBT : x ∈ (B.p.append tail2).support := List.mem_of_mem_tail hBT
        rw [Walk.support_append] at hmemBT
        rcases List.mem_append.mp hmemBT with hB | hT
        · exact arc_mem_support_not_H hdisj B ⟨i2, rfl⟩ ⟨i3, rfl⟩ hB
        · have ht : tail2.support.tail = [cyc i4, cyc i5] := rfl
          rw [ht] at hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl <;> exact fun hxH => hdisj _ hxH _ rfl
    have hmemhp : x ∈ hp.p.support := List.mem_of_mem_tail hx1
    by_cases hx5 : x = cyc i5
    · subst hx5
      exact start_not_mem_tail hp.isPath hx1
    · by_cases hx6 : x = cyc i6
      · subst hx6
        exact start_not_mem_tail (Walk.IsPath.mk' hQ_nd) hx2
      · exact hQnotH (hp.interior_H x hmemhp hx5 hx6)
  exact false_of_closed_walk_len_ge_10 hmax W hWlen htail_nd

/-- Helper: extract an `HPath` with ≥ 1 interior vertex in `H` from two distinct
attachments `a, b` and a connected component `H` disjoint from `cyc`. -/
private lemma exists_HPath_with_mid {G : SimpleGraph V} {cyc : Fin 9 → V}
    {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    {a b : Fin 9} (hab : a ≠ b)
    (ha : AttIdx G cyc H a) (hb : AttIdx G cyc H b)
    (hcyc : Function.Injective cyc) :
    ∃ (hp : HPath G cyc H (cyc a) (cyc b)),
      ∃ z, z ∈ hp.p.support ∧ z ≠ cyc a ∧ z ≠ cyc b ∧ z ∈ H := by
  obtain ⟨haH, hha, ha_adj⟩ := ha
  obtain ⟨hbH, hhb, hb_adj⟩ := hb
  obtain ⟨wH⟩ := hconn.preconnected ⟨haH, hha⟩ ⟨hbH, hhb⟩
  let qH : G.Walk haH hbH := wH.toPath.val.map (Embedding.induce (G := G) _).toHom
  have hqH_p : qH.IsPath := wH.toPath.property.map (Embedding.induce (G := G) _).injective
  have hqH_mem : ∀ z ∈ qH.support, z ∈ H := by
    have hmap : ∀ {u v : {x : V // x ∈ (H : Set V)}}
        (q : (G.induce (H : Set V)).Walk u v),
        ∀ z ∈ (q.map (Embedding.induce (G := G) _).toHom).support, z ∈ H := by
      intro u v q
      induction q with
      | nil =>
        rename_i x; intro z hz
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ x.property
      | @cons x _ _ _ _ ih =>
        intro z hz
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
        rcases hz with he | h
        · exact he ▸ x.property
        · exact ih z h
    exact hmap wH.toPath.val
  let pFull : G.Walk (cyc a) (cyc b) := Walk.cons ha_adj (qH.concat hb_adj.symm)
  have hca_not : cyc a ∉ (qH.concat hb_adj.symm).support := by
    rw [Walk.support_concat]
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hdisj _ (hqH_mem _ h1) a rfl
    · exact hcyc.ne hab (List.mem_singleton.mp h2)
  have hcb_not : cyc b ∉ qH.support := fun hm => hdisj _ (hqH_mem _ hm) b rfl
  let hp : HPath G cyc H (cyc a) (cyc b) :=
    { p := pFull
      isPath := Walk.IsPath.cons (Walk.IsPath.concat hqH_p hcb_not hb_adj.symm) hca_not
      interior_H := fun z hz hza hzb => by
        dsimp only [pFull] at hz
        rw [Walk.support_cons] at hz
        have h1 := (List.mem_cons.mp hz).resolve_left hza
        rw [Walk.support_concat] at h1
        rcases List.mem_append.mp h1 with hq | he
        · exact hqH_mem z hq
        · exact absurd (List.mem_singleton.mp he) hzb }
  have hha_mem : haH ∈ pFull.support := by
    dsimp only [pFull]; rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ (by
      rw [Walk.support_concat]; exact List.mem_append_left _ (Walk.start_mem_support qH))
  exact ⟨hp, haH, hha_mem, hdisj haH hha a, hdisj haH hha b, hha⟩

/-- **Zero-`hsingle` kill of `Arc 1 → 5` in `Cone G`, `r = 3, L = 9` (Module #191).** -/
theorem no_cross_arc_15_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3 : AttIdx G cyc H 3) (h6 : AttIdx G cyc H 6) :
    IsEmpty (Arc G cyc H (cyc 1) (cyc 5)) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hmax.1.2.2 i; simpa [cSucc_eq_next] using this
  obtain ⟨hp, hmid⟩ := exists_HPath_with_mid hconn hdisj (by decide : (3 : Fin 9) ≠ 6) h3 h6 hcyc
  refine ⟨fun B => ?_⟩
  exact false_of_univ_zero_arc_and_HPath hmax hdisj huniv0
    (i1 := 4) (i2 := 5) (i3 := 1) (i4 := 2) (i5 := 3) (i6 := 6) (i7 := 7) (i8 := 8)
    (by decide) (hcyc_adj 4) B.symm (hcyc_adj 1) (hcyc_adj 2) hp hmid (hcyc_adj 6) (hcyc_adj 7)

/-- **Zero-`hsingle` kill of `Arc 4 → 8` in `Cone G`, `r = 3, L = 9` (Module #191).** -/
theorem no_cross_arc_48_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3 : AttIdx G cyc H 3) (h6 : AttIdx G cyc H 6) :
    IsEmpty (Arc G cyc H (cyc 4) (cyc 8)) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hmax.1.2.2 i; simpa [cSucc_eq_next] using this
  obtain ⟨hp, hmid⟩ := exists_HPath_with_mid hconn hdisj (by decide : (6 : Fin 9) ≠ 3) h6 h3 hcyc
  refine ⟨fun B => ?_⟩
  exact false_of_univ_zero_arc_and_HPath hmax hdisj huniv0
    (i1 := 7) (i2 := 8) (i3 := 4) (i4 := 5) (i5 := 6) (i6 := 3) (i7 := 2) (i8 := 1)
    (by decide) (hcyc_adj 7) B.symm (hcyc_adj 4) (hcyc_adj 5) hp hmid (hcyc_adj 2).symm (hcyc_adj 1).symm

/-- **Zero-`hsingle` kill of `Arc 1 → 8` in `Cone G`, `r = 3, L = 9` (Module #191).** -/
theorem no_cross_arc_18_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3 : AttIdx G cyc H 3) (h6 : AttIdx G cyc H 6) :
    IsEmpty (Arc G cyc H (cyc 1) (cyc 8)) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hmax.1.2.2 i; simpa [cSucc_eq_next] using this
  obtain ⟨hp, hmid⟩ := exists_HPath_with_mid hconn hdisj (by decide : (6 : Fin 9) ≠ 3) h6 h3 hcyc
  refine ⟨fun B => ?_⟩
  exact false_of_univ_zero_arc_and_HPath hmax hdisj huniv0
    (i1 := 2) (i2 := 1) (i3 := 8) (i4 := 7) (i5 := 6) (i6 := 3) (i7 := 4) (i8 := 5)
    (by decide) (hcyc_adj 1).symm B (hcyc_adj 7).symm (hcyc_adj 6).symm hp hmid (hcyc_adj 3) (hcyc_adj 4)

end ProofGen.Conjecture199.BJLemmaVConeL9Arc
