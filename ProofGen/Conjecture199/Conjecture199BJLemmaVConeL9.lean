import ProofGen.Conjecture199.Conjecture199BJCompLemma13NoL8

/-!
# WOWII Conjecture 199 — Eliminating 4 of 6 Cross-Edges in `Cone G`, `L = 9` (Module #120)

In the normalized `r = 3, L = 9` slice of `Cone G` where:
- `cyc 0 = none` is **universal** (adjacent to every `cyc j`, `j ≠ 0`, and every `h ∈ H`),
- `A = {0, 3, 6}`, `B = USucc = {1, 4, 7}`, `C = WPred = {2, 5, 8}`,
- `H` is a connected off-cycle component disjoint from `cyc`,

any **9-vertex simple path** avoiding `cyc 0` closes through `cyc 0` to a
**10-cycle**, contradicting `IsLongestCycle G 9 cyc`!

Using `false_of_nine_path_cone` alone (not even needing `α ≤ 4`!), we kill
**4 of the 6 possible cross-edges** between distinct length-2 segments:
1. **`no_cross_15_cone`**: `¬ G.Adj (cyc 1) (cyc 5)`
   (`0 - 4 - 5 - 1 - 2 - 3 - HPath(3,6) - 6 - 7 - 8 - 0`, len `≥ 10`)
2. **`no_cross_48_cone`**: `¬ G.Adj (cyc 4) (cyc 8)`
   (`0 - 7 - 8 - 4 - 5 - 6 - HPath(6,3) - 3 - 2 - 1 - 0`, len `≥ 10`)
3. **`no_cross_18_cone`**: `¬ G.Adj (cyc 1) (cyc 8)`
   (`0 - 2 - 1 - 8 - 7 - 6 - HPath(6,3) - 3 - 4 - 5 - 0`, len `≥ 10`)
4. **`no_cross_72_cone`**: `¬ G.Adj (cyc 7) (cyc 2)` (using `deg_{G - {0}}(cyc 1) ≥ 2`:
   `1 ~ 5` and `1 ~ 8` are already dead, while `1 ~ 3` gives
   `0 - h - 6 - 5 - 4 - 3 - 1 - 2 - 7 - 8 - 0` and `1 ~ 6` gives
   `0 - h - 3 - 4 - 5 - 6 - 1 - 2 - 7 - 8 - 0`!)

Corollary **`cone_L9_cross_edge_forces_42_or_75`**: by `1`-toughness
(`NotInK G`), at least one cross-edge between distinct segments must exist,
and **it must be `cyc 4 ~ cyc 2` or `cyc 7 ~ cyc 5`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL9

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
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Helper (universal `cyc 0` + 8-edge cycle path ending in an `H`-path):**
If `cyc 0` is adjacent to `cyc i1` and `cyc i8`, we have a simple path of 8
distinct nonzero cycle indices `i1, ..., i8` ending with an `H`-path from
`cyc i8` to `cyc i1`? No — `cyc i1 - ... - cyc i8 - (H-path to cyc i0) - cyc 0`.
Concretely: given 6 distinct nonzero indices `i1..i6`, two distinct nonzero
indices `p, q` (disjoint from `i1..i6`), and an `H`-path between `cyc p` and
`cyc q`, we get a cycle of length `≥ 10 > 9` through universal `cyc 0`. -/
theorem false_of_univ_zero_and_split_HPath {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    {i1 i2 i3 i4 i5 i6 i7 i8 : Fin 9}
    (hnodup : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)).Nodup)
    (e12 : G.Adj (cyc i1) (cyc i2))
    (e23 : G.Adj (cyc i2) (cyc i3))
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
  -- Build path `P : cyc i5 → cyc i6` going around through `cyc 0`:
  -- `i5 - i4 - i3 - i2 - i1 - 0 - i8 - i7 - i6` (length 8!).
  let P : G.Walk (cyc i5) (cyc i6) :=
    Walk.cons e45.symm (Walk.cons e34.symm (Walk.cons e23.symm (Walk.cons e12.symm
      (Walk.cons h01.symm (Walk.cons h80.symm (Walk.cons e78.symm (Walk.cons e67.symm Walk.nil)))))))
  have hP_sup : P.support = [i5, i4, i3, i2, i1, 0, i8, i7, i6].map cyc := rfl
  have hnodup' : ([i5, i4, i3, i2, i1, 0, i8, i7, i6] : List (Fin 9)).Nodup := by
    have hperm : ([i5, i4, i3, i2, i1, 0, i8, i7, i6] : List (Fin 9)).Perm
        [0, i1, i2, i3, i4, i5, i6, i7, i8] := by
      have h1 : ([i5, i4, i3, i2, i1, 0, i8, i7, i6] : List (Fin 9)) =
          [i5, i4, i3, i2, i1] ++ [0] ++ [i8, i7, i6] := rfl
      have h2 : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)) =
          [0] ++ [i1, i2, i3, i4, i5] ++ [i6, i7, i8] := rfl
      rw [h1, h2]
      refine List.Perm.trans (List.Perm.append_right _ (List.perm_append_comm)) ?_
      have hr1 : ([i5, i4, i3, i2, i1] : List (Fin 9)).Perm [i1, i2, i3, i4, i5] :=
        List.reverse_perm [i1, i2, i3, i4, i5]
      have hr2 : ([i8, i7, i6] : List (Fin 9)).Perm [i6, i7, i8] :=
        List.reverse_perm [i6, i7, i8]
      exact List.Perm.append (List.Perm.append_left _ hr1) hr2
    exact hperm.nodup_iff.mpr hnodup
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_sup]
    exact hnodup'.map hcyc
  have hP_len : P.length = 8 := rfl
  have hQ_len : 2 ≤ hp.p.length := by
    obtain ⟨z, hz_mem, hz5, hz6, _⟩ := hmid
    have h56 : cyc i5 ≠ cyc i6 := fun h => by
      have := hcyc h; subst this; simp [List.nodup_cons] at hnodup'
    have hsub : ({cyc i5, cyc i6, z} : Finset V) ⊆ hp.p.support.toFinset := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact hp.p.start_mem_support
      · exact hp.p.end_mem_support
      · exact hz_mem
    have hcard3 : ({cyc i5, cyc i6, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h56, hz5.symm]),
          Finset.card_insert_of_notMem (by simp [hz6.symm]),
          Finset.card_singleton]
    have hle : 3 ≤ hp.p.support.length := by
      calc 3 = ({cyc i5, cyc i6, z} : Finset V).card := hcard3.symm
        _ ≤ hp.p.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ hp.p.support.length := List.toFinset_card_le _
    have := hp.p.length_support
    omega
  have hdisj_PQ : P.support.tail.Disjoint hp.p.support.dropLast := by
    intro z hzP hzQ
    have hzP' : z ∈ P.support := List.mem_of_mem_tail hzP
    have hzQ' : z ∈ hp.p.support := List.mem_of_mem_dropLast hzQ
    have hne5 : z ≠ cyc i5 := by
      intro heq; subst heq
      have hnd := hP_path.support_nodup
      rw [show P.support = cyc i5 :: P.support.tail from rfl, List.nodup_cons] at hnd
      exact hnd.1 hzP
    have hne6 : z ≠ cyc i6 := by
      intro heq; subst heq
      have hnd := hp.isPath.support_nodup
      have hlast : hp.p.support.dropLast ++ [cyc i6] = hp.p.support := by
        simp
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
    have hzH : z ∈ H := hp.interior_H z hzQ' hne5 hne6
    rw [hP_sup] at hzP'
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hzP'
    exact hdisj (cyc k) hzH k rfl
  exact false_of_two_paths hmax hP_path hp.isPath hdisj_PQ
    (by rw [hP_len]; omega) (by omega) (by rw [hP_len]; omega)

/-- **Helper (universal `cyc 0` + 8-vertex path ending at an attachment + `h ∈ H`):**
If `cyc 0` is adjacent to `h ∈ H` and to every `cyc i` (`i ≠ 0`), then any
simple path of all 8 nonzero cycle vertices ending at an attachment of `h`
closes to a **10-cycle** `0 - h - a - ... - 0`! -/
theorem false_of_univ_zero_and_eight_path {G : SimpleGraph V}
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
    (e67 : G.Adj (cyc i6) (cyc i7))
    (e78 : G.Adj (cyc i7) (cyc i8)) : False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h80 : G.Adj (cyc i8) (cyc 0) := (huniv0 i8 (by
    intro he; subst he; simp [List.nodup_cons] at hnodup)).symm
  -- Path `P : cyc 0 → cyc i1` of length 2 (`0 - h - i1`),
  -- path `Q : cyc i1 → cyc 0` of length 8 (`i1 - ... - i8 - 0`), reversed!
  let Q : G.Walk (cyc i1) (cyc 0) :=
    Walk.cons e12 (Walk.cons e23 (Walk.cons e34
      (Walk.cons e45 (Walk.cons e56 (Walk.cons e67 (Walk.cons e78 (Walk.cons h80 Walk.nil)))))))
  let P : G.Walk (cyc 0) (cyc i1) := Walk.cons h0h (Walk.cons h1h Walk.nil)
  have hQ_sup : Q.support = [i1, i2, i3, i4, i5, i6, i7, i8, 0].map cyc := rfl
  have hperm : ([i1, i2, i3, i4, i5, i6, i7, i8, 0] : List (Fin 9)).Perm
      [0, i1, i2, i3, i4, i5, i6, i7, i8] := by
    have h1 : ([i1, i2, i3, i4, i5, i6, i7, i8, 0] : List (Fin 9)) =
        [i1, i2, i3, i4, i5, i6, i7, i8] ++ [0] := rfl
    have h2 : ([0, i1, i2, i3, i4, i5, i6, i7, i8] : List (Fin 9)) =
        [0] ++ [i1, i2, i3, i4, i5, i6, i7, i8] := rfl
    rw [h1, h2]
    exact List.perm_append_comm
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def, hQ_sup]
    exact (hperm.nodup_iff.mpr hnodup).map hcyc
  have hP_sup : P.support = [cyc 0, h, cyc i1] := rfl
  have h01_ne : cyc 0 ≠ cyc i1 := fun he => by
    have := hcyc he; subst this; simp [List.nodup_cons] at hnodup
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_sup]
    simp [h01_ne, hdisj h hhH i1, (hdisj h hhH 0).symm]
  have hdisj_PQ : P.support.tail.Disjoint Q.reverse.support.dropLast := by
    intro z hzP hzQ
    have hzQ' : z ∈ Q.support := by simpa using List.mem_of_mem_dropLast hzQ
    rw [hP_sup, List.tail_cons] at hzP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
    rcases hzP with rfl | rfl
    · rw [hQ_sup] at hzQ'
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hzQ'
      exact hdisj z hhH k hk.symm
    · have hnd := hQ_path.reverse.support_nodup
      have hlast : Q.reverse.support.dropLast ++ [cyc i1] = Q.reverse.support := by
        simpa [Walk.getLast_support] using List.dropLast_append_getLast (Walk.support_ne_nil Q.reverse)
      rw [← hlast, List.nodup_append] at hnd
      exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
  have hP_len : P.length = 2 := rfl
  have hQ_len : Q.reverse.length = 8 := by rw [Walk.length_reverse]; rfl
  exact false_of_two_paths hmax hP_path hQ_path.reverse hdisj_PQ (by omega) (by omega) (by omega)

/-- **Kills `1 ~ 5` in `Cone G`, `L = 9`:**
`0 - 4 - 5 - 1 - 2 - 3 - HPath(3,6) - 6 - 7 - 8 - 0` has length `≥ 10`. -/
theorem no_cross_15_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3A : AttIdx G cyc H 3) (h6A : AttIdx G cyc H 6) :
    ¬ G.Adj (cyc 1) (cyc 5) := by
  intro h15
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  obtain ⟨hp36, hm36⟩ := exists_HPath hmax.1.2.1 hconn hdisj h3A h6A (by decide)
  exact false_of_univ_zero_and_split_HPath hmax hdisj huniv0
    (i1 := 4) (i2 := 5) (i3 := 1) (i4 := 2) (i5 := 3) (i6 := 6) (i7 := 7) (i8 := 8)
    (by decide)
    (hcyc_adj 4) h15.symm (hcyc_adj 1) (hcyc_adj 2) hp36 hm36 (hcyc_adj 6) (hcyc_adj 7)

/-- **Kills `4 ~ 8` in `Cone G`, `L = 9`:**
`0 - 7 - 8 - 4 - 5 - 6 - HPath(6,3) - 3 - 2 - 1 - 0` has length `≥ 10`. -/
theorem no_cross_48_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3A : AttIdx G cyc H 3) (h6A : AttIdx G cyc H 6) :
    ¬ G.Adj (cyc 4) (cyc 8) := by
  intro h48
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  obtain ⟨hp63, hm63⟩ := exists_HPath hmax.1.2.1 hconn hdisj h6A h3A (by decide)
  exact false_of_univ_zero_and_split_HPath hmax hdisj huniv0
    (i1 := 7) (i2 := 8) (i3 := 4) (i4 := 5) (i5 := 6) (i6 := 3) (i7 := 2) (i8 := 1)
    (by decide)
    (hcyc_adj 7) h48.symm (hcyc_adj 4) (hcyc_adj 5) hp63 hm63 (hcyc_adj 2).symm (hcyc_adj 1).symm

/-- **Kills `1 ~ 8` in `Cone G`, `L = 9`:**
`0 - 2 - 1 - 8 - 7 - 6 - HPath(6,3) - 3 - 4 - 5 - 0` has length `≥ 10`. -/
theorem no_cross_18_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (h3A : AttIdx G cyc H 3) (h6A : AttIdx G cyc H 6) :
    ¬ G.Adj (cyc 1) (cyc 8) := by
  intro h18
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  obtain ⟨hp63, hm63⟩ := exists_HPath hmax.1.2.1 hconn hdisj h6A h3A (by decide)
  exact false_of_univ_zero_and_split_HPath hmax hdisj huniv0
    (i1 := 2) (i2 := 1) (i3 := 8) (i4 := 7) (i5 := 6) (i6 := 3) (i7 := 4) (i8 := 5)
    (by decide)
    (hcyc_adj 1).symm h18 (hcyc_adj 7).symm (hcyc_adj 6).symm hp63 hm63 (hcyc_adj 3) (hcyc_adj 4)

/-- **Kills `7 ~ 2` in `Cone G`, `L = 9`** (using `deg_{G - {0}}(cyc 1) ≥ 2`
and universality of `cyc 0` to `H`). -/
theorem no_cross_72_cone {G : SimpleGraph V} {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc t = y)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y) :
    ¬ G.Adj (cyc 7) (cyc 2) := by
  intro h72
  have hcyc_adj : ∀ i : Fin 9, G.Adj (cyc i) (cyc (cSucc i)) := hmax.1.2.2
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have hno15 := no_cross_15_cone hmax hconn hdisj huniv0 h3A h6A
  have hno18 := no_cross_18_cone hmax hconn hdisj huniv0 h3A h6A
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hB : (AttSet G cyc H).image (@cSucc 9) = ({1, 4, 7} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hmemU : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) → cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  -- `1 ~ 3` gives `0 - h6 - 6 - 5 - 4 - 3 - 1 - 2 - 7 - 8 - 0`.
  have hno13 : ¬ G.Adj (cyc 1) (cyc 3) := by
    intro h13
    obtain ⟨h6, hh6H, h6h⟩ := h6A
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh6H (hunivH h6 hh6H)
      (i1 := 6) (i2 := 5) (i3 := 4) (i4 := 3) (i5 := 1) (i6 := 2) (i7 := 7) (i8 := 8)
      (by decide)
      h6h.symm (hcyc_adj 5).symm (hcyc_adj 4).symm (hcyc_adj 3).symm h13.symm
      (hcyc_adj 1) h72.symm (hcyc_adj 7)
  -- `1 ~ 6` gives `0 - h3 - 3 - 4 - 5 - 6 - 1 - 2 - 7 - 8 - 0`.
  have hno16 : ¬ G.Adj (cyc 1) (cyc 6) := by
    intro h16
    obtain ⟨h3, hh3H, h3h⟩ := h3A
    exact false_of_univ_zero_and_eight_path hmax hdisj huniv0 hh3H (hunivH h3 hh3H)
      (i1 := 3) (i2 := 4) (i3 := 5) (i4 := 6) (i5 := 1) (i6 := 2) (i7 := 7) (i8 := 8)
      (by decide)
      h3h.symm (hcyc_adj 3) (hcyc_adj 4) (hcyc_adj 5) h16.symm
      (hcyc_adj 1) h72.symm (hcyc_adj 7)
  -- Therefore the only neighbor of `cyc 1` outside `{cyc 0}` is `cyc 2`, contradicting `deg ≥ 2`!
  obtain ⟨S, hScard, hS⟩ := hdeg2_1
  have hsub : S ⊆ ({cyc 2} : Finset V) := by
    intro y hy
    obtain ⟨hne0, h1y⟩ := hS y hy
    by_cases hyH : y ∈ H
    · exact absurd (false_of_att_consec hmax hconn hdisj h0A ⟨y, hyH, h1y⟩) id
    · obtain ⟨t, rfl⟩ := hsingle y hyH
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
  have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- **Corollary: in normalized `Cone G`, `L = 9`, `r = 3`, `1`-toughness forces
`cyc 4 ~ cyc 2 ∨ cyc 7 ~ cyc 5`!** -/
theorem cone_L9_cross_edge_forces_42_or_75 {G : SimpleGraph V}
    {cyc : Fin 9 → V} {H : Finset V}
    (hmax : IsLongestCycle G 9 cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin 9, x ≠ cyc i)
    (hHne : H.Nonempty)
    (huniv0 : ∀ i : Fin 9, i ≠ 0 → G.Adj (cyc 0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc 0) h)
    (hA : AttSet G cyc H = ({0, 3, 6} : Finset (Fin 9)))
    (hsingle : ∀ y : V, y ∉ H → ∃ t : Fin 9, cyc t = y)
    (htough : NotInK G)
    (hdeg2_1 : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc 0 ∧ G.Adj (cyc 1) y) :
    G.Adj (cyc 4) (cyc 2) ∨ G.Adj (cyc 7) (cyc 5) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hno42, hno75⟩ := hno
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h0A : AttIdx G cyc H 0 := mem_AttSet.mp (by rw [hA]; decide)
  have h3A : AttIdx G cyc H 3 := mem_AttSet.mp (by rw [hA]; decide)
  have h6A : AttIdx G cyc H 6 := mem_AttSet.mp (by rw [hA]; decide)
  have hno15 := no_cross_15_cone hmax hconn hdisj huniv0 h3A h6A
  have hno48 := no_cross_48_cone hmax hconn hdisj huniv0 h3A h6A
  have hno18 := no_cross_18_cone hmax hconn hdisj huniv0 h3A h6A
  have hno72 := no_cross_72_cone hmax hconn hdisj huniv0 hunivH hA hsingle hdeg2_1
  let Vset : Finset V := Vatt G cyc H
  have hV_eq : Vset = ({cyc 0, cyc 3, cyc 6} : Finset V) := by
    ext y
    rw [mem_Vatt]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hm : i ∈ ({0, 3, 6} : Finset (Fin 9)) := hA ▸ mem_AttSet.mpr hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl <;> simp
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, h0A, rfl⟩
      · exact ⟨3, h3A, rfl⟩
      · exact ⟨6, h6A, rfl⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hB : (AttSet G cyc H).image (@cSucc 9) = ({1, 4, 7} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hC : (AttSet G cyc H).image (@cPred 9) = ({8, 2, 5} : Finset (Fin 9)) := by
    rw [hA]; decide
  have hmemU : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) → cyc k ∈ USucc G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact mem_USucc.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  have hmemW : ∀ k : Fin 9, k ∈ ({8, 2, 5} : Finset (Fin 9)) → cyc k ∈ WPred G cyc H := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hk)
    exact mem_WPred.mpr ⟨j, mem_AttSet.mp hj, rfl⟩
  -- With all 6 cross-edges absent, `G - Vset` separates `H`, `{1,2}`, `{4,5}`, `{7,8}`
  -- giving `≥ 4 > 3 = |Vset|` components, contradicting `NotInK G`!
  have hV_ne : Vset.Nonempty := ⟨cyc 0, mem_Vatt.mpr ⟨0, h0A, rfl⟩⟩
  have hseg_closed : ∀ (p q : Fin 9),
      (∀ y ∈ H, ¬ G.Adj (cyc p) y) → (∀ y ∈ H, ¬ G.Adj (cyc q) y) →
      (∀ t : Fin 9, t ≠ 0 → t ≠ 3 → t ≠ 6 → t ≠ p → t ≠ q →
        ¬ G.Adj (cyc p) (cyc t) ∧ ¬ G.Adj (cyc q) (cyc t)) →
      ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b →
      (a.val = cyc p ∨ a.val = cyc q) →
      (b.val = cyc p ∨ b.val = cyc q) := by
    intro p q hpH hqH hno_out a b w ha
    induction w with
    | nil => exact ha
    | @cons x y z hadj _ ih =>
      apply ih
      have hy_notH : y.val ∉ H := by
        intro hyH
        rcases ha with hx | hx
        · exact hpH y.val hyH (hx ▸ hadj)
        · exact hqH y.val hyH (hx ▸ hadj)
      obtain ⟨t, ht⟩ := hsingle y.val hy_notH
      have hxy : G.Adj x.val (cyc t) := by rw [ht]; exact hadj
      by_cases htV : t = 0 ∨ t = 3 ∨ t = 6
      · exfalso
        have hmemV : y.val ∈ Vset := by
          refine mem_Vatt.mpr ⟨t, ?_, ht⟩
          rcases htV with rfl | rfl | rfl
          · exact h0A
          · exact h3A
          · exact h6A
        exact y.property hmemV
      · push Not at htV
        by_cases htpq : t = p ∨ t = q
        · rcases htpq with rfl | rfl
          · exact Or.inl ht.symm
          · exact Or.inr ht.symm
        · push Not at htpq
          have ⟨hp_no, hq_no⟩ := hno_out t htV.1 htV.2.1 htV.2.2 htpq.1 htpq.2
          rcases ha with hx | hx
          · exact (hp_no (hx ▸ hxy)).elim
          · exact (hq_no (hx ▸ hxy)).elim
  have hnotH_B : ∀ k : Fin 9, k ∈ ({1, 4, 7} : Finset (Fin 9)) →
      ∀ y ∈ H, ¬ G.Adj (cyc k) y := by
    intro k hk y hyH h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hk)
    exact false_of_att_consec hmax hconn hdisj (mem_AttSet.mp hj) ⟨y, hyH, h⟩
  have hnotH_C : ∀ k : Fin 9, k ∈ ({8, 2, 5} : Finset (Fin 9)) →
      ∀ y ∈ H, ¬ G.Adj (cyc k) y := by
    intro k hk y hyH h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hk)
    have hpred : AttIdx G cyc H (cPred j) := ⟨y, hyH, h⟩
    exact false_of_att_consec hmax hconn hdisj hpred (by rw [cSucc_cPred]; exact mem_AttSet.mp hj)
  have h12_closed : ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b →
      (a.val = cyc 1 ∨ a.val = cyc 2) → (b.val = cyc 1 ∨ b.val = cyc 2) :=
    hseg_closed 1 2 (hnotH_B 1 (by decide)) (hnotH_C 2 (by decide)) (by
      intro t ht0 ht3 ht6 ht1 ht2
      fin_cases t
      · exact absurd rfl ht0
      · exact absurd rfl ht1
      · exact absurd rfl ht2
      · exact absurd rfl ht3
      · exact ⟨fun h => hU_indep (hmemU 1 (by decide)) (hmemU 4 (by decide)) (G.ne_of_adj h) h,
               fun h => hno42 h.symm⟩
      · exact ⟨hno15, fun h => hW_indep (hmemW 2 (by decide)) (hmemW 5 (by decide)) (G.ne_of_adj h) h⟩
      · exact absurd rfl ht6
      · exact ⟨fun h => hU_indep (hmemU 1 (by decide)) (hmemU 7 (by decide)) (G.ne_of_adj h) h,
               fun h => hno72 h.symm⟩
      · exact ⟨hno18, fun h => hW_indep (hmemW 2 (by decide)) (hmemW 8 (by decide)) (G.ne_of_adj h) h⟩)
  have h45_closed : ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b →
      (a.val = cyc 4 ∨ a.val = cyc 5) → (b.val = cyc 4 ∨ b.val = cyc 5) :=
    hseg_closed 4 5 (hnotH_B 4 (by decide)) (hnotH_C 5 (by decide)) (by
      intro t ht0 ht3 ht6 ht4 ht5
      fin_cases t
      · exact absurd rfl ht0
      · exact ⟨fun h => hU_indep (hmemU 4 (by decide)) (hmemU 1 (by decide)) (G.ne_of_adj h) h,
               fun h => hno15 h.symm⟩
      · exact ⟨hno42, fun h => hW_indep (hmemW 5 (by decide)) (hmemW 2 (by decide)) (G.ne_of_adj h) h⟩
      · exact absurd rfl ht3
      · exact absurd rfl ht4
      · exact absurd rfl ht5
      · exact absurd rfl ht6
      · exact ⟨fun h => hU_indep (hmemU 4 (by decide)) (hmemU 7 (by decide)) (G.ne_of_adj h) h,
               fun h => hno75 h.symm⟩
      · exact ⟨hno48, fun h => hW_indep (hmemW 5 (by decide)) (hmemW 8 (by decide)) (G.ne_of_adj h) h⟩)
  have h78_closed : ∀ {a b : {x : V // x ∈ (Vset : Set V)ᶜ}},
      (G.induce ((Vset : Set V)ᶜ)).Walk a b →
      (a.val = cyc 7 ∨ a.val = cyc 8) → (b.val = cyc 7 ∨ b.val = cyc 8) :=
    hseg_closed 7 8 (hnotH_B 7 (by decide)) (hnotH_C 8 (by decide)) (by
      intro t ht0 ht3 ht6 ht7 ht8
      fin_cases t
      · exact absurd rfl ht0
      · exact ⟨fun h => hU_indep (hmemU 7 (by decide)) (hmemU 1 (by decide)) (G.ne_of_adj h) h,
               fun h => hno18 h.symm⟩
      · exact ⟨hno72, fun h => hW_indep (hmemW 8 (by decide)) (hmemW 2 (by decide)) (G.ne_of_adj h) h⟩
      · exact absurd rfl ht3
      · exact ⟨fun h => hU_indep (hmemU 7 (by decide)) (hmemU 4 (by decide)) (G.ne_of_adj h) h,
               fun h => hno48 h.symm⟩
      · exact ⟨hno75, fun h => hW_indep (hmemW 8 (by decide)) (hmemW 5 (by decide)) (G.ne_of_adj h) h⟩
      · exact absurd rfl ht6
      · exact absurd rfl ht7
      · exact absurd rfl ht8)
  obtain ⟨h0, hh0⟩ := hHne
  have hh0_notV : h0 ∉ Vset := not_mem_Vatt_of_mem_H hdisj hh0
  have hnotV : ∀ k : Fin 9, k ≠ 0 → k ≠ 3 → k ≠ 6 → cyc k ∉ Vset := by
    intro k h0' h3' h6' hm
    rw [hV_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he | he
    · exact h0' (hcyc he)
    · exact h3' (hcyc he)
    · exact h6' (hcyc he)
  let S : Finset V := {h0, cyc 1, cyc 4, cyc 7}
  have hS_notV : ∀ x ∈ S, x ∉ Vset := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hh0_notV
    · exact hnotV 1 (by decide) (by decide) (by decide)
    · exact hnotV 4 (by decide) (by decide) (by decide)
    · exact hnotV 7 (by decide) (by decide) (by decide)
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by
          simp [hdisj h0 hh0 1, hdisj h0 hh0 4, hdisj h0 hh0 7]),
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
    · rcases h12_closed w.reverse (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 1 he) id
      · exact absurd (hdisj _ hh0 2 he) id
    · rcases h45_closed w.reverse (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 4 he) id
      · exact absurd (hdisj _ hh0 5 he) id
    · rcases h78_closed w.reverse (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 7 he) id
      · exact absurd (hdisj _ hh0 8 he) id
    · rcases h12_closed w (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 1 he) id
      · exact absurd (hdisj _ hh0 2 he) id
    · rfl
    · rcases h12_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rcases h12_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rcases h45_closed w (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 4 he) id
      · exact absurd (hdisj _ hh0 5 he) id
    · rcases h45_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rfl
    · rcases h45_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rcases h78_closed w (Or.inl rfl) with he | he
      · exact absurd (hdisj _ hh0 7 he) id
      · exact absurd (hdisj _ hh0 8 he) id
    · rcases h78_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rcases h78_closed w (Or.inl rfl) with he | he
      · exact absurd (hcyc he) (by decide)
      · exact absurd (hcyc he) (by decide)
    · rfl
  have hle_comp := Nat.card_le_card_of_injective f hf_inj
  have hdom_card : Nat.card {x : V // x ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdom_card, hScard] at hle_comp
  have ht := htough Vset (by rw [hV_eq]; simp)
  omega

end ProofGen.Conjecture199.BJLemmaVConeL9