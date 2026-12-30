import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 2`, ALL `L ≥ 6`: Pair Obstruction `Arc` Upgrades (Module #199)

Upgrades Modules #130 (`cone_not_adj_u0_a1_of_w0_u1`), #131 (`cone_not_adj_wlast_alast_of_ulast_wprev`),
and #134 (`cone_L2r2_adj_seg0_not_u0_a1`) to **arbitrary `Arc`s with ZERO `hsingle` assumption**!

1. **`cone_not_adj_u0_a1_of_w0_u1_arc`**:
   If `h ∈ H` is adjacent to `cyc i0` and `cyc a1` (`pos i0 a1 = 3`), and
   `B : Arc (cPred a1) → (cSucc a1)`, then **`¬ G.Adj (cyc (cSucc i0)) (cyc a1)`**!
   Cycle: `i0 — C[i0, u1] (rev) — u1 — B.symm — w0 — u0 — a1 — h — i0` (length `≥ L + 1 > L`).
2. **`cone_not_adj_wlast_alast_of_ulast_wprev_arc`**:
   Exact mirror under `cyc' j := cyc (-j)`.
3. **`cone_L2r2_adj_seg0_not_u0_a1_multi`**:
   Zero-`hsingle` upgrade of Module #134 pairing Module #198
   (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with `cone_not_adj_u0_a1_of_w0_u1_arc`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConePairObsArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJLemmaVConeU0WArc
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Zero-`hsingle`, ALL `r ≥ 2`, ALL `L ≥ 6`:**
`i0 ~ h`, `a1 ~ h`, `pos i0 a1 = 3`, `B : Arc w0 → u1` ⇒ **`¬ G.Adj (cyc u0) (cyc a1)`** (Module #199). -/
theorem cone_not_adj_u0_a1_of_w0_u1_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hL6 : 6 ≤ L)
    (hpos_a1 : pos i0 a1 = 3)
    (B : Arc G cyc H (cyc (cPred a1)) (cyc (cSucc a1))) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc a1) := by
  intro hu0_a1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  let u0 : Fin L := cSucc i0
  let w0 : Fin L := cPred a1
  let u1 : Fin L := cSucc a1
  have hp_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 w0 = 2 := by
    have hne : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have := pos_cPred_of_ne (base := i0) (a := a1) hne
    change pos i0 (cPred a1) = 2; omega
  have hp_u1 : pos i0 u1 = 4 := by
    have := hsucc_lt a1 (by omega); change pos i0 (cSucc a1) = 4; omega
  have h_u0_w0 : G.Adj (cyc u0) (cyc w0) := by
    have he : cSucc u0 = w0 := pos_injective i0 (by have := hsucc_lt u0 (by omega); omega)
    exact he ▸ hcyc_adj u0
  -- Build `P : cyc i0 → cyc a1`: `s.reverse` (`i0 → u1`), then `B.symm` (`u1 → w0`), then `w0 → u0 → a1`.
  -- Build `Q : cyc a1 → cyc i0`: `a1 → h → i0` (length 2!).
  let s : G.Walk (cyc u1) (cyc i0) := cycSegWalk hc u1 i0
  let P : G.Walk (cyc i0) (cyc a1) :=
    s.reverse.append (B.symm.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_a1 Walk.nil)))
  let Q : G.Walk (cyc a1) (cyc i0) := Walk.cons ha1h (Walk.cons h0h.symm Walk.nil)
  have hs_len : s.length = L - 4 := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 u1 i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i0 w0 = pos i0 u1 := congrArg (pos i0) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P]
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil, Arc.symm]
    omega
  have hQ_len : Q.length = 2 := rfl
  have hpos_iter : ∀ (x : Fin L) (k : ℕ), pos i0 x + k < L → pos i0 (next^[k] x) = pos i0 x + k := by
    intro x k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hlt; rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne_i0 : next (next^[k] x) ≠ i0 := by
        intro he
        have : next^[k] x = cPred i0 := by
          have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i0) this
        have := BJCompLemma5.pos_cPred_self hL i0; omega
      rw [show next (next^[k] x) = cSucc (next^[k] x) from (cSucc_eq_next _).symm,
          pos_cSucc_of_ne (base := i0) hne_i0, hprev]; omega
  have hs_sup : ∀ z ∈ s.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ 4 ≤ pos i0 k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist u1 i0 = L - 4 := by
      have := fdist_eq_wrap_of_pos_gt i0 u1 i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hj_le : j ≤ L - 4 := by have := List.mem_range.mp hj_lt; omega
    by_cases htop : j = L - 4
    · subst htop; exact ⟨next^[L - 4] u1, rfl, Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter u1 j (by omega)
      exact ⟨next^[j] u1, rfl, Or.inr (by omega)⟩
  have htail_nd : (B.symm.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_a1 Walk.nil))).support.Nodup := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil]
    refine List.nodup_append.mpr ⟨B.symm.isPath.support_nodup, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro he
        have hp : pos i0 u0 = pos i0 a1 := congrArg (pos i0) (hcyc he); omega,
        List.nodup_singleton _⟩
    · intro z hz1 w hz2 hzw; subst hzw
      have hz1' : z ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hz1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hz1' ⟨u0, rfl⟩ with he | he
        · have hp : pos i0 u0 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 u0 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
      · rcases arc_mem_support_Cmem_eq B hz1' ⟨a1, rfl⟩ with he | he
        · have hp : pos i0 a1 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 a1 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]
    rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc u1 i0).reverse.support_nodup, htail_nd.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨k, rfl, hk⟩ := hs_sup z hz1
    have hmem : cyc k ∈ (B.symm.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_a1 Walk.nil))).support :=
      List.mem_of_mem_tail hz2
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil] at hmem
    rcases List.mem_append.mp hmem with hB | hT
    · have hB' : cyc k ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
      rcases arc_mem_support_Cmem_eq B hB' ⟨k, rfl⟩ with he | he
      · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he)
        rcases hk with rfl | hge
        · rw [pos_self] at hp; omega
        · omega
      · have hku : k = u1 := hcyc he; subst hku
        exact start_not_mem_tail (Walk.IsPath.mk' htail_nd) hz2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with he | he
      · have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc he)
        rcases hk with rfl | hge
        · rw [pos_self] at hp; omega
        · omega
      · have hp : pos i0 k = pos i0 a1 := congrArg (pos i0) (hcyc he)
        rcases hk with rfl | hge
        · rw [pos_self] at hp; omega
        · omega
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def]
    change ([cyc a1, h, cyc i0] : List V).Nodup
    have hne_ai : a1 ≠ i0 := fun he => by rw [he, pos_self] at hpos_a1; omega
    simp [Ne.symm (hdisj h hhH a1), hdisj h hhH i0, hcyc.ne hne_ai]
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | hrest
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨k, rfl, _⟩ := hs_sup z h1; exact hdisj _ hzH k rfl
    · have hm : z ∈ (B.symm.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_a1 Walk.nil))).support :=
        List.mem_of_mem_tail hrest
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil] at hm
      rcases List.mem_append.mp hm with hB | hT
      · have hB' : z ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
        by_cases hzw : z = cyc w0
        · exact hdisj _ (hzw ▸ hzH) w0 rfl
        · by_cases hzu : z = cyc u1
          · exact hdisj _ (hzu ▸ hzH) u1 rfl
          · exact (B.interior z hB' hzw hzu).2 hzH
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · exact hdisj _ hzH u0 rfl
        · exact hdisj _ hzH a1 rfl
  have hdisj_PQ : P.support.tail.Disjoint Q.reverse.support.dropLast := by
    intro z hzP hzQ
    have hQs : Q.reverse.support.dropLast = [cyc i0, h] := rfl
    rw [hQs] at hzQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzQ
    rcases hzQ with rfl | rfl
    · exact start_not_mem_tail hP_path hzP
    · exact hP_not_H z (List.mem_of_mem_tail hzP) hhH
  exact false_of_two_paths hmax hP_path hQ_path.reverse hdisj_PQ
    (by omega) (by rw [Walk.length_reverse]; omega) (by rw [Walk.length_reverse]; omega)

/-- **Zero-`hsingle`, ALL `r ≥ 2`, ALL `L ≥ 6` mirror:**
`i0 ~ h`, `a ~ h`, `pos i0 a = L - 3`, `B : Arc (cSucc a) → (cPred a)` ⇒
**`¬ G.Adj (cyc (cPred i0)) (cyc a)`** (Module #199). -/
theorem cone_not_adj_wlast_alast_of_ulast_wprev_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (hah : G.Adj (cyc a) h)
    (hL6 : 6 ≤ L)
    (hpos_a : pos i0 a = L - 3)
    (B : Arc G cyc H (cyc (cSucc a)) (cyc (cPred a))) :
    ¬ G.Adj (cyc (cPred i0)) (cyc a) := by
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
  have hpos_a' : pos (-i0) (-a) = 3 := by
    rw [hpos_neg]
    have hsum := fdist_add_fdist_eq (i := i0) (j := a) (fun he => by rw [he, pos_self] at hpos_a; omega)
    change fdist i0 a = L - 3 at hpos_a; omega
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨j, hj⟩ => ⟨-j, by simpa [cyc'] using hj⟩⟩
  let B' : Arc G cyc' H (cyc' (cPred (-a))) (cyc' (cSucc (-a))) :=
    { p := B.p.copy (by simp [cyc', hneg_cPred, neg_neg]) (by simp [cyc', hneg_cSucc, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.interior z hz (by simpa [cyc', hneg_cPred, neg_neg] using h1)
                                  (by simpa [cyc', hneg_cSucc, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  intro hadj
  exact cone_not_adj_u0_a1_of_w0_u1_arc hmax' hdisj' hhH
    (by simpa [cyc', neg_neg] using h0h)
    (by simpa [cyc', neg_neg] using hah)
    hL6 hpos_a' B'
    (by simpa [cyc', hneg_cSucc, neg_neg] using hadj)

/-- **Zero-`hsingle` upgrade of Module #134 (`cone_L2r2_adj_seg0_not_u0_a1`, Module #199):**
For ALL `r ≥ 3`, `L = 2r + 2`, arbitrary off-cycle components of `G - (C ∪ H)`,
if segment 0 is `(i0, u0, w0, a1)` and segment 1 is `(a1, u1, w1, b1)`, then
`¬ G.Adj (cyc u0) (cyc a1)` follows unconditionally! -/
theorem cone_L2r2_adj_seg0_not_u0_a1_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    (htough : NotInK G)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (ha1_att : AttIdx G cyc H a1) (hb1_att : AttIdx G cyc H b1)
    (ha1_ne : a1 ≠ i0) (hb1_ne : b1 ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist a1 b1 = 3)
    (hord : pos i0 a1 < pos i0 b1)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred b1) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc a1) := by
  obtain ⟨B⟩ := cone_L2r2_forces_u2_w1_arc_of_seg0 hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv ha1_att hb1_att ha1_ne hb1_ne
    hf3 hord (by omega) hu0 hu1 hu_ne hw0 hw1 hw_ne
  exact cone_not_adj_u0_a1_of_w0_u1_arc hmax hdisj hhH h0h ha1h (by omega) hpos_a1 B.symm

end ProofGen.Conjecture199.BJLemmaVConePairObsArc
