import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 4`, `L = 2r + 2`: Adjacent-Segment `w1 ≁ a1` Kill (Module #210)

For **ALL `r ≥ 4`**, **ALL `L ≥ 8`** (in particular `L = 2r + 2`), arbitrary
off-cycle components of `G - (C ∪ H)` (**ZERO `hsingle` assumption**), when
segment 0 is `(i0, u0, w0, a1)` and segment 1 is `(a1, u1, w1, b1)` (`pos i0 a1 = 3`,
`pos i0 b1 = 6`):

1. **`cone_not_adj_w1_a1_of_u0_b1_and_u1_w0_arc`**:
   If `h ∈ H` joins `i0` and `a1`, `B : Arc u1 → w0` (forced by **Module #198**),
   and `cyc u0 ~ cyc b1`, then **`¬ G.Adj (cyc w1) (cyc a1)`**!
   Spanning cycle (length `≥ L + 1 > L`):
     `i0 — C[i0, b1] (rev) — b1 — u0 — w0 — B.symm — u1 — w1 — a1 — h — i0`.
2. **`cone_L2r2_adj_seg0_not_w1_a1_of_u0_b1_multi`**:
   Direct zero-`hsingle` corollary pairing **Module #198**
   (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with the theorem above!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1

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

/-- **Zero-`hsingle`, ALL `r ≥ 4`, ALL `L ≥ 8`:**
`i0 ~ h`, `a1 ~ h`, `pos i0 a1 = 3`, `pos i0 b1 = 6`, `B : Arc u1 → w0`,
`u0 ~ b1` ⇒ **`¬ G.Adj (cyc w1) (cyc a1)`** (Module #210). -/
theorem cone_not_adj_w1_a1_of_u0_b1_and_u1_w0_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 b1 : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hL8 : 8 ≤ L)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_b1 : pos i0 b1 = 6)
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred a1)))
    (hu0_b1 : G.Adj (cyc (cSucc i0)) (cyc b1)) :
    ¬ G.Adj (cyc (cPred b1)) (cyc a1) := by
  intro hw1_a1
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
  let w1 : Fin L := cPred b1
  have hp_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 w0 = 2 := by
    have hne : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have := pos_cPred_of_ne (base := i0) (a := a1) hne
    change pos i0 (cPred a1) = 2; omega
  have hp_u1 : pos i0 u1 = 4 := by
    have := hsucc_lt a1 (by omega); change pos i0 (cSucc a1) = 4; omega
  have hp_w1 : pos i0 w1 = 5 := by
    have hne : i0 ≠ b1 := fun h => by rw [← h, pos_self] at hpos_b1; omega
    have := pos_cPred_of_ne (base := i0) (a := b1) hne
    change pos i0 (cPred b1) = 5; omega
  have h_u0_w0 : G.Adj (cyc u0) (cyc w0) := by
    have he : cSucc u0 = w0 := pos_injective i0 (by have := hsucc_lt u0 (by omega); omega)
    exact he ▸ hcyc_adj u0
  have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
    have he : cSucc u1 = w1 := pos_injective i0 (by have := hsucc_lt u1 (by omega); omega)
    exact he ▸ hcyc_adj u1
  let s : G.Walk (cyc b1) (cyc i0) := cycSegWalk hc b1 i0
  let tail : G.Walk (cyc b1) (cyc a1) :=
    Walk.cons hu0_b1.symm (Walk.cons h_u0_w0
      (B.symm.p.append (Walk.cons h_u1_w1 (Walk.cons hw1_a1 Walk.nil))))
  let P : G.Walk (cyc i0) (cyc a1) := s.reverse.append tail
  let Q : G.Walk (cyc a1) (cyc i0) := Walk.cons ha1h (Walk.cons h0h.symm Walk.nil)
  have hs_len : s.length = L - 6 := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 b1 i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i0 u1 = pos i0 w0 :=
      congrArg (pos i0) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P, tail]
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
  have hs_sup : ∀ z ∈ s.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ 6 ≤ pos i0 k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist b1 i0 = L - 6 := by
      have := fdist_eq_wrap_of_pos_gt i0 b1 i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hj_le : j ≤ L - 6 := by have := List.mem_range.mp hj_lt; omega
    by_cases htop : j = L - 6
    · subst htop; exact ⟨next^[L - 6] b1, rfl, Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter b1 j (by omega)
      exact ⟨next^[j] b1, rfl, Or.inr (by omega)⟩
  have hBtail_nd : (B.symm.p.append (Walk.cons h_u1_w1 (Walk.cons hw1_a1 Walk.nil))).support.Nodup := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_nil]
    refine List.nodup_append.mpr ⟨B.symm.isPath.support_nodup, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro he; have hp : pos i0 w1 = pos i0 a1 := congrArg (pos i0) (hcyc he); omega,
        List.nodup_singleton _⟩
    · intro z hz1 w hz2 hzw; subst hzw
      have hz1' : z ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hz1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hz1' ⟨w1, rfl⟩ with he | he
        · have hp : pos i0 w1 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 w1 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
      · rcases arc_mem_support_Cmem_eq B hz1' ⟨a1, rfl⟩ with he | he
        · have hp : pos i0 a1 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 a1 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
  have htail_nd : tail.support.Nodup := by
    dsimp only [tail]; simp only [Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hBtail_nd⟩⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨hcyc.ne (fun he => by have hp : pos i0 b1 = pos i0 u0 := congrArg (pos i0) he; omega), ?_⟩
      intro hm; rw [Walk.support_append, Walk.support_cons, List.tail_cons,
        Walk.support_cons, Walk.support_nil] at hm
      rcases List.mem_append.mp hm with hB | hT
      · have hB' : cyc b1 ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
        rcases arc_mem_support_Cmem_eq B hB' ⟨b1, rfl⟩ with he | he
        · have hp : pos i0 b1 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 b1 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with he | he
        · have hp : pos i0 b1 = pos i0 w1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 b1 = pos i0 a1 := congrArg (pos i0) (hcyc he); omega
    · intro hm; rw [Walk.support_append, Walk.support_cons, List.tail_cons,
        Walk.support_cons, Walk.support_nil] at hm
      rcases List.mem_append.mp hm with hB | hT
      · have hB' : cyc u0 ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
        rcases arc_mem_support_Cmem_eq B hB' ⟨u0, rfl⟩ with he | he
        · have hp : pos i0 u0 = pos i0 u1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 u0 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with he | he
        · have hp : pos i0 u0 = pos i0 w1 := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 u0 = pos i0 a1 := congrArg (pos i0) (hcyc he); omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc b1 i0).reverse.support_nodup, htail_nd.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨k, rfl, hk⟩ := hs_sup z hz1
    have hmem : cyc k ∈ tail.support := List.mem_of_mem_tail hz2
    dsimp only [tail] at hmem
    simp only [Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with he | he | hBT
    · have hkb : k = b1 := hcyc he; subst hkb
      exact start_not_mem_tail (Walk.IsPath.mk' htail_nd) hz2
    · have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc he)
      rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
    · rw [Walk.support_append, Walk.support_cons, List.tail_cons,
        Walk.support_cons, Walk.support_nil] at hBT
      rcases List.mem_append.mp hBT with hB | hT
      · have hB' : cyc k ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
        rcases arc_mem_support_Cmem_eq B hB' ⟨k, rfl⟩ with he | he
        · have hp : pos i0 k = pos i0 u1 := congrArg (pos i0) (hcyc he)
          rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
        · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he)
          rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with he | he
        · have hp : pos i0 k = pos i0 w1 := congrArg (pos i0) (hcyc he)
          rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
        · have hp : pos i0 k = pos i0 a1 := congrArg (pos i0) (hcyc he)
          rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def]; change ([cyc a1, h, cyc i0] : List V).Nodup
    have hne_ai : a1 ≠ i0 := fun he => by rw [he, pos_self] at hpos_a1; omega
    simp [Ne.symm (hdisj h hhH a1), hdisj h hhH i0, hcyc.ne hne_ai]
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | hrest
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨k, rfl, _⟩ := hs_sup z h1; exact hdisj _ hzH k rfl
    · have hm : z ∈ tail.support := List.mem_of_mem_tail hrest
      dsimp only [tail] at hm; simp only [Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | rfl | hBT
      · exact hdisj _ hzH b1 rfl
      · exact hdisj _ hzH u0 rfl
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons,
          Walk.support_cons, Walk.support_nil] at hBT
        rcases List.mem_append.mp hBT with hB | hT
        · have hB' : z ∈ B.p.support := by simpa [Arc.symm, Walk.support_reverse] using hB
          by_cases hzu : z = cyc u1
          · exact hdisj _ (hzu ▸ hzH) u1 rfl
          · by_cases hzw : z = cyc w0
            · exact hdisj _ (hzw ▸ hzH) w0 rfl
            · exact (B.interior z hB' hzu hzw).2 hzH
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl
          · exact hdisj _ hzH w1 rfl
          · exact hdisj _ hzH a1 rfl
  have hdisj_PQ : P.support.tail.Disjoint Q.support.tail := by
    intro z hzP hzQ
    have hQs : Q.support.tail = [h, cyc i0] := rfl
    rw [hQs] at hzQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzQ
    rcases hzQ with rfl | rfl
    · exact hP_not_H z (List.mem_of_mem_tail hzP) hhH
    · exact start_not_mem_tail hP_path hzP
  exact false_of_two_paths' hmax hP_path hQ_path hdisj_PQ
    (by omega) (by omega) (by omega)

/-- **Zero-`hsingle`, ALL `r ≥ 4`, `L = 2r + 2` corollary (Module #210):**
Pairs Module #198 (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with
`cone_not_adj_w1_a1_of_u0_b1_and_u1_w0_arc`! -/
theorem cone_L2r2_adj_seg0_not_w1_a1_of_u0_b1_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr4 : 4 ≤ (AttSet G cyc H).card)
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
    (hpos_b1 : pos i0 b1 = 6)
    (hf3 : fdist a1 b1 = 3)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc a1)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred b1)
    (hu0_b1 : G.Adj (cyc (cSucc i0)) (cyc b1)) :
    ¬ G.Adj (cyc (cPred b1)) (cyc a1) := by
  obtain ⟨B⟩ := cone_L2r2_forces_u2_w1_arc_of_seg0 hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv ha1_att hb1_att ha1_ne hb1_ne
    hf3 (by omega) (by omega) hu0 hu1 hu_ne hw0 hw1 hw_ne
  exact cone_not_adj_w1_a1_of_u0_b1_and_u1_w0_arc hmax hdisj hhH h0h ha1h
    (by omega) hpos_a1 hpos_b1 B hu0_b1

end ProofGen.Conjecture199.BJLemmaVConeL2r2AdjW1A1
