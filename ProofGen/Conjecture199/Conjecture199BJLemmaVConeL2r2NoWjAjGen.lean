import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 8`: General `u0 ~ bj ⇒ ¬ (wj ~ aj)` (Module #238)

Generalizes **Module #210** (`BJLemmaVConeL2r2AdjW1A1`) from **adjacent**
(`pos i0 aj = 3`) segments to **ALL** length-2 segments `(aj, uj, wj, bj)`
(**adjacent OR non-adjacent**, `3 ≤ pos i0 aj`, `fdist aj bj = 3`, `pos i0 aj < pos i0 bj`,
**ALL `r ≥ 3`**, **ALL `L ≥ 8`**, **ZERO `hsingle` assumption**):

1. **`cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc`**:
   If `h ∈ H` joins `i0` and `a1`, `B : Arc uj → w0`, and `cyc u0 ~ cyc bj`,
   then **`¬ G.Adj (cyc wj) (cyc aj)`**!
   Spanning cycle (length `≥ L + 1 > L`, using **ALL `L` vertices of `C` plus `h ∈ H`**):
     `cyc a1 — C[a1, aj] — cyc wj — cyc uj — B — cyc w0 — cyc u0 — cyc bj — C[bj, i0] — h — cyc a1`.
2. **`cone_L2r2_seg0_not_wj_aj_of_u0_bj_multi`**:
   Direct zero-`hsingle` corollary pairing **Module #198**
   (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with the theorem above for **ALL `r ≥ 3`**,
   `L = 2r + 2`, adjacent OR non-adjacent `segj`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoWjAjGen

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

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 8` (adjacent OR non-adjacent `segj`):**
`i0 ~ h`, `a1 ~ h`, `pos i0 a1 = 3`, `3 ≤ pos i0 aj`, `fdist aj bj = 3`,
`pos i0 aj < pos i0 bj`, `B : Arc uj → w0`, `u0 ~ bj` ⇒ **`¬ G.Adj (cyc wj) (cyc aj)`** (Module #238). -/
theorem cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hL8 : 8 ≤ L)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_aj_lo : 3 ≤ pos i0 aj)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (B : Arc G cyc H (cyc (cSucc aj)) (cyc (cPred a1)))
    (hu0_bj : G.Adj (cyc (cSucc i0)) (cyc bj)) :
    ¬ G.Adj (cyc (cPred bj)) (cyc aj) := by
  intro hwj_aj
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos i0 x + 1 < L → pos i0 (cSucc x) = pos i0 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  have hp_bj_lt : pos i0 bj < L := fdist_lt i0 bj
  have hp_bj : pos i0 bj = pos i0 aj + 3 := by
    have := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord); omega
  let u0 : Fin L := cSucc i0
  let w0 : Fin L := cPred a1
  let uj : Fin L := cSucc aj
  let wj : Fin L := cPred bj
  have hp_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 w0 = 2 := by
    have hne : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have := pos_cPred_of_ne (base := i0) (a := a1) hne
    change pos i0 (cPred a1) = 2; omega
  have hp_uj : pos i0 uj = pos i0 aj + 1 := hsucc_lt aj (by omega)
  have hp_wj : pos i0 wj = pos i0 aj + 2 := by
    have hne : i0 ≠ bj := fun h => by rw [← h, pos_self] at hp_bj; omega
    have hcp : pos i0 (cPred bj) = pos i0 bj - 1 := pos_cPred_of_ne (base := i0) (a := bj) hne
    change pos i0 (cPred bj) = pos i0 aj + 2; omega
  have h_u0_w0 : G.Adj (cyc u0) (cyc w0) := by
    have he : cSucc u0 = w0 := pos_injective i0 (by have := hsucc_lt u0 (by omega); omega)
    exact he ▸ hcyc_adj u0
  have h_uj_wj : G.Adj (cyc uj) (cyc wj) := by
    have he : cSucc uj = wj := pos_injective i0 (by have := hsucc_lt uj (by omega); omega)
    exact he ▸ hcyc_adj uj
  have hpos_iter : ∀ (x : Fin L) (k : ℕ), pos i0 x + k < L →
      pos i0 (next^[k] x) = pos i0 x + k := by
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
  let s1 : G.Walk (cyc a1) (cyc aj) := cycSegWalk hc a1 aj
  let s2 : G.Walk (cyc bj) (cyc i0) := cycSegWalk hc bj i0
  let mid : G.Walk (cyc wj) (cyc i0) :=
    Walk.cons h_uj_wj.symm (B.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_bj s2)))
  let P : G.Walk (cyc a1) (cyc i0) := s1.append (Walk.cons hwj_aj.symm mid)
  let Q : G.Walk (cyc i0) (cyc a1) := Walk.cons h0h (Walk.cons ha1h.symm Walk.nil)
  have hs1_len : s1.length = pos i0 aj - 3 := by
    rw [cycSegWalk_length]
    have := fdist_eq_sub_of_pos_le i0 a1 aj (by omega); omega
  have hs2_len : s2.length = L - pos i0 bj := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 bj i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i0 uj = pos i0 w0 :=
      congrArg (pos i0) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P, mid]
    simp only [Walk.length_append, Walk.length_cons]
    omega
  have hQ_len : Q.length = 2 := rfl
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ 3 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 aj := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist a1 aj = pos i0 aj - 3 := by
      have := fdist_eq_sub_of_pos_le i0 a1 aj (by omega); omega
    have hm_le : m ≤ pos i0 aj - 3 := by have := List.mem_range.mp hm_lt; omega
    have hpk := hpos_iter a1 m (by omega)
    exact ⟨next^[m] a1, rfl, by omega, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ pos i0 bj ≤ pos i0 k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist bj i0 = L - pos i0 bj := by
      have := fdist_eq_wrap_of_pos_gt i0 bj i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hm_le : m ≤ L - pos i0 bj := by have := List.mem_range.mp hm_lt; omega
    by_cases htop : m = L - pos i0 bj
    · subst htop; exact ⟨next^[L - pos i0 bj] bj, rfl, Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter bj m (by omega)
      exact ⟨next^[m] bj, rfl, Or.inr (by omega)⟩
  have hs2_pos_bounds : ∀ {k : Fin L}, (k = i0 ∨ pos i0 bj ≤ pos i0 k) →
      pos i0 k ≠ pos i0 w0 ∧ pos i0 k ≠ pos i0 u0 ∧ pos i0 k ≠ pos i0 uj ∧
      pos i0 k ≠ pos i0 wj ∧ ¬ (3 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 aj) := by
    intro k hk; rcases hk with rfl | hge
    · rw [pos_self]; omega
    · omega
  have hB_s2_nd : (B.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_bj s2))).support.Nodup := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, (cycSegWalk_isPath hc bj i0).support_nodup⟩
      intro hm; obtain ⟨k, hk, hkp⟩ := hs2_sup _ hm
      have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc hk)
      exact (hs2_pos_bounds hkp).2.1 hp
    · intro z hz1 w hz2 hzw; subst hzw
      simp only [List.mem_cons] at hz2
      rcases hz2 with rfl | hs2m
      · rcases arc_mem_support_Cmem_eq B hz1 ⟨u0, rfl⟩ with he | he
        · have hp : pos i0 u0 = pos i0 uj := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 u0 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
      · obtain ⟨k, rfl, hkp⟩ := hs2_sup z hs2m
        rcases arc_mem_support_Cmem_eq B hz1 ⟨k, rfl⟩ with he | he
        · have hp : pos i0 k = pos i0 uj := congrArg (pos i0) (hcyc he)
          exact (hs2_pos_bounds hkp).2.2.1 hp
        · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he)
          exact (hs2_pos_bounds hkp).1 hp
  have hmid_nd : mid.support.Nodup := by
    dsimp only [mid]; rw [Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, hB_s2_nd⟩
    intro hm; rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons] at hm
    rcases List.mem_append.mp hm with hB | hT
    · rcases arc_mem_support_Cmem_eq B hB ⟨wj, rfl⟩ with he | he
      · have hp : pos i0 wj = pos i0 uj := congrArg (pos i0) (hcyc he); omega
      · have hp : pos i0 wj = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
    · simp only [List.mem_cons] at hT
      rcases hT with he | hs2m
      · have hp : pos i0 wj = pos i0 u0 := congrArg (pos i0) (hcyc he); omega
      · obtain ⟨k, hk, hkp⟩ := hs2_sup _ hs2m
        have hp : pos i0 k = pos i0 wj := congrArg (pos i0) (hcyc hk)
        exact (hs2_pos_bounds hkp).2.2.2.1 hp
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc a1 aj).support_nodup, hmid_nd, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hklo, hkhi⟩ := hs1_sup z hz1
    dsimp only [mid] at hz2; rw [Walk.support_cons] at hz2
    simp only [List.mem_cons] at hz2
    rcases hz2 with he | hRest
    · have hp : pos i0 k = pos i0 wj := congrArg (pos i0) (hcyc he); omega
    · rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons] at hRest
      rcases List.mem_append.mp hRest with hB | hT
      · rcases arc_mem_support_Cmem_eq B hB ⟨k, rfl⟩ with he | he
        · have hp : pos i0 k = pos i0 uj := congrArg (pos i0) (hcyc he); omega
        · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
      · simp only [List.mem_cons] at hT
        rcases hT with he | hs2m
        · have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc he); omega
        · obtain ⟨k2, hk2, hkp2⟩ := hs2_sup _ hs2m
          have heq : k2 = k := hcyc hk2
          subst heq
          exact (hs2_pos_bounds hkp2).2.2.2.2 ⟨hklo, hkhi⟩
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def]; change ([cyc i0, h, cyc a1] : List V).Nodup
    have hne_ia : i0 ≠ a1 := fun he => by rw [he, pos_self] at hpos_a1; omega
    simp [Ne.symm (hdisj h hhH i0), hdisj h hhH a1, hcyc.ne hne_ia]
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hz
    rcases List.mem_append.mp hz with hs1m | hmidm
    · obtain ⟨k, rfl, _, _⟩ := hs1_sup z hs1m; exact hdisj _ hzH k rfl
    · dsimp only [mid] at hmidm; rw [Walk.support_cons] at hmidm
      simp only [List.mem_cons] at hmidm
      rcases hmidm with rfl | hRest
      · exact hdisj _ hzH wj rfl
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons] at hRest
        rcases List.mem_append.mp hRest with hB | hT
        · by_cases hzu : z = cyc uj
          · exact hdisj _ (hzu ▸ hzH) uj rfl
          · by_cases hzw : z = cyc w0
            · exact hdisj _ (hzw ▸ hzH) w0 rfl
            · exact (B.interior z hB hzu hzw).2 hzH
        · simp only [List.mem_cons] at hT
          rcases hT with rfl | hs2m
          · exact hdisj _ hzH u0 rfl
          · obtain ⟨k, rfl, _⟩ := hs2_sup z hs2m; exact hdisj _ hzH k rfl
  have hdisj_PQ : P.support.tail.Disjoint Q.support.tail := by
    intro z hzP hzQ
    have hQs : Q.support.tail = [h, cyc a1] := rfl
    rw [hQs] at hzQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzQ
    rcases hzQ with rfl | rfl
    · exact hP_not_H z (List.mem_of_mem_tail hzP) hhH
    · exact start_not_mem_tail hP_path hzP
  exact false_of_two_paths' hmax hP_path hQ_path hdisj_PQ
    (by omega) (by omega) (by omega)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` corollary (adjacent OR non-adjacent `segj`) (Module #238):**
Pairs **Module #198** (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with
`cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc`! -/
theorem cone_L2r2_seg0_not_wj_aj_of_u0_bj_multi {G : SimpleGraph V} {L : ℕ}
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
    {i0 a1 aj bj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_aj_lo : 3 ≤ pos i0 aj)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc aj)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred bj)
    (hu0_bj : G.Adj (cyc (cSucc i0)) (cyc bj)) :
    ¬ G.Adj (cyc (cPred bj)) (cyc aj) := by
  obtain ⟨B⟩ := cone_L2r2_forces_u2_w1_arc_of_seg0 hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv haj_att hbj_att haj_ne hbj_ne
    hf3 hord (by omega) hu0 huj hu_ne hw0 hwj hw_ne
  exact cone_not_adj_wj_aj_of_u0_bj_and_uj_w0_arc hmax hdisj hhH h0h ha1h
    (by omega) hpos_a1 hpos_aj_lo hf3 hord B hu0_bj

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoWjAjGen
