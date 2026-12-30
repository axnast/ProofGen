import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6`: General `u0 ≁ aj` Obstruction (Module #211)

Generalizes **Module #199** (`cone_not_adj_u0_a1_of_w0_u1_arc`, which handled `aj = a1`)
to **ALL `aj`** with `3 ≤ pos i0 aj` and `pos i0 aj + 1 < L` (covering **BOTH**
adjacent AND non-adjacent length-2 segments in `L = 2r + 2` for **ALL `r ≥ 3`**,
with **ZERO `hsingle` assumption**!):

1. **`cone_not_adj_u0_aj_of_w0_uj_arc`**:
   If `h ∈ H` joins `i0` and `a1` (`pos i0 a1 = 3`), `3 ≤ pos i0 aj`,
   `pos i0 aj + 1 < L`, and `B : Arc (cSucc aj) → (cPred a1)`, then
   **`¬ G.Adj (cyc (cSucc i0)) (cyc aj)`**!
   Spanning cycle (length `≥ L + 1 > L`):
     `i0 — C[i0, uj] (rev) — uj — B — w0 — u0 — aj — C[aj, a1] (rev) — a1 — h — i0`.
2. **`cone_L2r2_not_u0_aj_multi`**:
   Direct zero-`hsingle` corollary pairing **Module #198**
   (`cone_L2r2_forces_u2_w1_arc_of_seg0`) with `cone_not_adj_u0_aj_of_w0_uj_arc`:
   for **ALL `r ≥ 3`**, `L = 2r + 2`, segment 0 = `(i0, u0, w0, a1)`, and **ANY**
   other length-2 segment `(aj, uj, wj, bj)` (adjacent OR non-adjacent!),
   **`¬ G.Adj (cyc (cSucc i0)) (cyc aj)`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConePairObsGen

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

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6` (generalizes #199 to ALL `aj`):**
`i0 ~ h`, `a1 ~ h`, `pos i0 a1 = 3`, `3 ≤ pos i0 aj`, `pos i0 aj + 1 < L`,
`B : Arc (cSucc aj) → (cPred a1)` ⇒ **`¬ G.Adj (cyc (cSucc i0)) (cyc aj)`** (Module #211). -/
theorem cone_not_adj_u0_aj_of_w0_uj_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 aj : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hL6 : 6 ≤ L)
    (hpos_a1 : pos i0 a1 = 3)
    (hpos_aj_lo : 3 ≤ pos i0 aj)
    (hpos_aj_hi : pos i0 aj + 1 < L)
    (B : Arc G cyc H (cyc (cSucc aj)) (cyc (cPred a1))) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc aj) := by
  intro hu0_aj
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
  let uj : Fin L := cSucc aj
  have hp_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 w0 = 2 := by
    have hne : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have := pos_cPred_of_ne (base := i0) (a := a1) hne
    change pos i0 (cPred a1) = 2; omega
  have hp_uj : pos i0 uj = pos i0 aj + 1 := by
    have := hsucc_lt aj hpos_aj_hi; change pos i0 (cSucc aj) = pos i0 aj + 1; omega
  have h_u0_w0 : G.Adj (cyc u0) (cyc w0) := by
    have he : cSucc u0 = w0 := pos_injective i0 (by have := hsucc_lt u0 (by omega); omega)
    exact he ▸ hcyc_adj u0
  let s1 : G.Walk (cyc uj) (cyc i0) := cycSegWalk hc uj i0
  let s2 : G.Walk (cyc a1) (cyc aj) := cycSegWalk hc a1 aj
  let tail : G.Walk (cyc uj) (cyc a1) :=
    B.p.append (Walk.cons h_u0_w0.symm (Walk.cons hu0_aj s2.reverse))
  let P : G.Walk (cyc i0) (cyc a1) := s1.reverse.append tail
  let Q : G.Walk (cyc a1) (cyc i0) := Walk.cons ha1h (Walk.cons h0h.symm Walk.nil)
  have hs1_len : s1.length = L - (pos i0 aj + 1) := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 uj i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hs2_len : s2.length = pos i0 aj - 3 := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i0 a1 aj (by omega)]; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i0 uj = pos i0 w0 :=
      congrArg (pos i0) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P, tail]
    simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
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
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ (k = i0 ∨ pos i0 aj + 1 ≤ pos i0 k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist uj i0 = L - (pos i0 aj + 1) := by
      have := fdist_eq_wrap_of_pos_gt i0 uj i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hj_le : j ≤ L - (pos i0 aj + 1) := by have := List.mem_range.mp hj_lt; omega
    by_cases htop : j = L - (pos i0 aj + 1)
    · subst htop; exact ⟨next^[L - (pos i0 aj + 1)] uj, rfl, Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter uj j (by omega)
      exact ⟨next^[j] uj, rfl, Or.inr (by omega)⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ 3 ≤ pos i0 k ∧ pos i0 k ≤ pos i0 aj := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist a1 aj = pos i0 aj - 3 := by
      rw [fdist_eq_sub_of_pos_le i0 a1 aj (by omega)]; omega
    have hj_le : j ≤ pos i0 aj - 3 := by have := List.mem_range.mp hj_lt; omega
    have hpk := hpos_iter a1 j (by omega)
    exact ⟨next^[j] a1, rfl, by omega, by omega⟩
  have hu0s2_nd : (Walk.cons hu0_aj s2.reverse).support.Nodup := by
    rw [Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, (cycSegWalk_isPath hc a1 aj).reverse.support_nodup⟩
    intro hm; rw [Walk.support_reverse, List.mem_reverse] at hm
    obtain ⟨k, hk, h1, _⟩ := hs2_sup _ hm
    have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc hk); omega
  have htail_nd : tail.support.Nodup := by
    dsimp only [tail]; rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨B.isPath.support_nodup, hu0s2_nd, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_cons] at hz2
    rcases List.mem_cons.mp hz2 with rfl | hs2m
    · rcases arc_mem_support_Cmem_eq B hz1 ⟨u0, rfl⟩ with he | he
      · have hp : pos i0 u0 = pos i0 uj := congrArg (pos i0) (hcyc he); omega
      · have hp : pos i0 u0 = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
    · rw [Walk.support_reverse, List.mem_reverse] at hs2m
      obtain ⟨k, rfl, h1, h2⟩ := hs2_sup z hs2m
      rcases arc_mem_support_Cmem_eq B hz1 ⟨k, rfl⟩ with he | he
      · have hp : pos i0 k = pos i0 uj := congrArg (pos i0) (hcyc he); omega
      · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he); omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc uj i0).reverse.support_nodup, htail_nd.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨k, rfl, hk⟩ := hs1_sup z hz1
    have hmem : cyc k ∈ tail.support := List.mem_of_mem_tail hz2
    dsimp only [tail] at hmem; rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hmem
    rcases List.mem_append.mp hmem with hB | hT
    · rcases arc_mem_support_Cmem_eq B hB ⟨k, rfl⟩ with he | he
      · have hku : k = uj := hcyc he; subst hku
        exact start_not_mem_tail (Walk.IsPath.mk' htail_nd) hz2
      · have hp : pos i0 k = pos i0 w0 := congrArg (pos i0) (hcyc he)
        rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
    · rw [Walk.support_cons] at hT
      rcases List.mem_cons.mp hT with he | hs2m
      · have hp : pos i0 k = pos i0 u0 := congrArg (pos i0) (hcyc he)
        rcases hk with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
      · rw [Walk.support_reverse, List.mem_reverse] at hs2m
        obtain ⟨k', hk', h1, h2⟩ := hs2_sup (cyc k) hs2m
        have hkeq : k' = k := hcyc hk'; subst hkeq
        rcases hk with rfl | hge <;> [rw [pos_self] at h1; skip] <;> omega
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def]; change ([cyc a1, h, cyc i0] : List V).Nodup
    have hne_ai : a1 ≠ i0 := fun he => by rw [he, pos_self] at hpos_a1; omega
    simp [Ne.symm (hdisj h hhH a1), hdisj h hhH i0, hcyc.ne hne_ai]
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | hrest
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨k, rfl, _⟩ := hs1_sup z h1; exact hdisj _ hzH k rfl
    · have hm : z ∈ tail.support := List.mem_of_mem_tail hrest
      dsimp only [tail] at hm; rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hm
      rcases List.mem_append.mp hm with hB | hT
      · by_cases hzu : z = cyc uj
        · exact hdisj _ (hzu ▸ hzH) uj rfl
        · by_cases hzw : z = cyc w0
          · exact hdisj _ (hzw ▸ hzH) w0 rfl
          · exact (B.interior z hB hzu hzw).2 hzH
      · rw [Walk.support_cons] at hT
        rcases List.mem_cons.mp hT with rfl | hs2m
        · exact hdisj _ hzH u0 rfl
        · rw [Walk.support_reverse, List.mem_reverse] at hs2m
          obtain ⟨k, rfl, _⟩ := hs2_sup z hs2m; exact hdisj _ hzH k rfl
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

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` (BOTH adjacent AND non-adjacent!):**
If segment 0 is `(i0, u0, w0, a1)` and `(aj, uj, wj, bj)` is the OTHER length-2
segment, then **`¬ G.Adj (cyc (cSucc i0)) (cyc aj)`** (Module #211). -/
theorem cone_L2r2_not_u0_aj_multi {G : SimpleGraph V} {L : ℕ}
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
    (hw_ne : cPred a1 ≠ cPred bj) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc aj) := by
  have hfd_eq := fdist_eq_sub_of_pos_le i0 aj bj (le_of_lt hord)
  have hpos_bj_lt : pos i0 bj < L := pos_lt i0 bj
  obtain ⟨B⟩ := cone_L2r2_forces_u2_w1_arc_of_seg0 hmax hconn hdisj hHno hHne
    (by omega) hshort hL2r2 htough huniv haj_att hbj_att haj_ne hbj_ne
    hf3 hord (by omega) hu0 huj hu_ne hw0 hwj hw_ne
  exact cone_not_adj_u0_aj_of_w0_uj_arc hmax hdisj hhH h0h ha1h
    (by omega) hpos_a1 hpos_aj_lo (by omega) B

end ProofGen.Conjecture199.BJLemmaVConePairObsGen
