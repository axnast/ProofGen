import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2NoAttK

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Killing ALL `Arc w1 → k` & `Arc u2 → k` (Module #196)

Upgrades Module #195 (`BJLemmaVConeL2r2NoAttK`) from edges to **arbitrary `Arc`s**,
and upgrades Modules #183/#184 from `r = 3` ONLY to **ALL `r ≥ 3`, `L = 2r + 2`,
arbitrary off-cycle components of `G - (C ∪ H)` (ZERO `hsingle` assumption!)**:

1. **`false_of_adj_len2_u1w2_arc_and_w1k_arc`**:
   For ALL `L ≥ 8` and ANY `k` with `7 ≤ pos a1 k`, given universal `i0`
   (`pos a1 i0 = 3`), `pos a1 b2 = 6`, `B : Arc u1 → w2`, and `A : Arc w1 → k`:
   - if `A` and `B` are internally disjoint, splicing into `HPath(b2, a1)` gives
     a simple cycle of length `≥ L + 2 > L`;
   - if `A` and `B` intersect at `z`, splicing `A.p.takeUntil z` and
     `B.p.dropUntil z` via `toPath` yields an `Arc w1 → w2`, contradicting
     `no_arc_WPred_distinct`!
2. **`false_of_adj_len2_u1w2_arc_and_u2k_arc`**:
   Exact mirror killing `Arc u2 → k` for ALL `k` with `7 ≤ pos a1 k`.
3. **`cone_L2r2_shared_i0_w1_off_exit_all_r`**:
   For ALL `r ≥ 3`, `L = 2r + 2`, ZERO `hsingle`: ANY `Arc G cyc H (cyc w1) (cyc c)`
   with `c ≠ w1` satisfies **`c = a1 ∨ c = i0 ∨ c = b2 ∨ c = u1`**.
4. **`cone_L2r2_shared_i0_u2_off_exit_all_r`**:
   Exact mirror: ANY `Arc G cyc H (cyc u2) (cyc c)` with `c ≠ u2` satisfies
   **`c = a1 ∨ c = i0 ∨ c = b2 ∨ c = w2`**.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2NoAttKArc

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJLemmaVConeL2r2SharedMulti
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

private theorem nonempty_arc_of_inter_C {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v w x : Fin L}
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
  let p1 := A.p.takeUntil z hzA
  let p2 := B.p.dropUntil z hzB
  let q := (p1.append p2).toPath
  refine ⟨{ p := q.val, isPath := q.property, interior := ?_ }⟩
  intro y hy hyu hyx
  have h1 := Walk.support_toPath_subset_support (p1.append p2) hy
  rw [Walk.support_append] at h1
  rcases List.mem_append.mp h1 with hl | hr
  · have hyA : y ∈ A.p.support := Walk.support_takeUntil_subset_support A.p hzA hl
    have hyv : y ≠ cyc v := by
      intro he; subst he
      have hnd := A.isPath.support_nodup
      rw [← Walk.take_spec A.p hzA, Walk.support_append] at hnd
      have hv_in : cyc v ∈ (A.p.dropUntil z hzA).support := Walk.end_mem_support _
      have hv_tail : cyc v ∈ (A.p.dropUntil z hzA).support.tail := by
        rw [(Walk.cons_tail_support (A.p.dropUntil z hzA)).symm] at hv_in
        exact (List.mem_cons.mp hv_in).resolve_left hz_ne_v.symm
      exact (List.nodup_append.mp hnd).2.2 _ hl _ hv_tail rfl
    exact A.interior y hyA hyu hyv
  · have hyB : y ∈ B.p.support :=
      Walk.support_dropUntil_subset_support B.p hzB (List.mem_of_mem_tail hr)
    have hyw : y ≠ cyc w := by
      intro he; subst he
      have hnd := B.isPath.support_nodup
      rw [← Walk.take_spec B.p hzB, Walk.support_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ (Walk.start_mem_support _) _ hr rfl
    exact B.interior y hyB hyw hyx

/-- **Zero-`hsingle`, ALL `L ≥ 8`:** `B : u1 → w2` + `A : w1 → k` (`7 ≤ pos a1 k`) contradicts `hmax`
(no disjointness hypothesis needed — intersections yield `Arc w1 → w2`, killing `no_arc_WPred_distinct`!). -/
theorem false_of_adj_len2_u1w2_arc_and_w1k_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 i0 b2 k : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hL8 : 8 ≤ L)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hk_lo : 7 ≤ pos a1 k)
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))
    (A : Arc G cyc H (cyc (cPred i0)) (cyc k)) :
    False := by
  classical
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ j : Fin L, G.Adj (cyc j) (cyc (cSucc j)) := fun j => by
    have := hc.2.2 j; simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos a1) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL a1; omega
  let u1 : Fin L := cSucc a1
  let w1 : Fin L := cPred i0
  let u2 : Fin L := cSucc i0
  let w2 : Fin L := cPred b2
  have hp_u1 : pos a1 u1 = 1 := pos_cSucc_self hL a1
  have hp_w1 : pos a1 w1 = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hp_u2 : pos a1 u2 = 4 := by
    have := hsucc_lt i0 (by omega); change pos a1 (cSucc i0) = 4; omega
  have hp_w2 : pos a1 w2 = 5 := by
    have hne : a1 ≠ b2 := fun h => by rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  have hp_k_lt : pos a1 k < L := fdist_lt a1 k
  -- If `A` and `B` intersect, splice to `Arc w1 → w2` and kill via `no_arc_WPred_distinct`!
  by_cases hAB_disj : ∀ z ∈ A.p.support, z ∈ B.p.support → False
  · -- Disjoint case: `b2 — C[b2, k] — A.symm — w1 — u1 — B — w2 — u2 — i0 — cSucc k — C[cSucc k, a1]` + `HPath(b2, a1)`
    have hck_ne_i0 : cSucc k ≠ i0 := by
      intro he
      have hk_eq : k = cPred i0 := by have := congrArg cPred he; simpa [cPred_cSucc] using this
      have hp : pos a1 k = pos a1 w1 := congrArg (pos a1) hk_eq; omega
    have h_i0_ck : G.Adj (cyc i0) (cyc (cSucc k)) := huniv (cSucc k) hck_ne_i0
    have h_u1_w1 : G.Adj (cyc u1) (cyc w1) := by
      have he : cSucc u1 = w1 := pos_injective a1 (by have := hsucc_lt u1 (by omega); omega)
      exact he ▸ hcyc_adj u1
    have h_u2_w2 : G.Adj (cyc u2) (cyc w2) := by
      have he : cSucc u2 = w2 := pos_injective a1 (by have := hsucc_lt u2 (by omega); omega)
      exact he ▸ hcyc_adj u2
    have hb2_ne_a1 : b2 ≠ a1 := fun h => by rw [h, pos_self] at hp_b2; omega
    obtain ⟨hp_ba, hmid_ba⟩ := exists_HPath hcyc hconn hdisj hb2_att ha1_att hb2_ne_a1
    let s1 : G.Walk (cyc b2) (cyc k) := cycSegWalk hc b2 k
    let s2 : G.Walk (cyc (cSucc k)) (cyc a1) := cycSegWalk hc (cSucc k) a1
    let mid : G.Walk (cyc u2) (cyc a1) := Walk.cons (hcyc_adj i0).symm (Walk.cons h_i0_ck s2)
    let P : G.Walk (cyc b2) (cyc a1) :=
      s1.append (A.symm.p.append (Walk.cons h_u1_w1.symm (B.p.append (Walk.cons h_u2_w2.symm mid))))
    have hfd_b2k : fdist b2 k = pos a1 k - 6 := by
      have := fdist_eq_sub_of_pos_le a1 b2 k (by omega); omega
    have hfd_cka : fdist (cSucc k) a1 = L - pos a1 k - 1 := by
      by_cases hck : cSucc k = a1
      · rw [hck, fdist_eq_zero_iff.mpr rfl]
        have hk_eq : k = cPred a1 := by have := congrArg cPred hck; simpa [cPred_cSucc] using this
        have := BJCompLemma5.pos_cPred_self hL a1; rw [hk_eq]; omega
      · have hp_ck : pos a1 (cSucc k) = pos a1 k + 1 := pos_cSucc_of_ne hck
        have hne : a1 ≠ cSucc k := fun h => by rw [← h, pos_self] at hp_ck; omega
        have hsum := fdist_add_fdist_eq hne
        change fdist a1 (cSucc k) = pos a1 k + 1 at hp_ck; omega
    have hBlen : 1 ≤ B.p.length := by
      by_contra hlt
      have hp : pos a1 u1 = pos a1 w2 := congrArg (pos a1) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
      omega
    have hAlen : 1 ≤ A.p.length := by
      by_contra hlt
      have hp : pos a1 w1 = pos a1 k := congrArg (pos a1) (hcyc (Walk.eq_of_length_eq_zero (by omega : A.p.length = 0)))
      omega
    have hPlen : L - 1 ≤ P.length := by
      dsimp only [P, mid, s1, s2]
      simp only [Walk.length_append, Walk.length_cons, cycSegWalk_length, Arc.symm, Walk.length_reverse]
      rw [hfd_b2k, hfd_cka]; omega
    have hQlen : 2 ≤ hp_ba.p.length := by
      obtain ⟨z, hz, hzb, hza, _⟩ := hmid_ba
      have hsub : ({cyc b2, cyc a1, z} : Finset V) ⊆ hp_ba.p.support.toFinset := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [List.mem_toFinset]
        rcases hw with rfl | rfl | rfl
        · exact Walk.start_mem_support _
        · exact Walk.end_mem_support _
        · exact hz
      have hcard3 : ({cyc b2, cyc a1, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hb2_ne_a1, hzb.symm]),
            Finset.card_insert_of_notMem (by simp [hza.symm]), Finset.card_singleton]
      have hle : 3 ≤ hp_ba.p.support.length :=
        calc 3 = ({cyc b2, cyc a1, z} : Finset V).card := hcard3.symm
          _ ≤ hp_ba.p.support.toFinset.card := Finset.card_le_card hsub
          _ ≤ hp_ba.p.support.length := List.toFinset_card_le _
      have := hp_ba.p.length_support; omega
    have hP_pos_mem : ∀ {s t : Fin L} {z : V},
        z ∈ (cycSegWalk hc s t).support →
        ∃ j : ℕ, j < fdist s t + 1 ∧ z = cyc ((ProofGen.Conjecture199.next^[j]) s) := by
      intro s t z hz; rw [cycSegWalk_support] at hz
      obtain ⟨j, hj, hzj⟩ := List.mem_map.mp hz
      exact ⟨j, List.mem_range.mp hj, hzj.symm⟩
    have hs1_in : ∀ z ∈ s1.support, ∃ j, z = cyc j ∧ 6 ≤ pos a1 j ∧ pos a1 j ≤ pos a1 k := by
      intro z hz; obtain ⟨j, hj, hzj⟩ := hP_pos_mem hz
      have hlt : pos a1 b2 + j < L := by omega
      have hiter : (ProofGen.Conjecture199.next^[pos a1 b2 + j]) a1 =
          (ProofGen.Conjecture199.next^[j]) b2 := by
        rw [Nat.add_comm (pos a1 b2) j, Function.iterate_add_apply]
        change (ProofGen.Conjecture199.next^[j]) ((ProofGen.Conjecture199.next^[fdist a1 b2]) a1) = _
        rw [next_iter_fdist a1 b2]
      have hpk : pos a1 ((ProofGen.Conjecture199.next^[j]) b2) = pos a1 b2 + j :=
        ((next_iter_eq_iff (i := a1) hlt (pos_lt a1 _)).mp (hiter.trans (next_iter_fdist a1 _).symm)).symm
      exact ⟨_, hzj, by omega, by omega⟩
    have hs2_in : ∀ z ∈ s2.support, ∃ j, z = cyc j ∧ (j = a1 ∨ pos a1 k + 1 ≤ pos a1 j) := by
      intro z hz; obtain ⟨j, hj, hzj⟩ := hP_pos_mem hz
      by_cases hck : cSucc k = a1
      · have hj0 : j = 0 := by
          have h0 : fdist (cSucc k) a1 = 0 := by rw [hck]; exact fdist_eq_zero_iff.mpr rfl
          omega
        exact ⟨a1, by rw [hzj, hj0, Function.iterate_zero, id_eq, hck], Or.inl rfl⟩
      · have hp_ck : pos a1 (cSucc k) = pos a1 k + 1 := pos_cSucc_of_ne hck
        have hne : a1 ≠ cSucc k := fun h => by rw [← h, pos_self] at hp_ck; omega
        have hsum := fdist_add_fdist_eq hne
        by_cases hlast : j = fdist (cSucc k) a1
        · exact ⟨a1, by rw [hzj, hlast, next_iter_fdist (cSucc k) a1], Or.inl rfl⟩
        · have hlt : pos a1 (cSucc k) + j < L := by
            have hp_ck' : pos a1 (cSucc k) = pos a1 k + 1 := hp_ck
            change fdist a1 (cSucc k) = pos a1 k + 1 at hp_ck; omega
          have hiter : (ProofGen.Conjecture199.next^[pos a1 (cSucc k) + j]) a1 =
              (ProofGen.Conjecture199.next^[j]) (cSucc k) := by
            rw [Nat.add_comm (pos a1 (cSucc k)) j, Function.iterate_add_apply]
            change (ProofGen.Conjecture199.next^[j]) ((ProofGen.Conjecture199.next^[fdist a1 (cSucc k)]) a1) = _
            rw [next_iter_fdist a1 (cSucc k)]
          have hpk : pos a1 ((ProofGen.Conjecture199.next^[j]) (cSucc k)) = pos a1 (cSucc k) + j :=
            ((next_iter_eq_iff (i := a1) hlt (pos_lt a1 _)).mp (hiter.trans (next_iter_fdist a1 _).symm)).symm
          exact ⟨_, hzj, Or.inr (by omega)⟩
    have hmid_nd : mid.support.Nodup := by
      dsimp only [mid]; rw [Walk.support_cons, Walk.support_cons]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (cycSegWalk_isPath hc (cSucc k) a1).support_nodup⟩⟩
      · intro hm; rcases List.mem_cons.mp hm with he | hs
        · have hp : pos a1 u2 = pos a1 i0 := congrArg (pos a1) (hcyc he); omega
        · obtain ⟨j, he, hj⟩ := hs2_in _ hs
          have hj' := hcyc he; subst hj'
          rcases hj with rfl | hge
          · rw [pos_self] at hp_u2; omega
          · omega
      · intro hm; obtain ⟨j, he, hj⟩ := hs2_in _ hm
        have hj' := hcyc he; subst hj'
        rcases hj with rfl | hge
        · rw [pos_self] at hp_i0; omega
        · omega
    have hBm_nd : (B.p.append (Walk.cons h_u2_w2.symm mid)).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      refine List.nodup_append.mpr ⟨B.isPath.support_nodup, hmid_nd, ?_⟩
      intro z hz1 w hz2 hzw; subst hzw
      dsimp only [mid] at hz2; rw [Walk.support_cons, Walk.support_cons] at hz2
      rcases List.mem_cons.mp hz2 with rfl | hm2
      · rcases arc_mem_support_Cmem_eq B hz1 ⟨u2, rfl⟩ with he | he
        · have hp : pos a1 u2 = pos a1 u1 := congrArg (pos a1) (hcyc he); omega
        · have hp : pos a1 u2 = pos a1 w2 := congrArg (pos a1) (hcyc he); omega
      · rcases List.mem_cons.mp hm2 with rfl | hs
        · rcases arc_mem_support_Cmem_eq B hz1 ⟨i0, rfl⟩ with he | he
          · have hp : pos a1 i0 = pos a1 u1 := congrArg (pos a1) (hcyc he); omega
          · have hp : pos a1 i0 = pos a1 w2 := congrArg (pos a1) (hcyc he); omega
        · obtain ⟨j, rfl, hj⟩ := hs2_in _ hs
          rcases arc_mem_support_Cmem_eq B hz1 ⟨j, rfl⟩ with he | he
          · have hp : pos a1 j = pos a1 u1 := congrArg (pos a1) (hcyc he)
            rcases hj with rfl | hge
            · rw [pos_self] at hp; omega
            · omega
          · have hp : pos a1 j = pos a1 w2 := congrArg (pos a1) (hcyc he)
            rcases hj with rfl | hge
            · rw [pos_self] at hp; omega
            · omega
    have hABm_nd : (A.symm.p.append (Walk.cons h_u1_w1.symm (B.p.append (Walk.cons h_u2_w2.symm mid)))).support.Nodup := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      refine List.nodup_append.mpr ⟨A.symm.isPath.support_nodup, hBm_nd, ?_⟩
      intro z hz1 w hz2 hzw; subst hzw
      have hz1' : z ∈ A.p.support := by simpa [Arc.symm, Walk.support_reverse] using hz1
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hz2
      rcases List.mem_append.mp hz2 with hB | hM
      · exact hAB_disj z hz1' hB
      · dsimp only [mid] at hM; rw [Walk.support_cons, Walk.support_cons] at hM
        rcases List.mem_cons.mp hM with rfl | hm2
        · rcases arc_mem_support_Cmem_eq A hz1' ⟨u2, rfl⟩ with he | he
          · have hp : pos a1 u2 = pos a1 w1 := congrArg (pos a1) (hcyc he); omega
          · have hp : pos a1 u2 = pos a1 k := congrArg (pos a1) (hcyc he); omega
        · rcases List.mem_cons.mp hm2 with rfl | hs
          · rcases arc_mem_support_Cmem_eq A hz1' ⟨i0, rfl⟩ with he | he
            · have hp : pos a1 i0 = pos a1 w1 := congrArg (pos a1) (hcyc he); omega
            · have hp : pos a1 i0 = pos a1 k := congrArg (pos a1) (hcyc he); omega
          · obtain ⟨j, rfl, hj⟩ := hs2_in _ hs
            rcases arc_mem_support_Cmem_eq A hz1' ⟨j, rfl⟩ with he | he
            · have hp : pos a1 j = pos a1 w1 := congrArg (pos a1) (hcyc he)
              rcases hj with rfl | hge
              · rw [pos_self] at hp; omega
              · omega
            · have hp : pos a1 j = pos a1 k := congrArg (pos a1) (hcyc he)
              rcases hj with rfl | hge
              · rw [pos_self] at hp; omega
              · omega
    have hP_path : P.IsPath := by
      rw [Walk.isPath_def]; dsimp only [P]
      rw [Walk.support_append]
      refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc b2 k).support_nodup, hABm_nd.tail, ?_⟩
      intro z hz1 w hz2 hzw; subst hzw
      obtain ⟨j, rfl, hj⟩ := hs1_in z hz1
      have hmem : cyc j ∈ (A.symm.p.append (Walk.cons h_u1_w1.symm (B.p.append (Walk.cons h_u2_w2.symm mid)))).support :=
        List.mem_of_mem_tail hz2
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hmem
      rcases List.mem_append.mp hmem with hA | hBm
      · have hA' : cyc j ∈ A.p.support := by simpa [Arc.symm, Walk.support_reverse] using hA
        rcases arc_mem_support_Cmem_eq A hA' ⟨j, rfl⟩ with he | he
        · have hp : pos a1 j = pos a1 w1 := congrArg (pos a1) (hcyc he); omega
        · have hek : j = k := hcyc he
          subst hek
          exact start_not_mem_tail (Walk.IsPath.mk' hABm_nd) hz2
      · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hBm
        rcases List.mem_append.mp hBm with hB | hM
        · rcases arc_mem_support_Cmem_eq B hB ⟨j, rfl⟩ with he | he
          · have hp : pos a1 j = pos a1 u1 := congrArg (pos a1) (hcyc he); omega
          · have hp : pos a1 j = pos a1 w2 := congrArg (pos a1) (hcyc he); omega
        · dsimp only [mid] at hM; rw [Walk.support_cons, Walk.support_cons] at hM
          rcases List.mem_cons.mp hM with he | hm2
          · have hp : pos a1 j = pos a1 u2 := congrArg (pos a1) (hcyc he); omega
          · rcases List.mem_cons.mp hm2 with he | hs
            · have hp : pos a1 j = pos a1 i0 := congrArg (pos a1) (hcyc he); omega
            · obtain ⟨j2, he, hj2⟩ := hs2_in _ hs
              have hj' := hcyc he; subst hj'
              rcases hj2 with rfl | hge
              · rw [pos_self] at hj; omega
              · omega
    have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
      intro z hz hzH
      dsimp only [P] at hz
      rw [Walk.support_append] at hz
      rcases List.mem_append.mp hz with hs1m | hrest
      · obtain ⟨j, rfl, _⟩ := hs1_in z hs1m; exact hdisj _ hzH j rfl
      · have hm : z ∈ (A.symm.p.append (Walk.cons h_u1_w1.symm (B.p.append (Walk.cons h_u2_w2.symm mid)))).support :=
          List.mem_of_mem_tail hrest
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hm
        rcases List.mem_append.mp hm with hA | hBm
        · have hA' : z ∈ A.p.support := by simpa [Arc.symm, Walk.support_reverse] using hA
          by_cases hzw : z = cyc w1
          · exact hdisj _ (hzw ▸ hzH) w1 rfl
          · by_cases hzk : z = cyc k
            · exact hdisj _ (hzk ▸ hzH) k rfl
            · exact (A.interior z hA' hzw hzk).2 hzH
        · rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hBm
          rcases List.mem_append.mp hBm with hB | hM
          · by_cases hzu : z = cyc u1
            · exact hdisj _ (hzu ▸ hzH) u1 rfl
            · by_cases hzw : z = cyc w2
              · exact hdisj _ (hzw ▸ hzH) w2 rfl
              · exact (B.interior z hB hzu hzw).2 hzH
          · dsimp only [mid] at hM; rw [Walk.support_cons, Walk.support_cons] at hM
            rcases List.mem_cons.mp hM with rfl | hm2
            · exact hdisj _ hzH u2 rfl
            · rcases List.mem_cons.mp hm2 with rfl | hs2m
              · exact hdisj _ hzH i0 rfl
              · obtain ⟨j, rfl, _⟩ := hs2_in z hs2m; exact hdisj _ hzH j rfl
    have hdisj_PQ : P.support.tail.Disjoint hp_ba.p.support.dropLast := by
      intro z hzP hzQ
      have hneb : z ≠ cyc b2 := fun he => by subst he; exact start_not_mem_tail hP_path hzP
      have hnea : z ≠ cyc a1 := fun he => by
        subst he
        have hnd := hp_ba.isPath.support_nodup
        have hlast : hp_ba.p.support.dropLast ++ [cyc a1] = hp_ba.p.support := by simp
        rw [← hlast, List.nodup_append] at hnd
        exact hnd.2.2 _ hzQ _ (List.mem_singleton_self _) rfl
      exact hP_not_H z (List.mem_of_mem_tail hzP)
        (hp_ba.interior_H z (List.mem_of_mem_dropLast hzQ) hneb hnea)
    exact false_of_two_paths hmax hP_path hp_ba.isPath hdisj_PQ (by omega) (by omega) (by omega)
  · -- Intersection case: splice `A` and `B` to `Arc w1 → w2`, contradicting `no_arc_WPred_distinct`!
    push Not at hAB_disj
    obtain ⟨z, hzA, hzB, _⟩ := hAB_disj
    have hne : ∀ x y : Fin L, pos a1 x ≠ pos a1 y → x ≠ y := fun _ _ h he => h (congrArg (pos a1) he)
    obtain ⟨arc_w1w2⟩ := nonempty_arc_of_inter_C hcyc A B
      (hne w1 u1 (by omega)) (hne w1 w2 (by omega)) (hne k u1 (by omega)) (hne k w2 (by omega)) hzA hzB
    exact no_arc_WPred_distinct hmax hconn hdisj (hne i0 b2 (by omega)) hi0_att hb2_att arc_w1w2

/-- **Zero-`hsingle`, ALL `L ≥ 8` mirror:** `B : u1 → w2` + `A : u2 → k` (`7 ≤ pos a1 k`) contradicts `hmax`. -/
theorem false_of_adj_len2_u1w2_arc_and_u2k_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a1 i0 b2 k : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hL8 : 8 ≤ L)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hk_lo : 7 ≤ pos a1 k)
    (B : Arc G cyc H (cyc (cSucc a1)) (cyc (cPred b2)))
    (A : Arc G cyc H (cyc (cSucc i0)) (cyc k)) :
    False := by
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
  have huniv' : ∀ j : Fin L, j ≠ -i0 → G.Adj (cyc' (-i0)) (cyc' j) := fun j hj => by
    change G.Adj (cyc (-(-i0))) (cyc (-j)); rw [neg_neg]
    exact huniv (-j) (fun he => hj (by simpa using congrArg Neg.neg he))
  have ha1_att' : AttIdx G cyc' H (-b2) := by
    obtain ⟨x, hx, ha⟩ := hb2_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using ha⟩
  have hi0_att' : AttIdx G cyc' H (-i0) := by
    obtain ⟨x, hx, ha⟩ := hi0_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using ha⟩
  have hb2_att' : AttIdx G cyc' H (-a1) := by
    obtain ⟨x, hx, ha⟩ := ha1_att; exact ⟨x, hx, by simpa [cyc', neg_neg] using ha⟩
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
  have hp_i0' : pos (-b2) (-i0) = 3 := by
    rw [hpos_neg]; have := fdist_eq_sub_of_pos_le a1 i0 b2 (by omega); omega
  have hp_b2' : pos (-b2) (-a1) = 6 := by rw [hpos_neg]; exact hp_b2
  have hk_lo' : 7 ≤ pos (-b2) (-k) := by
    rw [hpos_neg]
    have hkb2 := fdist_eq_sub_of_pos_le a1 b2 k (by omega)
    have hsum : fdist k b2 + fdist b2 k = L := fdist_add_fdist_eq (fun h => by rw [h, hp_b2] at hk_lo; omega)
    have hk_lt : pos a1 k < L := fdist_lt a1 k; omega
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨j, hj⟩ => ⟨-j, by simpa [cyc'] using hj⟩⟩
  let B' : Arc G cyc' H (cyc' (cSucc (-b2))) (cyc' (cPred (-a1))) :=
    { p := B.symm.p.copy (by simp [cyc', hneg_cSucc, neg_neg]) (by simp [cyc', hneg_cPred, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.symm.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.symm.interior z hz (by simpa [cyc', hneg_cSucc, neg_neg] using h1)
                                       (by simpa [cyc', hneg_cPred, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  let A' : Arc G cyc' H (cyc' (cPred (-i0))) (cyc' (-k)) :=
    { p := A.p.copy (by simp [cyc', hneg_cPred, neg_neg]) (by simp [cyc', neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr A.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := A.interior z hz (by simpa [cyc', hneg_cPred, neg_neg] using h1)
                                  (by simpa [cyc', neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  exact false_of_adj_len2_u1w2_arc_and_w1k_arc hmax' hconn hdisj' huniv' ha1_att' hi0_att' hb2_att'
    hL8 hp_i0' hp_b2' hk_lo' B' A'

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`:**
ANY `Arc G cyc H (cyc w1) (cyc c)` with `c ≠ w1` satisfies `c = a1 ∨ c = i0 ∨ c = b2 ∨ c = u1`! -/
theorem cone_L2r2_shared_i0_w1_off_exit_all_r {G : SimpleGraph V} {L : ℕ}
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
    {a1 i0 b2 p c : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hc_ne : c ≠ cPred i0)
    (A : Arc G cyc H (cyc (cPred i0)) (cyc c)) :
    c = a1 ∨ c = i0 ∨ c = b2 ∨ c = cSucc a1 := by
  have hL : 3 ≤ L := hmax.1.1
  have hL8 : 8 ≤ L := by omega
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos a1) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL a1; omega
  have hp_w1 : pos a1 (cPred i0) = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hp_u2 : pos a1 (cSucc i0) = 4 := by
    have := hsucc_lt i0 (by omega); omega
  have hp_w2 : pos a1 (cPred b2) = 5 := by
    have hne : a1 ≠ b2 := fun h => by rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  obtain ⟨hno_w1u2, ⟨B⟩, _, _⟩ :=
    cone_L2r2_shared_i0_forced_multi hmax hconn hdisj hHno hHne
      hr3 hshort hL2r2 htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
      hu1 hu2 hu_ne hw1 hw2 hw_ne
  by_cases hlt : pos a1 c < 7
  · have hcases : pos a1 c = 0 ∨ pos a1 c = 1 ∨ pos a1 c = 2 ∨ pos a1 c = 3 ∨
        pos a1 c = 4 ∨ pos a1 c = 5 ∨ pos a1 c = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h
    · exact Or.inl (pos_injective a1 (h.trans (pos_self a1).symm))
    · exact Or.inr (Or.inr (Or.inr (pos_injective a1 (h.trans (pos_cSucc_self hL a1).symm))))
    · exact absurd (pos_injective a1 (h.trans hp_w1.symm)) hc_ne
    · exact Or.inr (Or.inl (pos_injective a1 (h.trans hp_i0.symm)))
    · have hc_eq : c = cSucc i0 := pos_injective a1 (h.trans hp_u2.symm)
      exact (hno_w1u2.false (hc_eq ▸ A)).elim
    · have hc_eq : c = cPred b2 := pos_injective a1 (h.trans hp_w2.symm)
      exact (no_arc_WPred_distinct hmax hconn hdisj
        (fun he => by rw [he, hp_b2] at hp_i0; omega) hi0_att hb2_att (hc_eq ▸ A)).elim
    · exact Or.inr (Or.inr (Or.inl (pos_injective a1 (h.trans hp_b2.symm))))
  · exact (false_of_adj_len2_u1w2_arc_and_w1k_arc hmax hconn hdisj huniv
      ha1_att hi0_att hb2_att hL8 hp_i0 hp_b2 (by omega) B A).elim

/-- **Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2` mirror:**
ANY `Arc G cyc H (cyc u2) (cyc c)` with `c ≠ u2` satisfies `c = a1 ∨ c = i0 ∨ c = b2 ∨ c = w2`! -/
theorem cone_L2r2_shared_i0_u2_off_exit_all_r {G : SimpleGraph V} {L : ℕ}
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
    {a1 i0 b2 p c : Fin L}
    (huniv : ∀ j : Fin L, j ≠ i0 → G.Adj (cyc i0) (cyc j))
    (ha1_att : AttIdx G cyc H a1)
    (hi0_att : AttIdx G cyc H i0)
    (hb2_att : AttIdx G cyc H b2)
    (hp_att : AttIdx G cyc H p)
    (hp_i0 : pos a1 i0 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hp_lo : 6 ≤ pos a1 p)
    (hp_hi : pos a1 p + 2 ≤ L)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc i0)
    (hw1 : cPred i0 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred i0 ≠ cPred b2)
    (hc_ne : c ≠ cSucc i0)
    (A : Arc G cyc H (cyc (cSucc i0)) (cyc c)) :
    c = a1 ∨ c = i0 ∨ c = b2 ∨ c = cPred b2 := by
  have hL : 3 ≤ L := hmax.1.1
  have hL8 : 8 ≤ L := by omega
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos a1) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL a1; omega
  have hp_w1 : pos a1 (cPred i0) = 2 := by
    have hne : a1 ≠ i0 := fun h => by rw [← h, pos_self] at hp_i0; omega
    have := pos_cPred_of_ne (base := a1) (a := i0) hne
    change pos a1 (cPred i0) = 2; omega
  have hp_u2 : pos a1 (cSucc i0) = 4 := by
    have := hsucc_lt i0 (by omega); omega
  have hp_w2 : pos a1 (cPred b2) = 5 := by
    have hne : a1 ≠ b2 := fun h => by rw [← h, pos_self] at hp_b2; omega
    have := pos_cPred_of_ne (base := a1) (a := b2) hne
    change pos a1 (cPred b2) = 5; omega
  obtain ⟨hno_w1u2, ⟨B⟩, _, _⟩ :=
    cone_L2r2_shared_i0_forced_multi hmax hconn hdisj hHno hHne
      hr3 hshort hL2r2 htough huniv ha1_att hi0_att hb2_att hp_att hp_i0 hp_b2 hp_lo hp_hi
      hu1 hu2 hu_ne hw1 hw2 hw_ne
  by_cases hlt : pos a1 c < 7
  · have hcases : pos a1 c = 0 ∨ pos a1 c = 1 ∨ pos a1 c = 2 ∨ pos a1 c = 3 ∨
        pos a1 c = 4 ∨ pos a1 c = 5 ∨ pos a1 c = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h
    · exact Or.inl (pos_injective a1 (h.trans (pos_self a1).symm))
    · have hc_eq : c = cSucc a1 := pos_injective a1 (h.trans (pos_cSucc_self hL a1).symm)
      exact (no_arc_USucc_distinct hmax hconn hdisj
        (fun he => by rw [← he, pos_self] at hp_i0; omega) hi0_att ha1_att (hc_eq ▸ A)).elim
    · have hc_eq : c = cPred i0 := pos_injective a1 (h.trans hp_w1.symm)
      exact (hno_w1u2.false (hc_eq ▸ A.symm)).elim
    · exact Or.inr (Or.inl (pos_injective a1 (h.trans hp_i0.symm)))
    · exact absurd (pos_injective a1 (h.trans hp_u2.symm)) hc_ne
    · exact Or.inr (Or.inr (Or.inr (pos_injective a1 (h.trans hp_w2.symm))))
    · exact Or.inr (Or.inr (Or.inl (pos_injective a1 (h.trans hp_b2.symm))))
  · exact (false_of_adj_len2_u1w2_arc_and_u2k_arc hmax hconn hdisj huniv
      ha1_att hi0_att hb2_att hL8 hp_i0 hp_b2 (by omega) B A).elim

end ProofGen.Conjecture199.BJLemmaVConeL2r2NoAttKArc
