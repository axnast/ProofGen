import ProofGen.Conjecture199.Conjecture199BJCompR3Len8CaseB

/-!
# WOWII Conjecture 199 — **UNCONDITIONAL** Zero-`hsingle` `r = 3`, `L = 8` Closure (Module #190)

**COMPLETELY AND UNCONDITIONALLY CLOSES `r = 3, L = 8` FOR ALL GRAPHS**
(ZERO `hsingle` assumption, ZERO `huniv` assumption, arbitrary off-cycle components
of `G - (C ∪ H)`)!

**Proof:**
1. By Module #189 (`r3_len8_s_has_off_nbr_multi`), `s = cSucc b2` has an off-cycle
   neighbor `y ∈ G - (C ∪ H)`.
2. Since `κ(G) = 3`, `G - {cyc s, cyc b1}` is connected, so there is a simple path
   from `y` to `h0 ∈ H` avoiding `{cyc s, cyc b1}`.
3. Taking its first hit on `C` yields a clean path `p0 : y → cyc c` with
   `c ≠ s`, `c ≠ b1`, and every vertex of `p0.support \ {cyc c}` outside `C ∪ H`.
4. `c ∈ {u1, w1, u2, w2}` is forbidden by Module #169
   (`no_walk_BC_inter_to_other_in_delVatt`).
5. `c = a1 = cSucc s` or `c = b2` (`cSucc b2 = s`) gives an **`Arc` between two
   adjacent cycle vertices with at least one interior vertex (`y ∉ C`)**,
   splicing into `cyc` to give a simple cycle of length `≥ L + 1 > L`,
   contradicting `hmax` (**`false_of_path_cSucc`**)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompR3Len8Closed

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
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma13Multi
open ProofGen.Conjecture199.BJCompR3Len8CaseB
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Splicing a path with ≥ 1 off-cycle vertex between `u` and `cSucc u` contradicts
longest-cycle maximality (`L + p.length ≥ L + 1 > L`, Module #190).** -/
theorem false_of_adj_clean_path_cSucc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} (hmax : IsLongestCycle G L cyc)
    {u : Fin L} {y : V}
    (hyC : ¬ Cmem cyc y)
    (hadj : G.Adj (cyc u) y)
    (p : G.Walk y (cyc (cSucc u))) (hp : p.IsPath)
    (hclean : ∀ z ∈ p.support, z ≠ cyc (cSucc u) → ¬ Cmem cyc z) :
    False := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hL : 3 ≤ L := hc.1
  -- Take the cycle path `Q = cycSegWalk hc (cSucc u) u` of length `L - 1`,
  -- whose support is all of `C`, and append `Walk.cons hadj p` of length `≥ 2`.
  let Q : G.Walk (cyc (cSucc u)) (cyc u) := cycSegWalk hc (cSucc u) u
  have hQp : Q.IsPath := cycSegWalk_isPath hc (cSucc u) u
  have hQlen : Q.length = L - 1 :=
    (cycSegWalk_length hc (cSucc u) u).trans (fdist_cSucc_self hL u)
  have hplen : 1 ≤ p.length := by
    cases p with
    | nil => exact absurd ⟨cSucc u, rfl⟩ hyC
    | cons _ _ => exact Nat.succ_pos _
  -- Build a `Fin (Q.length + 1 + p.length) → V` cycle embedding directly
  -- from `P : G.Walk (cyc (cSucc u)) y := Q.concat hadj` and `p : G.Walk y (cyc (cSucc u))`.
  let W : G.Walk (cyc (cSucc u)) (cyc (cSucc u)) := Q.append (Walk.cons hadj p)
  have hWlen : L + 1 ≤ W.length := by
    rw [Walk.length_append, Walk.length_cons, hQlen]
    omega
  -- Verify `W.support.tail` is nodup (so `W` is a simple cycle of length ≥ L + 1)
  have htail_nd : W.support.tail.Nodup := by
    dsimp only [W]
    rw [Walk.support_append, Walk.support_cons]
    have hQt : Q.support.tail.Nodup := hQp.support_nodup.tail
    have hQcons : Q.support = cyc (cSucc u) :: Q.support.tail :=
      (Walk.cons_tail_support Q).symm
    rw [hQcons, List.cons_append, List.tail_cons]
    change (Q.support.tail ++ p.support).Nodup
    refine List.nodup_append.mpr ⟨hQt, hp.support_nodup, ?_⟩
    intro x hx1 y' hx2 hxy; subst hxy
    have hxC : Cmem cyc x := cycSegWalk_tail_mem_Cmem hc (cSucc u) u hx1
    by_cases hx_eq : x = cyc (cSucc u)
    · subst hx_eq
      exact start_not_mem_tail hQp hx1
    · exact hclean x hx2 hx_eq hxC
  -- Convert `W` into `IsCycleEmb G W.length cyc'` using `Walk.getVert`
  let M : ℕ := W.length
  let cyc' : Fin M → V := fun i => W.getVert i.val
  have hM3 : 3 ≤ M := by omega
  have hcyc'_inj : Function.Injective cyc' := by
    intro i j hij
    have hWsup_eq : W.support = W.support.head (Walk.support_ne_nil W) :: W.support.tail :=
      (List.cons_head_tail (Walk.support_ne_nil W)).symm
    have hnodup_get : ∀ a b : ℕ, a < M → b < M → W.getVert a = W.getVert b → a = b := by
      intro a b ha hb hab
      have hlen_t : W.support.tail.length = M := by
        rw [List.length_tail, W.length_support]; dsimp only [M]; omega
      have hget : ∀ k : ℕ, (hk : k < M) → W.support.tail.get ⟨k, by omega⟩ = W.getVert (k + 1) := by
        intro k hk
        have h := Walk.getVert_eq_support_getElem W (n := k + 1) (by omega)
        simp only [List.get_eq_getElem, List.getElem_tail, h]
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · omega
        · have hb' : b - 1 < M := by omega
          have h1 : W.getVert 0 = W.getVert M := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          have he : W.support.tail.get ⟨M - 1, by omega⟩ = W.support.tail.get ⟨b - 1, by omega⟩ := by
            rw [hget (M - 1) (by omega), hget (b - 1) (by omega),
              show M - 1 + 1 = M by omega, show b - 1 + 1 = b by omega, ← h1, ← ha0, hab]
          have := (List.nodup_iff_injective_get.mp htail_nd) he
          have : M - 1 = b - 1 := congrArg Fin.val this
          omega
      · by_cases hb0 : b = 0
        · have h1 : W.getVert 0 = W.getVert M := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          have he : W.support.tail.get ⟨a - 1, by omega⟩ = W.support.tail.get ⟨M - 1, by omega⟩ := by
            rw [hget (a - 1) (by omega), hget (M - 1) (by omega),
              show a - 1 + 1 = a by omega, show M - 1 + 1 = M by omega, ← h1, ← hb0, hab]
          have := (List.nodup_iff_injective_get.mp htail_nd) he
          have : a - 1 = M - 1 := congrArg Fin.val this
          omega
        · have he : W.support.tail.get ⟨a - 1, by omega⟩ = W.support.tail.get ⟨b - 1, by omega⟩ := by
            rw [hget (a - 1) (by omega), hget (b - 1) (by omega),
              show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, hab]
          have := (List.nodup_iff_injective_get.mp htail_nd) he
          have : a - 1 = b - 1 := congrArg Fin.val this
          omega
    exact Fin.ext (hnodup_get i.val j.val i.isLt j.isLt hij)
  have hcyc'_adj : ∀ i : Fin M, G.Adj (cyc' i) (cyc' (next i)) := by
    intro i
    dsimp only [cyc']
    by_cases hlast : i.val + 1 = M
    · have hnv : (next i).val = 0 := by
        simp only [next, Fin.val_mk, hlast, Nat.mod_self]
      have h1 : W.getVert M = cyc (cSucc u) := Walk.getVert_length W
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

/-- Helper: given a simple walk from `y ∉ C ∪ H` to `h0 ∈ H`, extract its first hit
on `C` as a clean path `p0 : y → cyc c` whose interior (and start) avoids `C ∪ H`. -/
private lemma first_hit_C_of_walk {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (huC : ¬ Cmem cyc u) (huH : u ∉ H) (hvH : v ∈ H) :
    ∃ (c : Fin L) (p0 : G.Walk u (cyc c)),
      p0.IsPath ∧
      (∀ z ∈ p0.support, z ∈ p.support) ∧
      (∀ z ∈ p0.support, z ≠ cyc c → ¬ Cmem cyc z ∧ z ∉ H) := by
  induction p with
  | nil => exact (huH hvH).elim
  | cons h1 r1 ih =>
    rename_i x1 y1 z1
    have hr1 : r1.IsPath := ((Walk.cons_isPath_iff h1 r1).mp hp).1
    by_cases hy1H : y1 ∈ H
    · obtain ⟨k, hk⟩ := hHno y1 hy1H x1 huH h1.symm
      exact (huC ⟨k, hk⟩).elim
    · by_cases hy1C : Cmem cyc y1
      · obtain ⟨c, hc⟩ := hy1C
        let p0 : G.Walk x1 (cyc c) := Walk.cons (hc ▸ h1) Walk.nil
        refine ⟨c, p0,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [show x1 ≠ cyc c from fun h => huC ⟨c, h.symm⟩]),
          ?_, ?_⟩
        · intro z hz
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rw [Walk.support_cons]
          rcases hz with rfl | rfl
          · exact List.mem_cons_self
          · rw [hc]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r1)
        · intro z hz hzc
          simp only [p0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨huC, huH⟩
          · exact absurd rfl hzc
      · obtain ⟨c, p1, hp1, hsub1, hclean1⟩ := ih hr1 hy1C hy1H hvH
        have hx1_not : x1 ∉ p1.support := fun hm =>
          ((Walk.cons_isPath_iff h1 r1).mp hp).2 (hsub1 x1 hm)
        refine ⟨c, Walk.cons h1 p1, Walk.IsPath.cons hp1 hx1_not, ?_, ?_⟩
        · intro z hz
          rw [Walk.support_cons] at hz ⊢
          rcases List.mem_cons.mp hz with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub1 z h)
        · intro z hz hzc
          rw [Walk.support_cons] at hz
          rcases List.mem_cons.mp hz with rfl | h
          · exact ⟨huC, huH⟩
          · exact hclean1 z h hzc

/-- **UNCONDITIONAL Zero-`hsingle`, Zero-`huniv` Closure of `r = 3, L = 8` (Module #190):**
For ANY connected graph with `κ(G) = 3`, `|AttSet| = 3`, `L = 8`, `AlphaLe G 4`,
`hshort`, `NotInK G`, and **arbitrary off-cycle components of `G - (C ∪ H)`**,
the `r = 3, L = 8` configuration is **100% IMPOSSIBLE**! -/
theorem r3_len8_false_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr : (AttSet G cyc H).card = 3)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL8 : L = 8)
    (htough : NotInK G)
    {a1 b1 b2 : Fin L}
    (ha1_att : AttIdx G cyc H a1)
    (hb1_att : AttIdx G cyc H b1)
    (hb2_att : AttIdx G cyc H b2)
    (hp_b1 : pos a1 b1 = 3)
    (hp_b2 : pos a1 b2 = 6)
    (hu1 : cSucc a1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu2 : cSucc b1 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc a1 ≠ cSucc b1)
    (hw1 : cPred b1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw2 : cPred b2 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred b1 ≠ cPred b2) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hAtt : (AttSet G cyc H).Nonempty := Finset.card_pos.mp (by omega)
  have hAtt3 : AttSet G cyc H = {a1, b1, b2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_AttSet.mpr ha1_att
      · exact mem_AttSet.mpr hb1_att
      · exact mem_AttSet.mpr hb2_att
    · have h12 : a1 ≠ b1 := fun h => by rw [h, pos_self] at hp_b1; omega
      have h13 : a1 ≠ b2 := fun h => by rw [h, pos_self] at hp_b2; omega
      have h23 : b1 ≠ b2 := fun h => by rw [h, hp_b2] at hp_b1; omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [h23]
      · simp [h12, h13]
  have hsucc_lt : ∀ x : Fin L, pos a1 x + 1 < L → pos a1 (cSucc x) = pos a1 x + 1 := by
    intro x hlt
    apply pos_cSucc_of_ne
    intro he
    have hp0 := congrArg (pos a1) (congrArg cPred he)
    rw [cPred_cSucc] at hp0
    have := ProofGen.Conjecture199.BJCompLemma5.pos_cPred_self hL a1
    omega
  let s : Fin L := cSucc b2
  have hpos_s : pos a1 s = 7 := by
    have := hsucc_lt b2 (by omega)
    change pos a1 (cSucc b2) = 7; omega
  have hcs_s : cSucc s = a1 := by
    apply pos_injective a1
    by_contra hne
    have hp : pos a1 (cSucc s) = pos a1 s + 1 := pos_cSucc_of_ne (by
      intro he; exact hne (congrArg (pos a1) he))
    have := pos_lt a1 (cSucc s)
    omega
  have hcs_eq : s = cPred a1 := by
    have := congrArg cPred hcs_s
    simpa [cPred_cSucc] using this
  have hs_in_I : s ∈ (AttSet G cyc H).image (@cSucc L) ∩
      (AttSet G cyc H).image (@cPred L) :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (mem_AttSet.mpr hb2_att),
       hcs_eq ▸ Finset.mem_image_of_mem _ (mem_AttSet.mpr ha1_att)⟩
  -- Step 1: get off-cycle neighbor `y` of `s`
  obtain ⟨y, hyC, hyH, hs_y⟩ :=
    r3_len8_s_has_off_nbr_multi hmax hconn hdisj hHno hG hκ
      hHne hr halpha hshort hL8 htough ha1_att hb1_att hb2_att hp_b1 hp_b2
      hu1 hu2 hu_ne hw1 hw2 hw_ne
  -- Step 2: `G - {cyc s, cyc b1}` is connected (`κ(G) = 3`), connect `y` to `h0 ∈ H`
  obtain ⟨h0, hh0⟩ := hHne
  have hsep : SepGe G 3 := sepGe_of_vertexConnectivity hG hκ
  have hS_lt : ({cyc s, cyc b1} : Finset V).card < 3 := by
    have hle := Finset.card_insert_le (cyc s) {cyc b1}
    simp at hle; omega
  have hconnS := hsep {cyc s, cyc b1} hS_lt
  have hy_mem : y ∈ (({cyc s, cyc b1} : Finset V) : Set V)ᶜ := by
    simp [show y ≠ cyc s from fun h => hyC ⟨s, h.symm⟩,
          show y ≠ cyc b1 from fun h => hyC ⟨b1, h.symm⟩]
  have hh0_mem : h0 ∈ (({cyc s, cyc b1} : Finset V) : Set V)ᶜ := by
    simp [hdisj h0 hh0 s, hdisj h0 hh0 b1]
  obtain ⟨pInd⟩ := hconnS.preconnected ⟨y, hy_mem⟩ ⟨h0, hh0_mem⟩
  let pG : G.Walk y h0 := pInd.toPath.val.map (Embedding.induce (G := G) _).toHom
  have hpG_path : pG.IsPath :=
    (pInd.toPath.property).map (Embedding.induce (G := G) _).injective
  have hpG_avoid : ∀ z ∈ pG.support, z ≠ cyc s ∧ z ≠ cyc b1 := by
    have hmap : ∀ {u v : {w : V // w ∈ (({cyc s, cyc b1} : Finset V) : Set V)ᶜ}}
        (q : (G.induce (({cyc s, cyc b1} : Finset V) : Set V)ᶜ).Walk u v),
        ∀ z ∈ (q.map (Embedding.induce (G := G) _).toHom).support,
          z ≠ cyc s ∧ z ≠ cyc b1 := by
      intro u v q
      induction q with
      | nil =>
        rename_i a
        intro z hz
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
        subst hz
        have := a.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or] at this
        exact this
      | cons h r ih =>
        rename_i a b c
        intro z hz
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hrest
        · have := a.property
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton, not_or] at this
          exact this
        · exact ih z hrest
    exact hmap pInd.toPath.val
  -- Step 3: take first hit of `pG` on `C`
  obtain ⟨c, p0, hp0, hp0_sub, hp0_clean⟩ :=
    first_hit_C_of_walk hHno pG hpG_path hyC hyH hh0
  have hc_ne : c ≠ s ∧ c ≠ b1 := by
    have hv := hpG_avoid (cyc c) (hp0_sub (cyc c) (Walk.end_mem_support p0))
    exact ⟨fun h => hv.1 (congrArg cyc h), fun h => hv.2 (congrArg cyc h)⟩
  have hlt8 : pos a1 c < 8 := by have := pos_lt a1 c; omega
  have hcases : pos a1 c = 0 ∨ pos a1 c = 1 ∨ pos a1 c = 2 ∨ pos a1 c = 3 ∨
      pos a1 c = 4 ∨ pos a1 c = 5 ∨ pos a1 c = 6 ∨ pos a1 c = 7 := by omega
  have hno_inner : ∀ (ht : pos a1 c = 1 ∨ pos a1 c = 2 ∨ pos a1 c = 4 ∨ pos a1 c = 5),
      False := fun ht => by
    have hnotV_walk : ∀ z ∈ (Walk.cons hs_y p0).support, z ∉ Vatt G cyc H := by
      intro z hz hzV
      obtain ⟨k, hk, hEq⟩ := mem_Vatt.mp hzV
      rw [Walk.support_cons] at hz
      have hmem_k : k ∈ AttSet G cyc H := mem_AttSet.mpr hk
      rw [hAtt3] at hmem_k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k
      rcases List.mem_cons.mp hz with rfl | hz0
      · have hp : pos a1 k = pos a1 s := congrArg (pos a1) (hcyc hEq)
        rw [hpos_s] at hp
        rcases hmem_k with hk_eq | hk_eq | hk_eq
        · rw [hk_eq, pos_self] at hp; omega
        · rw [hk_eq, hp_b1] at hp; omega
        · rw [hk_eq, hp_b2] at hp; omega
      · by_cases hzc : z = cyc c
        · rw [hzc] at hEq
          have hk_eq := hcyc hEq
          rw [hk_eq] at hmem_k
          rcases hmem_k with hc_eq | hc_eq | hc_eq
          · rw [hc_eq, pos_self] at ht; omega
          · rw [hc_eq, hp_b1] at ht; omega
          · rw [hc_eq, hp_b2] at ht; omega
        · exact (hp0_clean z hz0 hzc).1 ⟨k, hEq⟩
    let wInd : (G.induce (((Vatt G cyc H : Finset V) : Set V)ᶜ)).Walk
        ⟨cyc s, hnotV_walk _ (Walk.start_mem_support _)⟩
        ⟨cyc c, hnotV_walk _ (Walk.end_mem_support _)⟩ :=
      (Walk.cons hs_y p0).induce (((Vatt G cyc H : Finset V) : Set V)ᶜ) hnotV_walk
    have hEq := no_walk_BC_inter_to_other_in_delVatt hmax hconn hdisj hHno
      (by omega) hAtt hshort hs_in_I wInd rfl rfl
    exact hc_ne.1 hEq.symm
  rcases hcases with h | h | h | h | h | h | h | h
  · -- `c = a1 = cSucc s`: splice `s — y — p0 — a1` into cycle edge `s — a1`
    have hc_a1 : c = a1 := pos_injective a1 (h.trans (pos_self a1).symm)
    subst hc_a1
    let p0' : G.Walk y (cyc (cSucc s)) := p0.copy rfl (congrArg cyc hcs_s.symm)
    have hp0'_path : p0'.IsPath := by rw [Walk.isPath_copy]; exact hp0
    have hp0'_clean : ∀ z ∈ p0'.support, z ≠ cyc (cSucc s) → ¬ Cmem cyc z := by
      intro z hz hne
      rw [Walk.support_copy] at hz
      exact (hp0_clean z hz (by rwa [← hcs_s])).1
    exact false_of_adj_clean_path_cSucc hmax hyC hs_y p0' hp0'_path hp0'_clean
  · exact hno_inner (Or.inl h)
  · exact hno_inner (Or.inr (Or.inl h))
  · exact hc_ne.2 (pos_injective a1 (h.trans hp_b1.symm))
  · exact hno_inner (Or.inr (Or.inr (Or.inl h)))
  · exact hno_inner (Or.inr (Or.inr (Or.inr h)))
  · -- `c = b2` (`s = cSucc b2`): splice `b2 — p0.reverse — y — s` into cycle edge `b2 — s`
    have hc_b2 : c = b2 := pos_injective a1 (h.trans hp_b2.symm)
    subst hc_b2
    have hnot_s : cyc s ∉ p0.support := fun hm => (hpG_avoid (cyc s) (hp0_sub _ hm)).1 rfl
    let q : G.Walk y (cyc s) := (Walk.cons hs_y p0).reverse.dropUntil y
      (by simp [Walk.support_reverse, Walk.start_mem_support])
    have hp_rev : p0.reverse.IsPath := hp0.reverse
    have hfirst : ∃ (w : V) (hw : G.Adj (cyc c) w) (pw : G.Walk w (cyc s)),
        ¬ Cmem cyc w ∧ pw.IsPath ∧ (∀ z ∈ pw.support, z ≠ cyc s → ¬ Cmem cyc z) := by
      cases hpr : p0.reverse with
      | nil => exact (hyC ⟨c, rfl⟩).elim
      | cons hw rest =>
        rename_i w
        have hrest_p : rest.IsPath := ((Walk.cons_isPath_iff hw rest).mp (hpr ▸ hp_rev)).1
        have hw_p0 : w ∈ p0.support := by
          have : w ∈ p0.reverse.support := by
            rw [hpr, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hw_ne_b2 : w ≠ cyc c := (G.ne_of_adj hw).symm
        have hs_not_rest : cyc s ∉ rest.support := fun hm => by
          apply hnot_s
          have : cyc s ∈ p0.reverse.support := by
            rw [hpr, Walk.support_cons]; exact List.mem_cons_of_mem _ hm
          rwa [Walk.support_reverse, List.mem_reverse] at this
        refine ⟨w, hw, rest.concat hs_y.symm, (hp0_clean w hw_p0 hw_ne_b2).1,
          Walk.IsPath.concat hrest_p hs_not_rest hs_y.symm, ?_⟩
        intro z hz hzs
        rw [Walk.support_concat] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · have hz_p0 : z ∈ p0.support := by
            have : z ∈ p0.reverse.support := by
              rw [hpr, Walk.support_cons]; exact List.mem_cons_of_mem _ h1
            rwa [Walk.support_reverse, List.mem_reverse] at this
          have hne_b2 : z ≠ cyc c := fun he => by
            rw [he] at h1
            exact ((Walk.cons_isPath_iff hw rest).mp (hpr ▸ hp_rev)).2 h1
          exact (hp0_clean z hz_p0 hne_b2).1
        · exact absurd (List.mem_singleton.mp h2) hzs
    obtain ⟨w, hw, pw, hwC, hpw, hpw_clean⟩ := hfirst
    exact false_of_adj_clean_path_cSucc hmax hwC hw pw hpw hpw_clean
  · exact hc_ne.1 (pos_injective a1 (h.trans hpos_s.symm))

end ProofGen.Conjecture199.BJCompR3Len8Closed
