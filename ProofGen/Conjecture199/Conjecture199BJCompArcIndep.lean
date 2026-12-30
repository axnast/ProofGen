import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompLemma6

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `Arc`-Independence of `U` and `W` (Module #200)

Generalizes Bigalke–Jung Component Lemma 1 (`comp_U_indep`, `comp_W_indep`) from
single edges to **arbitrary `Arc`s** avoiding `C ∪ H`, and derives a fundamental
structural theorem for ALL regimes under `AlphaLe G (|AttSet| + 1)`:

1. **`no_arc_between_succs_of_component`**:
   For ANY `i ≠ j ∈ AttSet G cyc H` and arbitrary off-cycle components of `G - (C ∪ H)`,
   **`IsEmpty (Arc G cyc H (cyc (cSucc i)) (cyc (cSucc j)))`**!
2. **`no_arc_between_preds_of_component`**:
   Exact mirror under `cyc' t := cyc (-t)`:
   **`IsEmpty (Arc G cyc H (cyc (cPred i)) (cyc (cPred j)))`**!
3. **`off_cycle_has_unique_U_nbr`**:
   Under `AlphaLe G (|AttSet| + 1)`, `hHno`, and `H.Nonempty`, EVERY vertex
   `y ∉ C ∪ H` has a **UNIQUE** neighbor in `USucc G cyc H`!
   - *Existence*: otherwise `{h0, y} ∪ USucc` is an independent set of size `r + 2`.
   - *Uniqueness*: two distinct neighbors `u_i, u_j ∈ USucc` give `Arc u_i → u_j`.
4. **`off_cycle_has_unique_W_nbr`**:
   Exact mirror: every `y ∉ C ∪ H` has a **UNIQUE** neighbor in `WPred G cyc H`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompArcIndep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Zero-`hsingle`, ALL `r ≥ 2`, ALL `L ≥ 3`:**
No `Arc` avoiding `C ∪ H` joins two distinct successors `cSucc i, cSucc j` of
attachments of one component `H` (Module #200). -/
theorem no_arc_between_succs_of_component {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j) :
    IsEmpty (Arc G cyc H (cyc (cSucc i)) (cyc (cSucc j))) := by
  refine ⟨fun B => ?_⟩
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hpos_j_pos : 1 ≤ pos i j := by
    by_contra h0
    have he : pos i j = 0 := by omega
    exact hij (pos_injective i (by rw [pos_self, he]))
  have hpos_j_lt : pos i j < L := pos_lt i j
  have hp_not_last : pos i j + 1 < L := by
    by_contra hge
    have hpeq : pos i j = L - 1 := by omega
    have hji : cSucc j = i := pos_injective i (by
      rw [pos_self]
      by_contra hne
      have h1 := pos_cSucc_of_ne (base := i) (a := j) (fun h => hne (by rw [h, pos_self]))
      have := pos_lt i (cSucc j); omega)
    exact false_of_att_consec hmax hconn hdisj hj (hji ▸ hi)
  have hp_ui : pos i (cSucc i) = 1 := pos_cSucc_self hL i
  have hcj_ne_i : cSucc j ≠ i := fun he => by
    have : j = cPred i := by rw [← cPred_cSucc j, he]
    have := congrArg (pos i) this
    have := BJCompLemma5.pos_cPred_self hL i; omega
  have hp_uj : pos i (cSucc j) = pos i j + 1 := pos_cSucc_of_ne (base := i) hcj_ne_i
  obtain ⟨hp_ij, hmid_ij⟩ := exists_HPath hcyc hconn hdisj hi hj hij
  let s1 : G.Walk (cyc (cSucc i)) (cyc j) := cycSegWalk hc (cSucc i) j
  let s2 : G.Walk (cyc (cSucc j)) (cyc i) := cycSegWalk hc (cSucc j) i
  let P : G.Walk (cyc j) (cyc i) := (s1.reverse.append B.p).append s2
  let Q : G.Walk (cyc i) (cyc j) := hp_ij.p
  have hs1_len : s1.length = pos i j - 1 := by
    rw [cycSegWalk_length, fdist_eq_sub_of_pos_le i (cSucc i) j (by omega), hp_ui]
  have hs2_len : s2.length = L - pos i j - 1 := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i (cSucc j) i (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hBlen : 1 ≤ B.p.length := by
    by_contra hlt
    have hp : pos i (cSucc i) = pos i (cSucc j) :=
      congrArg (pos i) (hcyc (Walk.eq_of_length_eq_zero (by omega : B.p.length = 0)))
    omega
  have hP_len : L - 1 ≤ P.length := by
    dsimp only [P]; simp only [Walk.length_append, Walk.length_reverse]; omega
  have hQ_len : 2 ≤ Q.length := by
    obtain ⟨z, hz, hzi, hzj, _⟩ := hmid_ij
    have hsub : ({cyc i, cyc j, z} : Finset V) ⊆ Q.support.toFinset := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [List.mem_toFinset]
      rcases hw with rfl | rfl | rfl
      · exact Walk.start_mem_support _
      · exact Walk.end_mem_support _
      · exact hz
    have hcard3 : ({cyc i, cyc j, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc.ne hij, hzi.symm]),
          Finset.card_insert_of_notMem (by simp [hzj.symm]), Finset.card_singleton]
    have hle : 3 ≤ Q.support.length :=
      calc 3 = ({cyc i, cyc j, z} : Finset V).card := hcard3.symm
        _ ≤ Q.support.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.support.length := List.toFinset_card_le _
    have := Q.length_support; omega
  have hpos_iter : ∀ (x : Fin L) (k : ℕ), pos i x + k < L → pos i (next^[k] x) = pos i x + k := by
    intro x k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hlt; rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne_i : next (next^[k] x) ≠ i := by
        intro he
        have : next^[k] x = cPred i := by
          have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i) this
        have := BJCompLemma5.pos_cPred_self hL i; omega
      rw [show next (next^[k] x) = cSucc (next^[k] x) from (cSucc_eq_next _).symm,
          pos_cSucc_of_ne (base := i) hne_i, hprev]; omega
  have hs1_sup : ∀ z ∈ s1.support, ∃ k : Fin L, cyc k = z ∧ 1 ≤ pos i k ∧ pos i k ≤ pos i j := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd := fdist_eq_sub_of_pos_le i (cSucc i) j (by omega : pos i (cSucc i) ≤ pos i j)
    have hm_le : m ≤ pos i j - 1 := by have := List.mem_range.mp hm_lt; omega
    have hpk := hpos_iter (cSucc i) m (by omega)
    exact ⟨next^[m] (cSucc i), rfl, by omega, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ k : Fin L, cyc k = z ∧ (k = i ∨ pos i j + 1 ≤ pos i k) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist (cSucc j) i = L - pos i j - 1 := by
      have := fdist_eq_wrap_of_pos_gt i (cSucc j) i (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hm_le : m ≤ L - pos i j - 1 := by have := List.mem_range.mp hm_lt; omega
    by_cases htop : m = L - pos i j - 1
    · subst htop; exact ⟨next^[L - pos i j - 1] (cSucc j), rfl,
        Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter (cSucc j) m (by omega)
      exact ⟨next^[m] (cSucc j), rfl, Or.inr (by omega)⟩
  have hAB_path : (s1.reverse.append B.p).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr
      ⟨(cycSegWalk_isPath hc (cSucc i) j).reverse.support_nodup, B.isPath.support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨k, rfl, hk1, hk2⟩ := hs1_sup z hz1
    rcases arc_mem_support_Cmem_eq B (List.mem_of_mem_tail hz2) ⟨k, rfl⟩ with he | he
    · have hku : k = cSucc i := hcyc he; subst hku
      exact start_not_mem_tail B.isPath hz2
    · have hp : pos i k = pos i (cSucc j) := congrArg (pos i) (hcyc he); omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append]
    refine List.nodup_append.mpr
      ⟨hAB_path.support_nodup, (cycSegWalk_isPath hc (cSucc j) i).support_nodup.tail, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨k, rfl, hk⟩ := hs2_sup z (List.mem_of_mem_tail hz2)
    rw [Walk.support_append] at hz1
    rcases List.mem_append.mp hz1 with hs | hB
    · rw [Walk.support_reverse, List.mem_reverse] at hs
      obtain ⟨k', hck', hk1', hk2'⟩ := hs1_sup (cyc k) hs
      have hkeq : k' = k := hcyc hck'; subst hkeq
      rcases hk with rfl | hge
      · rw [pos_self] at hk1'; omega
      · omega
    · rcases arc_mem_support_Cmem_eq B (List.mem_of_mem_tail hB) ⟨k, rfl⟩ with he | he
      · have hp : pos i k = pos i (cSucc i) := congrArg (pos i) (hcyc he)
        rcases hk with rfl | hge
        · rw [pos_self] at hp; omega
        · omega
      · have hku : k = cSucc j := hcyc he; subst hku
        exact start_not_mem_tail (cycSegWalk_isPath hc (cSucc j) i) hz2
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rw [Walk.support_append] at h1
      rcases List.mem_append.mp h1 with hs | hB
      · rw [Walk.support_reverse, List.mem_reverse] at hs
        obtain ⟨k, rfl, _⟩ := hs1_sup z hs; exact hdisj _ hzH k rfl
      · have hBm := List.mem_of_mem_tail hB
        by_cases hzu : z = cyc (cSucc i)
        · exact hdisj _ (hzu ▸ hzH) (cSucc i) rfl
        · by_cases hzv : z = cyc (cSucc j)
          · exact hdisj _ (hzv ▸ hzH) (cSucc j) rfl
          · exact (B.interior z hBm hzu hzv).2 hzH
    · obtain ⟨k, rfl, _⟩ := hs2_sup z (List.mem_of_mem_tail h2)
      exact hdisj _ hzH k rfl
  have hdisj_PQ : P.support.tail.Disjoint Q.support.tail := by
    intro z hzP hzQ
    have hQm : z ∈ Q.support := List.mem_of_mem_tail hzQ
    by_cases hzi : z = cyc i
    · subst hzi; exact start_not_mem_tail hp_ij.isPath hzQ
    · by_cases hzj : z = cyc j
      · subst hzj; exact start_not_mem_tail hP_path hzP
      · exact hP_not_H z (List.mem_of_mem_tail hzP) (hp_ij.interior_H z hQm hzi hzj)
  exact false_of_two_paths' hmax hP_path hp_ij.isPath hdisj_PQ
    (by omega) (by change 2 ≤ hp_ij.p.length at hQ_len; omega) (by change 2 ≤ hp_ij.p.length at hQ_len; omega)

/-- **Zero-`hsingle` mirror:** No `Arc` avoiding `C ∪ H` joins two distinct
predecessors `cPred i, cPred j` of attachments of one component `H` (Module #200). -/
theorem no_arc_between_preds_of_component {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j) :
    IsEmpty (Arc G cyc H (cyc (cPred i)) (cyc (cPred j))) := by
  let cyc' : Fin L → V := fun t => cyc (-t)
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
  have hmax' : IsLongestCycle G L cyc' := by
    refine ⟨⟨hmax.1.1, fun x y h => neg_injective (hmax.1.2.1 h), fun t => ?_⟩, hmax.2⟩
    have hc : cSucc (-cSucc t) = -t := by rw [hneg_cSucc, cPred_cSucc]
    exact (hc ▸ hmax.1.2.2 (-cSucc t)).symm
  have hdisj' : ∀ x ∈ H, ∀ t : Fin L, x ≠ cyc' t := fun x hx t => hdisj x hx (-t)
  have hCmem_eq : ∀ z, Cmem cyc' z ↔ Cmem cyc z := fun z =>
    ⟨fun ⟨t, ht⟩ => ⟨-t, ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa [cyc'] using ht⟩⟩
  refine ⟨fun B => ?_⟩
  let B' : Arc G cyc' H (cyc' (cSucc (-i))) (cyc' (cSucc (-j))) :=
    { p := B.p.copy (by simp [cyc', hneg_cSucc, neg_neg]) (by simp [cyc', hneg_cSucc, neg_neg])
      isPath := (Walk.isPath_copy _ _ _).mpr B.isPath
      interior := fun z hz h1 h2 => by
        rw [Walk.support_copy] at hz
        have h := B.interior z hz (by simpa [cyc', hneg_cSucc, neg_neg] using h1)
                                  (by simpa [cyc', hneg_cSucc, neg_neg] using h2)
        exact ⟨fun hc => h.1 ((hCmem_eq z).mp hc), h.2⟩ }
  exact (no_arc_between_succs_of_component hmax' hconn hdisj'
    (fun he => hij (neg_injective he))
    (by obtain ⟨x, hxH, hxi⟩ := hi; exact ⟨x, hxH, by simpa [cyc', neg_neg] using hxi⟩)
    (by obtain ⟨x, hxH, hxj⟩ := hj; exact ⟨x, hxH, by simpa [cyc', neg_neg] using hxj⟩)).false B'

/-- **Zero-`hsingle`, ALL `r ≥ 1`, ALL `L ≥ 3`:**
Under `AlphaLe G (|AttSet| + 1)`, `hHno`, and `H.Nonempty`, EVERY off-cycle vertex
`y ∉ C ∪ H` has a **UNIQUE** neighbor in `USucc G cyc H` (Module #200)! -/
theorem off_cycle_has_unique_U_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ∃! u : V, u ∈ USucc G cyc H ∧ G.Adj y u := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  -- Existence: otherwise `insert h0 (insert y (USucc G cyc H))` is independent of size `r + 2`
  have hex : ∃ u : V, u ∈ USucc G cyc H ∧ G.Adj y u := by
    by_contra hno
    push Not at hno
    obtain ⟨h0, hh0⟩ := hHne
    let U : Finset V := USucc G cyc H
    have hU_card : U.card = (AttSet G cyc H).card := by
      dsimp only [U, USucc, AttSet]
      exact Finset.card_image_of_injective _ (hcyc.comp cSucc_injective)
    have hy_notU : y ∉ U := fun hm => by
      obtain ⟨j, _, hj⟩ := mem_USucc.mp hm; exact hyC ⟨cSucc j, hj⟩
    have hh0_notU : h0 ∉ U := fun hm => by
      obtain ⟨j, _, hj⟩ := mem_USucc.mp hm; exact hdisj h0 hh0 (cSucc j) hj.symm
    have hh0_ne_y : h0 ≠ y := fun h => hyH (h ▸ hh0)
    let I : Finset V := insert h0 (insert y U)
    have hI_card : I.card = (AttSet G cyc H).card + 2 := by
      dsimp only [I]
      rw [Finset.card_insert_of_notMem (by simp [hh0_ne_y, hh0_notU]),
          Finset.card_insert_of_notMem hy_notU, hU_card]
    have hI_indep : G.IsIndepSet (I : Set V) := by
      intro x hx z hz hne hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hz
      rcases hx with rfl | rfl | hxU <;> rcases hz with rfl | rfl | hzU
      · exact hne rfl
      · obtain ⟨k, hk⟩ := hHno x hh0 z hyH hadj; exact hyC ⟨k, hk⟩
      · obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hzU
        exact false_of_att_consec hmax hconn hdisj hj ⟨x, hh0, hadj.symm⟩
      · obtain ⟨k, hk⟩ := hHno z hh0 x hyH hadj.symm; exact hyC ⟨k, hk⟩
      · exact hne rfl
      · exact hno z hzU hadj
      · obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hxU
        exact false_of_att_consec hmax hconn hdisj hj ⟨z, hh0, hadj⟩
      · exact hno x hxU hadj.symm
      · exact comp_U_indep hmax hconn hdisj hxU hzU hne hadj
    have := halpha I hI_indep
    omega
  obtain ⟨u, huU, hyu⟩ := hex
  refine ⟨u, ⟨huU, hyu⟩, ?_⟩
  intro v ⟨hvU, hyv⟩
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := mem_USucc.mp huU
  obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hvU
  have hij : i ≠ j := fun he => hne (by subst he; rfl)
  let B : Arc G cyc H (cyc (cSucc i)) (cyc (cSucc j)) :=
    { p := Walk.cons hyu.symm (Walk.cons hyv Walk.nil)
      isPath := by
        rw [Walk.isPath_def]
        change ([cyc (cSucc i), y, cyc (cSucc j)] : List V).Nodup
        simp [show cyc (cSucc i) ≠ y from fun h => hyC ⟨cSucc i, h⟩,
              show y ≠ cyc (cSucc j) from fun h => hyC ⟨cSucc j, h.symm⟩,
              Ne.symm hne]
      interior := fun z hz h1 h2 => by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact ⟨hyC, hyH⟩
        · exact absurd rfl h2 }
  exact (no_arc_between_succs_of_component hmax hconn hdisj hij hi hj).false B

/-- **Zero-`hsingle` mirror:** Under `AlphaLe G (|AttSet| + 1)`, `hHno`, and `H.Nonempty`,
EVERY off-cycle vertex `y ∉ C ∪ H` has a **UNIQUE** neighbor in `WPred G cyc H` (Module #200)! -/
theorem off_cycle_has_unique_W_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y : V} (hyC : ¬ Cmem cyc y) (hyH : y ∉ H) :
    ∃! w : V, w ∈ WPred G cyc H ∧ G.Adj y w := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hex : ∃ w : V, w ∈ WPred G cyc H ∧ G.Adj y w := by
    by_contra hno
    push Not at hno
    obtain ⟨h0, hh0⟩ := hHne
    let W : Finset V := WPred G cyc H
    have hW_card : W.card = (AttSet G cyc H).card := by
      dsimp only [W, WPred, AttSet]
      exact Finset.card_image_of_injective _ (hcyc.comp BJCompLemma4.cPred_injective')
    have hy_notW : y ∉ W := fun hm => by
      obtain ⟨j, _, hj⟩ := mem_WPred.mp hm; exact hyC ⟨cPred j, hj⟩
    have hh0_notW : h0 ∉ W := fun hm => by
      obtain ⟨j, _, hj⟩ := mem_WPred.mp hm; exact hdisj h0 hh0 (cPred j) hj.symm
    have hh0_ne_y : h0 ≠ y := fun h => hyH (h ▸ hh0)
    let I : Finset V := insert h0 (insert y W)
    have hI_card : I.card = (AttSet G cyc H).card + 2 := by
      dsimp only [I]
      rw [Finset.card_insert_of_notMem (by simp [hh0_ne_y, hh0_notW]),
          Finset.card_insert_of_notMem hy_notW, hW_card]
    have hI_indep : G.IsIndepSet (I : Set V) := by
      intro x hx z hz hne hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hz
      rcases hx with rfl | rfl | hxW <;> rcases hz with rfl | rfl | hzW
      · exact hne rfl
      · obtain ⟨k, hk⟩ := hHno x hh0 z hyH hadj; exact hyC ⟨k, hk⟩
      · obtain ⟨j, hj, rfl⟩ := mem_WPred.mp hzW
        have hpred : AttIdx G cyc H (cPred j) := ⟨x, hh0, hadj.symm⟩
        exact false_of_att_consec hmax hconn hdisj hpred (by rw [cSucc_cPred]; exact hj)
      · obtain ⟨k, hk⟩ := hHno z hh0 x hyH hadj.symm; exact hyC ⟨k, hk⟩
      · exact hne rfl
      · exact hno z hzW hadj
      · obtain ⟨j, hj, rfl⟩ := mem_WPred.mp hxW
        have hpred : AttIdx G cyc H (cPred j) := ⟨z, hh0, hadj⟩
        exact false_of_att_consec hmax hconn hdisj hpred (by rw [cSucc_cPred]; exact hj)
      · exact hno x hxW hadj.symm
      · exact comp_W_indep hmax hconn hdisj hxW hzW hne hadj
    have := halpha I hI_indep
    omega
  obtain ⟨w, hwW, hyw⟩ := hex
  refine ⟨w, ⟨hwW, hyw⟩, ?_⟩
  intro v ⟨hvW, hyv⟩
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := mem_WPred.mp hwW
  obtain ⟨j, hj, rfl⟩ := mem_WPred.mp hvW
  have hij : i ≠ j := fun he => hne (by subst he; rfl)
  let B : Arc G cyc H (cyc (cPred i)) (cyc (cPred j)) :=
    { p := Walk.cons hyw.symm (Walk.cons hyv Walk.nil)
      isPath := by
        rw [Walk.isPath_def]
        change ([cyc (cPred i), y, cyc (cPred j)] : List V).Nodup
        simp [show cyc (cPred i) ≠ y from fun h => hyC ⟨cPred i, h⟩,
              show y ≠ cyc (cPred j) from fun h => hyC ⟨cPred j, h.symm⟩,
              Ne.symm hne]
      interior := fun z hz h1 h2 => by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact ⟨hyC, hyH⟩
        · exact absurd rfl h2 }
  exact (no_arc_between_preds_of_component hmax hconn hdisj hij hi hj).false B

end ProofGen.Conjecture199.BJCompArcIndep
