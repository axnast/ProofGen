import ProofGen.Conjecture199.Conjecture199BJLemmaVConeU0WArc

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, ALL `L ≥ 6`: `u0`–`w0` Two-Edge Swap Kills (Module #244)

For ANY graph `G`, longest cycle `cyc : Fin L → V`, component `H`, universal-adjacent
length-2 segment `seg0 = (i0, u0, w0, a1)` (`pos i0 a1 = 3`), and `h ∈ H` joining
`i0` and `a1` (`i0 ~ h`, `a1 ~ h`):

Inserting the edge `(u0, w0)` into ANY cycle edge `(k, cSucc k)` (`3 ≤ pos i0 k`,
`pos i0 k + 1 < L`) and closing `i0 — h — a1` visits **ALL `L` vertices of `C`
plus `h ∈ H`** (length `L + 1 > L`), contradicting `IsLongestCycle`!

1. **`cone_seg0_not_u0_k_and_w0_cSucc_k`**:
   For `3 ≤ pos i0 k` and `pos i0 k + 1 < L`: `u0 ~ k → ¬ (w0 ~ cSucc k)`.
2. **`cone_seg0_not_w0_k_and_u0_cSucc_k`**:
   For `3 ≤ pos i0 k` and `pos i0 k + 1 < L`: `w0 ~ k → ¬ (u0 ~ cSucc k)`.
3. **`cone_seg0_not_u0_k_and_w0_cPred_k`**:
   Immediate corollary (`k' := cPred k`): for `4 ≤ pos i0 k`, `u0 ~ k → ¬ (w0 ~ cPred k)`.
4. **`cone_seg0_not_w0_k_and_u0_cPred_k`**:
   Immediate corollary: for `4 ≤ pos i0 k`, `w0 ~ k → ¬ (u0 ~ cPred k)`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeSeg0Swap

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma swap_kill_core {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 k x y : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hpos_a1 : pos i0 a1 = 3)
    (hk_lo : 3 ≤ pos i0 k)
    (hk_hi : pos i0 k + 1 < L)
    (hx_set : x = cSucc i0 ∨ x = cPred a1)
    (hy_set : y = cSucc i0 ∨ y = cPred a1)
    (hxy : x ≠ y)
    (hkx : G.Adj (cyc k) (cyc x))
    (hyck : G.Adj (cyc y) (cyc (cSucc k))) :
    False := by
  have hc : IsCycleEmb G L cyc := hmax.1
  have hL : 3 ≤ L := hc.1
  have hcyc : Function.Injective cyc := hc.2.1
  have hcyc_adj : ∀ i : Fin L, G.Adj (cyc i) (cyc (cSucc i)) := fun i => by
    have := hc.2.2 i; simpa [cSucc_eq_next] using this
  have hsucc_lt : ∀ z : Fin L, pos i0 z + 1 < L → pos i0 (cSucc z) = pos i0 z + 1 := by
    intro z hlt; apply pos_cSucc_of_ne; intro he
    have := congrArg (pos i0) (congrArg cPred he); rw [cPred_cSucc] at this
    have := BJCompLemma5.pos_cPred_self hL i0; omega
  have hp_u0 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hL i0
  have hp_w0 : pos i0 (cPred a1) = 2 := by
    have hne : i0 ≠ a1 := fun he => by rw [← he, pos_self] at hpos_a1; omega
    have := pos_cPred_of_ne (base := i0) (a := a1) hne
    change pos i0 (cPred a1) = 2; omega
  have hp_x : pos i0 x = 1 ∨ pos i0 x = 2 := by
    rcases hx_set with rfl | rfl <;> [exact Or.inl hp_u0; exact Or.inr hp_w0]
  have hp_y : pos i0 y = 1 ∨ pos i0 y = 2 := by
    rcases hy_set with rfl | rfl <;> [exact Or.inl hp_u0; exact Or.inr hp_w0]
  have h_u0_w0 : G.Adj (cyc (cSucc i0)) (cyc (cPred a1)) := by
    have he : cSucc (cSucc i0) = cPred a1 :=
      pos_injective i0 (by have := hsucc_lt (cSucc i0) (by omega); omega)
    exact he ▸ hcyc_adj (cSucc i0)
  have h_xy_adj : G.Adj (cyc x) (cyc y) := by
    rcases hx_set with rfl | rfl <;> rcases hy_set with rfl | rfl
    · exact absurd rfl hxy
    · exact h_u0_w0
    · exact h_u0_w0.symm
    · exact absurd rfl hxy
  have hp_ck : pos i0 (cSucc k) = pos i0 k + 1 := hsucc_lt k hk_hi
  have hpos_iter : ∀ (z : Fin L) (m : ℕ), pos i0 z + m < L →
      pos i0 (next^[m] z) = pos i0 z + m := by
    intro z m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hlt; rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne_i0 : next (next^[m] z) ≠ i0 := by
        intro he
        have : next^[m] z = cPred i0 := by
          have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i0) this
        have := BJCompLemma5.pos_cPred_self hL i0; omega
      rw [show next (next^[m] z) = cSucc (next^[m] z) from (cSucc_eq_next _).symm,
          pos_cSucc_of_ne (base := i0) hne_i0, hprev]; omega
  let s1 : G.Walk (cyc a1) (cyc k) := cycSegWalk hc a1 k
  let s2 : G.Walk (cyc (cSucc k)) (cyc i0) := cycSegWalk hc (cSucc k) i0
  let mid : G.Walk (cyc x) (cyc i0) := Walk.cons h_xy_adj (Walk.cons hyck s2)
  let P : G.Walk (cyc a1) (cyc i0) := s1.append (Walk.cons hkx mid)
  let Q : G.Walk (cyc i0) (cyc a1) := Walk.cons h0h (Walk.cons ha1h.symm Walk.nil)
  have hs1_len : s1.length = pos i0 k - 3 := by
    rw [cycSegWalk_length]
    have := fdist_eq_sub_of_pos_le i0 a1 k (by omega); omega
  have hs2_len : s2.length = L - (pos i0 k + 1) := by
    rw [cycSegWalk_length]
    have := fdist_eq_wrap_of_pos_gt i0 (cSucc k) i0 (by rw [pos_self]; omega)
    rw [pos_self] at this; omega
  have hP_len : P.length = L - 1 := by
    dsimp only [P, mid]
    simp only [Walk.length_append, Walk.length_cons]
    omega
  have hQ_len : Q.length = 2 := rfl
  have hs1_sup : ∀ z ∈ s1.support, ∃ j : Fin L, cyc j = z ∧ 3 ≤ pos i0 j ∧ pos i0 j ≤ pos i0 k := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist a1 k = pos i0 k - 3 := by
      have := fdist_eq_sub_of_pos_le i0 a1 k (by omega); omega
    have hm_le : m ≤ pos i0 k - 3 := by have := List.mem_range.mp hm_lt; omega
    have hpk := hpos_iter a1 m (by omega)
    exact ⟨next^[m] a1, rfl, by omega, by omega⟩
  have hs2_sup : ∀ z ∈ s2.support, ∃ j : Fin L, cyc j = z ∧ (j = i0 ∨ pos i0 k + 1 ≤ pos i0 j) := by
    intro z hz; rw [cycSegWalk_support] at hz
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_map.mp hz
    have hfd : fdist (cSucc k) i0 = L - (pos i0 k + 1) := by
      have := fdist_eq_wrap_of_pos_gt i0 (cSucc k) i0 (by rw [pos_self]; omega)
      rw [pos_self] at this; omega
    have hm_le : m ≤ L - (pos i0 k + 1) := by have := List.mem_range.mp hm_lt; omega
    by_cases htop : m = L - (pos i0 k + 1)
    · subst htop
      exact ⟨next^[L - (pos i0 k + 1)] (cSucc k), rfl,
        Or.inl (by rw [← hfd, next_iter_fdist])⟩
    · have hpk := hpos_iter (cSucc k) m (by omega)
      exact ⟨next^[m] (cSucc k), rfl, Or.inr (by omega)⟩
  have hmid_nd : mid.support.Nodup := by
    dsimp only [mid]; rw [Walk.support_cons, Walk.support_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (cycSegWalk_isPath hc (cSucc k) i0).support_nodup⟩⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨hcyc.ne hxy, fun hm => ?_⟩
      obtain ⟨j, hj, hjp⟩ := hs2_sup _ hm
      have hp : pos i0 j = pos i0 x := congrArg (pos i0) (hcyc hj)
      rcases hjp with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
    · intro hm; obtain ⟨j, hj, hjp⟩ := hs2_sup _ hm
      have hp : pos i0 j = pos i0 y := congrArg (pos i0) (hcyc hj)
      rcases hjp with rfl | hge <;> [rw [pos_self] at hp; skip] <;> omega
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]; rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨(cycSegWalk_isPath hc a1 k).support_nodup, hmid_nd, ?_⟩
    intro z hz1 w hz2 hzw; subst hzw
    obtain ⟨j, rfl, hjlo, hjhi⟩ := hs1_sup z hz1
    dsimp only [mid] at hz2; rw [Walk.support_cons, Walk.support_cons] at hz2
    simp only [List.mem_cons] at hz2
    rcases hz2 with he | he | hs2m
    · have hp : pos i0 j = pos i0 x := congrArg (pos i0) (hcyc he); omega
    · have hp : pos i0 j = pos i0 y := congrArg (pos i0) (hcyc he); omega
    · obtain ⟨j2, hj2, hjp2⟩ := hs2_sup _ hs2m
      have heq : j2 = j := hcyc hj2; subst heq
      rcases hjp2 with rfl | hge <;> [rw [pos_self] at hjlo; skip] <;> omega
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_def]; change ([cyc i0, h, cyc a1] : List V).Nodup
    have hne_ia : i0 ≠ a1 := fun he => by rw [he, pos_self] at hpos_a1; omega
    simp [Ne.symm (hdisj h hhH i0), hdisj h hhH a1, hcyc.ne hne_ia]
  have hP_not_H : ∀ z ∈ P.support, z ∉ H := by
    intro z hz hzH
    dsimp only [P] at hz; rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hz
    rcases List.mem_append.mp hz with hs1m | hmidm
    · obtain ⟨j, rfl, _, _⟩ := hs1_sup z hs1m; exact hdisj _ hzH j rfl
    · dsimp only [mid] at hmidm; rw [Walk.support_cons, Walk.support_cons] at hmidm
      simp only [List.mem_cons] at hmidm
      rcases hmidm with rfl | rfl | hs2m
      · exact hdisj _ hzH x rfl
      · exact hdisj _ hzH y rfl
      · obtain ⟨j, rfl, _⟩ := hs2_sup z hs2m; exact hdisj _ hzH j rfl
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

/-- **Two-edge swap kill (`u0 ~ k ⇒ ¬ (w0 ~ cSucc k)`, ALL `r ≥ 3`, ALL `L ≥ 6`, ZERO `hsingle`) (Module #244).** -/
theorem cone_seg0_not_u0_k_and_w0_cSucc_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hpos_a1 : pos i0 a1 = 3)
    (hk_lo : 3 ≤ pos i0 k)
    (hk_hi : pos i0 k + 1 < L)
    (hu0k : G.Adj (cyc (cSucc i0)) (cyc k)) :
    ¬ G.Adj (cyc (cPred a1)) (cyc (cSucc k)) := fun hw0ck => by
  have hne : cSucc i0 ≠ cPred a1 := fun he => by
    have hp := congrArg (pos i0) he
    have h1 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hmax.1.1 i0
    have hne_ia : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have h2 : pos i0 (cPred a1) = 2 := by
      have := pos_cPred_of_ne (base := i0) (a := a1) hne_ia
      change pos i0 (cPred a1) = 2; omega
    omega
  exact swap_kill_core hmax hdisj hhH h0h ha1h hpos_a1 hk_lo hk_hi
    (Or.inl rfl) (Or.inr rfl) hne hu0k.symm hw0ck

/-- **Two-edge swap kill (`w0 ~ k ⇒ ¬ (u0 ~ cSucc k)`, ALL `r ≥ 3`, ALL `L ≥ 6`, ZERO `hsingle`) (Module #244).** -/
theorem cone_seg0_not_w0_k_and_u0_cSucc_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hpos_a1 : pos i0 a1 = 3)
    (hk_lo : 3 ≤ pos i0 k)
    (hk_hi : pos i0 k + 1 < L)
    (hw0k : G.Adj (cyc (cPred a1)) (cyc k)) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cSucc k)) := fun hu0ck => by
  have hne : cPred a1 ≠ cSucc i0 := fun he => by
    have hp := congrArg (pos i0) he
    have h1 : pos i0 (cSucc i0) = 1 := pos_cSucc_self hmax.1.1 i0
    have hne_ia : i0 ≠ a1 := fun h => by rw [← h, pos_self] at hpos_a1; omega
    have h2 : pos i0 (cPred a1) = 2 := by
      have := pos_cPred_of_ne (base := i0) (a := a1) hne_ia
      change pos i0 (cPred a1) = 2; omega
    omega
  exact swap_kill_core hmax hdisj hhH h0h ha1h hpos_a1 hk_lo hk_hi
    (Or.inr rfl) (Or.inl rfl) hne hw0k.symm hu0ck

/-- **Two-edge swap kill (`u0 ~ k ⇒ ¬ (w0 ~ cPred k)`, ALL `r ≥ 3`, ALL `L ≥ 6`, ZERO `hsingle`) (Module #244).** -/
theorem cone_seg0_not_u0_k_and_w0_cPred_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hpos_a1 : pos i0 a1 = 3)
    (hk_lo : 4 ≤ pos i0 k)
    (hu0k : G.Adj (cyc (cSucc i0)) (cyc k)) :
    ¬ G.Adj (cyc (cPred a1)) (cyc (cPred k)) := fun hw0pk => by
  have hk_ne_i0 : i0 ≠ k := fun he => by rw [← he, pos_self] at hk_lo; omega
  have hp_pk : pos i0 (cPred k) = pos i0 k - 1 := pos_cPred_of_ne (base := i0) (a := k) hk_ne_i0
  have hp_k_lt : pos i0 k < L := fdist_lt i0 k
  exact cone_seg0_not_w0_k_and_u0_cSucc_k hmax hdisj hhH h0h ha1h hpos_a1
    (k := cPred k) (by omega) (by omega) hw0pk (by simpa [cSucc_cPred] using hu0k)

/-- **Two-edge swap kill (`w0 ~ k ⇒ ¬ (u0 ~ cPred k)`, ALL `r ≥ 3`, ALL `L ≥ 6`, ZERO `hsingle`) (Module #244).** -/
theorem cone_seg0_not_w0_k_and_u0_cPred_k {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i0 a1 k : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (ha1h : G.Adj (cyc a1) h)
    (hpos_a1 : pos i0 a1 = 3)
    (hk_lo : 4 ≤ pos i0 k)
    (hw0k : G.Adj (cyc (cPred a1)) (cyc k)) :
    ¬ G.Adj (cyc (cSucc i0)) (cyc (cPred k)) := fun hu0pk => by
  have hk_ne_i0 : i0 ≠ k := fun he => by rw [← he, pos_self] at hk_lo; omega
  have hp_pk : pos i0 (cPred k) = pos i0 k - 1 := pos_cPred_of_ne (base := i0) (a := k) hk_ne_i0
  have hp_k_lt : pos i0 k < L := fdist_lt i0 k
  exact cone_seg0_not_u0_k_and_w0_cSucc_k hmax hdisj hhH h0h ha1h hpos_a1
    (k := cPred k) (by omega) (by omega) hu0pk (by simpa [cSucc_cPred] using hw0k)

end ProofGen.Conjecture199.BJLemmaVConeSeg0Swap
