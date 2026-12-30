import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBothIso

/-!
# WOWII Conjecture 199 — All-`r`, All-`L` Adjacent-Segment Pair Obstruction (Module #130)

In **ANY** longest cycle `cyc : Fin L → V` with a universal vertex `cyc i0`
(adjacent to `h ∈ H` and every `cyc i`, `i ≠ i0`), let segment 0 be
`(i0, u0, w0, a)` with `pos i0 a = 3` (`a ∈ AttSet`).

Then `u0 ~ a` and `w0 ~ cSucc a` **cannot both hold**:
the cycle `i0 → h → a → u0 → w0 → cSucc a → (cycSegWalk to cPred i0) → i0`
has exact length **`L + 1 > L`**, contradicting `IsLongestCycle G L cyc`!

Works for **ALL `L ≥ 6`**, **ALL `r ≥ 2`**, and **arbitrary off-cycle components**
(no `hsingle`, no `NotInK`, no `α` bound!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConePairObs

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **All-`r`, all-`L` adjacent-segment pair obstruction (Module #130):**
If `cyc i0` is universal to `h ∈ H` and `cyc`, and `a ∈ AttSet` sits at
`pos i0 a = 3`, then `u0 ~ a` and `w0 ~ cSucc a` cannot both hold. -/
theorem cone_not_both_u0_a1_and_w0_u1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hL6 : 6 ≤ L)
    {i0 a : Fin L} {h : V}
    (hhH : h ∈ H)
    (h0h : G.Adj (cyc i0) h)
    (hah : G.Adj (cyc a) h)
    (hpos_a : pos i0 a = 3)
    (hu0_a : G.Adj (cyc (cSucc i0)) (cyc a))
    (hw0_u1 : G.Adj (cyc (cSucc (cSucc i0))) (cyc (cSucc a))) :
    False := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  let u0 : Fin L := cSucc i0
  let w0 : Fin L := cSucc u0
  let u1 : Fin L := cSucc a
  have hpos_u0 : pos i0 u0 = 1 := pos_cSucc_self hL i0
  have hpred_pos : pos i0 (cPred i0) = L - 1 := by
    have hne_pred : cPred i0 ≠ i0 := by
      intro h'; have := congrArg cSucc h'; rw [cSucc_cPred] at this
      exact cSucc_ne_self hL i0 this.symm
    have hgt : pos i0 (cPred i0) > pos i0 i0 := by
      rw [pos_self]; by_contra h0
      exact hne_pred (pos_injective i0 (by rw [pos_self]; omega))
    have h1 : fdist (cPred i0) i0 = 1 := by
      have := pos_cSucc_self hL (cPred i0); rwa [cSucc_cPred] at this
    have hw := fdist_eq_wrap_of_pos_gt i0 (cPred i0) i0 hgt
    rw [pos_self] at hw; omega
  have hpos_w0 : pos i0 w0 = 2 := by
    have hne : cSucc u0 ≠ i0 := by
      intro he; have := congrArg (pos i0) (by rw [← cPred_cSucc u0, he] : u0 = cPred i0); omega
    rw [pos_cSucc_of_ne (base := i0) hne, hpos_u0]
  have hpos_u1 : pos i0 u1 = 4 := by
    have hne : cSucc a ≠ i0 := by
      intro he; have := congrArg (pos i0) (by rw [← cPred_cSucc a, he] : a = cPred i0); omega
    rw [pos_cSucc_of_ne (base := i0) hne, hpos_a]
  -- Path `P : cyc i0 → cyc u1` of length 5: `i0 - h - a - u0 - w0 - u1`.
  let P : G.Walk (cyc i0) (cyc u1) :=
    Walk.cons h0h (Walk.cons hah.symm (Walk.cons hu0_a.symm
      (Walk.cons (hmax.1.2.2 u0) (Walk.cons hw0_u1 Walk.nil))))
  -- Path `Q : cyc u1 → cyc i0` of length `L - 4`: `cycSegWalk hmax.1 u1 i0`.
  let Q : G.Walk (cyc u1) (cyc i0) := cycSegWalk hmax.1 u1 i0
  have hP_len : P.length = 5 := rfl
  have hQ_len : Q.length = L - 4 := by
    rw [cycSegWalk_length]
    have hgt : pos i0 i0 < pos i0 u1 := by rw [pos_self]; omega
    have hw := fdist_eq_wrap_of_pos_gt i0 u1 i0 hgt
    rw [pos_self] at hw; omega
  have hd : ∀ x y : Fin L, pos i0 x ≠ pos i0 y → cyc x ≠ cyc y :=
    fun x y hne he => hne (congrArg (pos i0) (hcyc he))
  have hP_sup : P.support = [cyc i0, h, cyc a, cyc u0, cyc w0, cyc u1] := rfl
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_sup]
    refine List.nodup_cons.mpr ⟨by simp [(hdisj h hhH i0).symm,
      hd i0 a (by rw [pos_self]; omega), hd i0 u0 (by rw [pos_self]; omega),
      hd i0 w0 (by rw [pos_self]; omega), hd i0 u1 (by rw [pos_self]; omega)], ?_⟩
    refine List.nodup_cons.mpr ⟨by simp [hdisj h hhH a, hdisj h hhH u0,
      hdisj h hhH w0, hdisj h hhH u1], ?_⟩
    refine List.nodup_cons.mpr ⟨by simp [hd a u0 (by omega), hd a w0 (by omega), hd a u1 (by omega)], ?_⟩
    refine List.nodup_cons.mpr ⟨by simp [hd u0 w0 (by omega), hd u0 u1 (by omega)], ?_⟩
    refine List.nodup_cons.mpr ⟨by simp [hd w0 u1 (by omega)], List.nodup_singleton _⟩
  have hQ_path : Q.IsPath := cycSegWalk_isPath hmax.1 u1 i0
  have hpos_iter : ∀ (s : ℕ), 4 + s < L → pos i0 (next^[s] u1) = 4 + s := by
    intro s; induction s with
    | zero => intro _; simp [hpos_u1]
    | succ s ih =>
      intro hlt; rw [Function.iterate_succ_apply']
      have hprev := ih (by omega)
      have hne : next (next^[s] u1) ≠ i0 := by
        intro he
        have : next^[s] u1 = cPred i0 := by
          have := congrArg cPred he; rwa [← cSucc_eq_next, cPred_cSucc] at this
        have := congrArg (pos i0) this; omega
      rw [(cSucc_eq_next _).symm, pos_cSucc_of_ne (base := i0) hne, hprev]; omega
  have hdisj_PQ : P.support.tail.Disjoint Q.reverse.support.dropLast := by
    intro z hzP hzQ
    have hzQ' : z ∈ Q.support := by simpa using List.mem_of_mem_dropLast hzQ
    have hne_u1 : z ≠ cyc u1 := by
      intro he; subst he
      have hnd := hQ_path.support_nodup
      have hhead_cons : ∀ {u v : V} (w : G.Walk u v), w.length ≠ 0 →
          w.support = u :: w.support.tail := by
        intro u v w hw; cases w with | nil => exact absurd rfl hw | cons _ _ => rfl
      have hz_in : cyc u1 ∈ Q.support.tail := by
        have h1 : Q.reverse.support = Q.support.reverse := Walk.support_reverse _
        have h2 : Q.reverse.support.dropLast = Q.support.tail.reverse := by
          rw [h1, List.dropLast_reverse]
        rw [h2, List.mem_reverse] at hzQ; exact hzQ
      rw [hhead_cons Q (by rw [hQ_len]; omega), List.nodup_cons] at hnd
      exact hnd.1 hz_in
    rw [cycSegWalk_support] at hzQ'
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_map.mp hzQ'
    have hfd : fdist u1 i0 = L - 4 := by
      have hw := fdist_eq_wrap_of_pos_gt i0 u1 i0 (by rw [pos_self]; omega)
      rw [pos_self] at hw; omega
    have hs_le : s ≤ L - 4 := by have := List.mem_range.mp hs_lt; omega
    by_cases htop : s = L - 4
    · subst htop
      have hEq : next^[L - 4] u1 = i0 := by rw [← hfd, next_iter_fdist]
      rw [hP_sup, List.tail_cons] at hzP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
      rcases hzP with he | he | he | he | he
      · exact hdisj h hhH _ (hEq ▸ he.symm)
      · exact hd i0 a (by rw [pos_self]; omega) (hEq ▸ he)
      · exact hd i0 u0 (by rw [pos_self]; omega) (hEq ▸ he)
      · exact hd i0 w0 (by rw [pos_self]; omega) (hEq ▸ he)
      · exact hne_u1 (by rw [hEq] at he ⊢; exact he)
    · have hpk := hpos_iter s (by omega)
      rw [hP_sup, List.tail_cons] at hzP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
      rcases hzP with he | he | he | he | he
      · exact hdisj h hhH _ he.symm
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); omega
      · have := congrArg (pos i0) (hcyc he); omega
      · exact hne_u1 he
  have hQrev_len : Q.reverse.length = L - 4 := by rw [Walk.length_reverse, hQ_len]
  exact false_of_two_paths hmax hP_path hQ_path.reverse hdisj_PQ
    (by omega) (by omega) (by omega)

end ProofGen.Conjecture199.BJLemmaVConePairObs