import ProofGen.Conjecture199.Conjecture199BJCompLemma5
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompSegments

/-!
# WOWII Conjecture 199 - Bigalke-Jung Lemma 7, successor half (Module #75)

One half of Bigalke-Jung (1979) Lemma 7 (p. 202): under `AlphaLe G (|AttSet| + 1)`,
given an arc `B0` from `u_1 = cyc (cSucc a)` to `w_1 = cyc (cPred b)` and an arc
`B1` from `u_1` to a vertex `y0` of the open segment `L_i = C(v_i, v_{i+1})`
(`i ≠ 1`), there is no arc from `C(u_1, w_1]` to `v_{i+1} = cyc jn`.

Proof (following the paper): if `y0 = w_i`, Lemma 5(8) applied to `B1` gives the
conclusion directly.  Otherwise Lemma 6 applied to `B1` yields an arc from
`w_i` to some `u_l` on `C[u_{i+1}, u_1]`; if `l = 1` this arc is itself an
instance of Lemma 5(8)'s hypothesis, and if `l ≠ 1` then Lemma 5(7) (whose
position hypothesis `pos a i < pos a l` is extracted from Lemma 6's distance
bound) forbids the arc.  The degenerate case `jn = a` forces `l = a` by the
same distance bound.

The companion half (no arc to `v_1`) is not jn this module.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma7Succ

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 7, successor half**: no arc from `C(u_1, w_1]` to
`v_{i+1}`. -/
theorem lemma7_succ {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i jn x y0 : Fin L} {t : V}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn) (hia : i ≠ a)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    (B1 : Arc G cyc H (cyc (cSucc a)) (cyc y0))
    (hy0 : OnOpen i jn y0)
    (B : Arc G cyc H (cyc x) t)
    (hx : InLeftOpenSeg a b x) (ht : t = cyc jn) : False := by
  classical
  subst ht
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  -- Case `y0 = w_i`: Lemma 5(8) with `B1` as the second arc.
  by_cases hy0w : y0 = cPred jn
  · have Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)) := by
      rw [← hy0w]
      exact B1
    exact lemma5_8 hmax hconn hdisj hnext hnexti hia halpha B0 Bj B hx (Or.inl rfl)
  -- Lemma 6 applied to `B1`.
  obtain ⟨_, l, hl_att, hl_fdist, ⟨arc6⟩⟩ :=
    lemma6 hmax hconn hdisj hnext hnexti hia hy0 B1 halpha
  -- Case `l = a`: the Lemma 6 arc triggers Lemma 5(8).
  by_cases hla : l = a
  · have Bj : Arc G cyc H (cyc (cSucc a)) (cyc (cPred jn)) := by
      rw [← hla]
      exact arc6.symm
    exact lemma5_8 hmax hconn hdisj hnext hnexti hia halpha B0 Bj B hx (Or.inl rfl)
  -- Case `jn = a`: the distance bound forces `l = a`, contradiction.
  by_cases hin_eq : jn = a
  · have h0 : fdist (cSucc jn) (cSucc l) = 0 := by
      rw [hin_eq]
      have h := hl_fdist
      rw [hin_eq, show fdist (cSucc a) (cSucc a) = 0 from
        fdist_eq_zero_iff.mpr rfl] at h
      omega
    rw [hin_eq] at h0
    exact hla (cSucc_injective (fdist_eq_zero_iff.mp h0).symm)
  -- Main case: establish `pos a i < pos a l` and apply Lemma 5(7).
  have hge2 : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hle1 : fdist i jn ≤ fdist i a := hnexti.min hnext.att_a (Ne.symm hia)
  have hLa : fdist a i + fdist i a = L := fdist_add_fdist_eq (Ne.symm hia)
  have hS_lt : fdist a i + fdist i jn < L := by
    by_contra hge
    push_neg at hge
    have hSeq : fdist a i + fdist i jn = L := by omega
    have hiter : (ProofGen.Conjecture199.next^[fdist a i + fdist i jn]) a = jn := by
      rw [Nat.add_comm (fdist a i) (fdist i jn), Function.iterate_add_apply,
        next_iter_fdist a i, next_iter_fdist i jn]
    rw [hSeq] at hiter
    have hval : ((ProofGen.Conjecture199.next^[L]) a).val = a.val := by
      rw [next_iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have hin_a : jn = a := by
      apply Fin.ext
      have h1 : jn.val = ((ProofGen.Conjecture199.next^[L]) a).val := by
        rw [hiter]
      rw [h1, hval]
    exact hin_eq hin_a
  have hS_eq : fdist a i + fdist i jn = fdist a jn := by
    have hiter : (ProofGen.Conjecture199.next^[fdist a i + fdist i jn]) a = jn := by
      rw [Nat.add_comm (fdist a i) (fdist i jn), Function.iterate_add_apply,
        next_iter_fdist a i, next_iter_fdist i jn]
    have h3 : (ProofGen.Conjecture199.next^[fdist a i + fdist i jn]) a =
        (ProofGen.Conjecture199.next^[fdist a jn]) a := by
      rw [hiter, next_iter_fdist]
    exact (next_iter_eq_iff hS_lt (fdist_lt a jn)).mp h3
  have hpos_in : pos a i < pos a jn := by
    show fdist a i < fdist a jn
    have hpos : 0 < fdist i jn := fdist_pos_of_ne hnexti.ne
    omega
  have hpos_b_le_i : pos a b ≤ pos a i := by
    have h := hnext.min hnexti.att_a hia
    simpa [pos] using h
  have hd2 : 2 ≤ pos a b := by
    have h := hnext.fdist_ge_two hmax hconn hdisj
    simpa [pos] using h
  have hcin_ne_a : cSucc jn ≠ a := by
    intro hEq
    have hin_eq2 : jn = cPred a := by
      have h := congrArg cPred hEq
      simpa [cPred_cSucc] using h
    obtain ⟨nxt, hnext_in⟩ := exists_isNextAtt hnexti.att_b
      ⟨a, hnext.att_a, Ne.symm hin_eq⟩
    have hle := hnext_in.min hnext.att_a (Ne.symm hin_eq)
    have hge2' := hnext_in.fdist_ge_two hmax hconn hdisj
    have h1 : fdist jn a = 1 := by
      have hne : a ≠ cPred a := by
        intro hEq
        have h := congrArg cSucc hEq
        rw [cSucc_cPred] at h
        exact cSucc_ne_self hL a h
      have hsum := fdist_add_fdist_eq (i := a) (j := cPred a) hne
      have hback : fdist a (cPred a) = L - 1 := by
        have h := fdist_cSucc_self hL (cPred a)
        rwa [cSucc_cPred] at h
      rw [hin_eq2]
      omega
    omega
  have hji : pos a i < pos a l := by
    by_contra hle
    push_neg at hle
    have hle' : fdist a l ≤ fdist a i := hle
    have hcl_ne_a : cSucc l ≠ a := by
      intro hEq
      have hl_eq : l = cPred a := by
        have h := congrArg cPred hEq
        simpa [cPred_cSucc] using h
      have hp_l' : fdist a l = L - 1 := by
        have h : pos a l = L - 1 := by
          rw [hl_eq]
          exact pos_cPred_self hL a
        exact h
      have h2le : 2 ≤ fdist i jn := hge2
      have hlt : fdist a jn < L := fdist_lt a jn
      omega
    have e1 : fdist a (cSucc l) = fdist a l + 1 :=
      pos_cSucc_of_ne (base := a) (a := l) hcl_ne_a
    have e2 : fdist a (cSucc jn) = fdist a jn + 1 :=
      pos_cSucc_of_ne (base := a) (a := jn) hcin_ne_a
    have e3 : fdist a (cSucc a) = 1 := pos_cSucc_self hL a
    have e4 : fdist a l ≠ 0 := fun h0 =>
      hla (pos_injective a (show pos a l = pos a a by rw [pos_self]; exact h0))
    have hlt1 : pos a (cSucc l) < pos a (cSucc jn) := by
      show fdist a (cSucc l) < fdist a (cSucc jn)
      omega
    have hlt2 : pos a (cSucc a) < pos a (cSucc jn) := by
      show fdist a (cSucc a) < fdist a (cSucc jn)
      omega
    have hfd1 : fdist (cSucc jn) (cSucc l) =
        L - fdist a (cSucc jn) + fdist a (cSucc l) :=
      fdist_eq_wrap_of_pos_gt a (cSucc jn) (cSucc l) hlt1
    have hfd2 : fdist (cSucc jn) (cSucc a) =
        L - fdist a (cSucc jn) + fdist a (cSucc a) :=
      fdist_eq_wrap_of_pos_gt a (cSucc jn) (cSucc a) hlt2
    have hlt_cin : fdist a (cSucc jn) < L := fdist_lt a (cSucc jn)
    have hlt_cl : fdist a (cSucc l) < L := fdist_lt a (cSucc l)
    omega
  exact lemma5_7 hmax hconn hdisj hnext hnexti hnexti.att_a hl_att hia hji
    halpha B0 arc6.symm B hx.toClosed (Or.inl rfl)

end ProofGen.Conjecture199.BJCompLemma7Succ
