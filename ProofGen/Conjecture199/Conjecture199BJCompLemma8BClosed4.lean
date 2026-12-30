import ProofGen.Conjecture199.Conjecture199BJCompLemma7AShort
import ProofGen.Conjecture199.Conjecture199BJCompLemma8Closed

/-!
# WOWII Conjecture 199 — Unconditional `lemma8B` for `fdist a b = 4`, `fdist i jn ≤ 3` (Module #208)

Discharges **BOTH** `hno_att_a_adj` AND `hno_att_a_arc` in Module #152
(`lemma8B_closed_false`) **unconditionally** when `fdist a b = 4`,
`fdist i jn ≤ 3`, and `pos a b ≤ pos a i` (given `harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l))`):

1. **`lemma7_a_pos2_no_arc`**:
   For `pos a s = 2`, `pos a b ≤ pos a i`, `cSucc y0 = cPred jn`, and edge-form
   `hB0, hB1, harc6`, **NO `Arc G cyc H (cyc s) (cyc a)` exists** — ALL 6
   disjointness hypotheses of `lemma7_a_adj_cycle_kill_arc` (#205) are proved
   **automatically** from `B.interior`!
2. **`lemma8B_closed_false_fdist4_short`**:
   **Unconditional** `lemma8B_closed_false` for `fdist a b = 4`, `fdist i jn ≤ 3`,
   `pos a b ≤ pos a i` — ZERO `hno_att_a_adj` / `hno_att_a_arc` hypotheses!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma8BClosed4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma5
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma7A
open ProofGen.Conjecture199.BJCompLemma7ABGen
open ProofGen.Conjecture199.BJCompLemma7AShort
open ProofGen.Conjecture199.BJCompLemma8Closed
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma arc_mem_support_Cmem_eq {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v z : V}
    (B : Arc G cyc H u v) (hz : z ∈ B.p.support) (hzC : Cmem cyc z) :
    z = u ∨ z = v := by
  by_contra h; push Not at h
  exact (B.interior z hz h.1 h.2).1 hzC

/-- **Zero-disjointness-hypothesis `Arc` kill for `pos a s = 2` (Module #208):**
When `hB0, hB1, harc6` are single edges, ALL 6 disjointness hypotheses of
`lemma7_a_adj_cycle_kill_arc` (#205) hold automatically! -/
theorem lemma7_a_pos2_no_arc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ z ∈ H, ∀ k : Fin L, z ≠ cyc k)
    {a b i jn l s y0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos a b ≤ pos a i)
    (hia : i ≠ a) (hja : jn ≠ a) (hla : l ≠ a)
    (hpos_il : pos a i < pos a l)
    (hs2 : pos a s = 2)
    (hfdist4 : 4 ≤ fdist a b)
    (hy0_eq : cSucc y0 = cPred jn)
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l)))
    (B : Arc G cyc H (cyc s) (cyc a)) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hge_b : 4 ≤ pos a b := hfdist4
  have hp_u1 : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hp_w1 : pos a (cPred b) = pos a b - 1 := pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hge_ijn : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
  have hsum_ijn : pos a i + fdist i jn < L := by
    by_contra hge; push Not at hge
    have hle : fdist i jn ≤ fdist i a := hnexti.min hnext.att_a (Ne.symm hia)
    have hia_sum : pos a i + fdist i a = L := fdist_add_fdist_eq (Ne.symm hia)
    have heq : fdist i jn = fdist i a := by omega
    have hjna : jn = a := by
      have h1 : (ProofGen.Conjecture199.next^[fdist i jn]) i = jn := next_iter_fdist i jn
      have h2 : (ProofGen.Conjecture199.next^[fdist i a]) i = a := next_iter_fdist i a
      rw [heq] at h1; exact h1.symm.trans h2
    exact hja hjna
  have hpos_jn : pos a jn = pos a i + fdist i jn := by
    have hiter : (ProofGen.Conjecture199.next^[pos a i + fdist i jn]) a = jn := by
      rw [Nat.add_comm (pos a i) (fdist i jn), Function.iterate_add_apply]
      change (ProofGen.Conjecture199.next^[fdist i jn]) ((ProofGen.Conjecture199.next^[fdist a i]) a) = jn
      rw [next_iter_fdist a i, next_iter_fdist i jn]
    exact ((next_iter_eq_iff (i := a) hsum_ijn (fdist_lt a jn)).mp
      (hiter.trans (next_iter_fdist a jn).symm)).symm
  have hp_wi : pos a (cPred jn) = pos a jn - 1 := pos_cPred_of_ne (base := a) (a := jn) hja.symm
  have hp_y0 : pos a y0 = pos a jn - 2 := by
    have hne : cSucc y0 ≠ a := by
      rw [hy0_eq]; intro h; have := congrArg (pos a) h; rw [pos_self, hp_wi] at this; omega
    have := pos_cSucc_of_ne (base := a) (a := y0) hne
    rw [hy0_eq, hp_wi] at this; change pos a y0 = pos a jn - 2; omega
  have hp_jn_le_l : pos a jn ≤ pos a l := by
    have hle : fdist i jn ≤ fdist i l := hnexti.min hl_att (fun h => by rw [h] at hpos_il; omega)
    have hfd_eq : fdist i l = pos a l - pos a i := fdist_eq_sub_of_pos_le a i l (by omega)
    omega
  have hp_ul : pos a (cSucc l) = 0 ∨ pos a l + 1 = pos a (cSucc l) := by
    by_cases hcl : cSucc l = a
    · exact Or.inl (by rw [hcl, pos_self])
    · exact Or.inr (pos_cSucc_of_ne hcl).symm
  exact lemma7_a_adj_cycle_kill_arc hmax hconn hdisj hnext hnexti hl_att hbi hia hja hla
    hpos_il hs2 hfdist4 hy0_eq
    (Arc.of_adj hB0) (Arc.of_adj hB1) (Arc.of_adj harc6) B
    (fun z hz1 hz0 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hz1 hz0
      rw [hz1] at hz0
      have hp : pos a y0 = pos a (cPred b) := congrArg (pos a) (hcyc hz0); omega)
    (fun z hz1 hzB => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hz1 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hzB ⟨cSucc a, rfl⟩ with he | he
        · have hp : pos a (cSucc a) = pos a s := congrArg (pos a) (hcyc he); omega
        · have hp : pos a (cSucc a) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · rcases arc_mem_support_Cmem_eq B hzB ⟨y0, rfl⟩ with he | he
        · have hp : pos a y0 = pos a s := congrArg (pos a) (hcyc he); omega
        · have hp : pos a y0 = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega)
    (fun z hz1 hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz1 hz6
      rcases hz1 with rfl | rfl <;> rcases hz6 with he | he
      · have hp : pos a (cSucc a) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
      · have hp : pos a y0 = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a y0 = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega)
    (fun z hz0 hzB => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz0
      rcases hz0 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hzB ⟨cSucc a, rfl⟩ with he | he
        · have hp : pos a (cSucc a) = pos a s := congrArg (pos a) (hcyc he); omega
        · have hp : pos a (cSucc a) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · rcases arc_mem_support_Cmem_eq B hzB ⟨cPred b, rfl⟩ with he | he
        · have hp : pos a (cPred b) = pos a s := congrArg (pos a) (hcyc he); omega
        · have hp : pos a (cPred b) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega)
    (fun z hz0 hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz0 hz6
      rcases hz0 with rfl | rfl <;> rcases hz6 with he | he
      · have hp : pos a (cSucc a) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cSucc a) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
      · have hp : pos a (cPred b) = pos a (cPred jn) := congrArg (pos a) (hcyc he); omega
      · have hp : pos a (cPred b) = pos a (cSucc l) := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega)
    (fun z hzB hz6 => by
      simp only [Arc.of_adj, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz6
      rcases hz6 with rfl | rfl
      · rcases arc_mem_support_Cmem_eq B hzB ⟨cPred jn, rfl⟩ with he | he
        · have hp : pos a (cPred jn) = pos a s := congrArg (pos a) (hcyc he); omega
        · have hp : pos a (cPred jn) = pos a a := congrArg (pos a) (hcyc he); rw [pos_self] at hp; omega
      · rcases arc_mem_support_Cmem_eq B hzB ⟨cSucc l, rfl⟩ with he | he
        · have hp : pos a (cSucc l) = pos a s := congrArg (pos a) (hcyc he); rcases hp_ul with h0 | h1 <;> omega
        · exact ⟨he, hcyc he⟩)

/-- **UNCONDITIONAL `lemma8B_closed_false` for `fdist a b = 4`, `fdist i jn ≤ 3` (Module #208):**
Zero `hno_att_a_adj` and zero `hno_att_a_arc` hypotheses! -/
theorem lemma8B_closed_false_fdist4_short {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {r : ℕ}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    (hr : (AttSet G cyc H).card = r)
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hHne : H.Nonempty)
    {a b i jn l y0 z0 : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (hnexti : IsNextAtt G cyc H i jn)
    (hl_att : AttIdx G cyc H l)
    (hbi : pos a b ≤ pos a i)
    (hia : i ≠ a) (hjb : jn ≠ b) (hja : jn ≠ a)
    (hpos_il : pos a i < pos a l)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hB0 : G.Adj (cyc (cSucc a)) (cyc (cPred b)))
    (hB1 : G.Adj (cyc (cSucc a)) (cyc y0))
    (hB2 : G.Adj (cyc (cPred b)) (cyc z0))
    (harc6 : G.Adj (cyc (cPred jn)) (cyc (cSucc l)))
    (hy0 : OnOpen i jn y0) (hz0 : OnOpen i jn z0)
    (hfab4 : fdist a b = 4)
    (hfij : fdist i jn ≤ 3) :
    False := by
  have hL : 3 ≤ L := hmax.1.1
  have hno_arc : ∀ (s : Fin L), InInner a b s →
      ∀ B : Arc G cyc H (cyc s) (cyc a), False := by
    intro s hs B
    have hs2 : pos a s = 2 := by
      have h1 := hs.2.1; have h2 := hs.2.2
      change 2 ≤ pos a s at h1; change pos a s + 2 ≤ fdist a b at h2; omega
    have hx : InLeftOpenSeg a b s := ⟨by omega, by change pos a s < fdist a b; omega⟩
    by_cases hy0w : y0 = cPred jn
    · exact lemma7_a_of_y0_eq_w hmax hconn hdisj hnext hnexti hia halpha
        (Arc.of_adj hB0) (Arc.of_adj hB1) hy0w B hx rfl
    by_cases hla : l = a
    · exact lemma7_a_of_lemma6_arc hmax hconn hdisj hnext hnexti hia halpha
        (Arc.of_adj hB0) (Arc.of_adj (hla ▸ harc6)) B hx rfl
    have hge_ij : 2 ≤ fdist i jn := hnexti.fdist_ge_two hmax hconn hdisj
    have hpred_eq : pos i (cPred jn) = fdist i jn - 1 := pos_cPred_of_ne (base := i) hnexti.ne
    have hfi_y0_ne : pos i y0 ≠ pos i (cPred jn) := fun he => hy0w (pos_injective i he)
    have h1 : 1 ≤ pos i y0 := hy0.1
    have h2 : pos i y0 < fdist i jn := hy0.2
    have hfij3 : fdist i jn = 3 := by omega
    have hy0_1 : pos i y0 = 1 := by omega
    have hy0_eq : cSucc y0 = cPred jn := pos_injective i (by
      have hne : cSucc y0 ≠ i := fun he => by
        have : y0 = cPred i := by rw [← cPred_cSucc y0, he]
        have hp := congrArg (pos i) this
        rw [BJCompLemma5.pos_cPred_self hL i] at hp
        have := fdist_lt i jn; omega
      rw [pos_cSucc_of_ne (base := i) (a := y0) hne]; omega)
    exact lemma7_a_pos2_no_arc hmax hconn hdisj hnext hnexti hl_att hbi hia hja hla hpos_il
      hs2 (by omega) hy0_eq hB0 hB1 harc6 B
  exact lemma8B_closed_false hmax hconn hdisj hHno hG hκ hr hcard_ne_one hHne
    hnext hnexti hia hjb hja halpha hB0 hB1 hB2 hy0 hz0 (by omega)
    (fun s hs hadj => hno_arc s hs (Arc.of_adj hadj))
    hno_arc

end ProofGen.Conjecture199.BJCompLemma8BClosed4
