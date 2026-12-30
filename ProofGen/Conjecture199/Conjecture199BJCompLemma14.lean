import ProofGen.Conjecture199.Conjecture199BJCompExc
import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJCompLemma4
import ProofGen.Conjecture199.Conjecture199BJCompLemma6
import ProofGen.Conjecture199.Conjecture199BJCompCycleKit
import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 14

Component-level, arc-faithful formalization of Bigalke–Jung (1979) Lemma 14:

Under a longest cycle `cyc`, a connected off-cycle component `H`, the
independence bound `AlphaLe G (|AttSet| + 1)`, a nonempty attachment set with
`|AttSet| ≠ 1`, there is a vertex of `U ∪ W` which is not an exceptional vertex.

Complete formal proof with standard foundational dependencies only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.emptyLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma14

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompLemma3
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompLemma4_6
open ProofGen.Conjecture199.BJCompIndep
open ProofGen.Conjecture199.BJCompCycleKit
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Small helper lemmas -/

/-- Helper: distinct indices have positive position. -/
lemma pos_lt_pos_of_ne {L : ℕ} {a t : Fin L} (h : a ≠ t) : 0 < pos a t := by
  simpa [pos] using fdist_pos_of_ne h

/-- The predecessor attachment of a given attachment is unique. -/
lemma isNextAtt_left_unique {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a a' b : Fin L} (h : IsNextAtt G cyc H a b) (h' : IsNextAtt G cyc H a' b) :
    a = a' := by
  by_contra hne
  have hle : fdist a b ≤ fdist a a' := h.min h'.att_a (Ne.symm hne)
  have hlt : fdist a b < fdist a a' := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ha' : a' = (next^[fdist a b]) a := by
      calc a' = (next^[fdist a a']) a := (next_iter_fdist a a').symm
        _ = (next^[fdist a b]) a := by rw [heq]
    have hb : b = (next^[fdist a b]) a := (next_iter_fdist a b).symm
    exact h'.ne (ha'.trans hb.symm)
  have hpos_gt : pos a a' > pos a b := by simpa [pos] using hlt
  have hpos_a'_a : pos a a < pos a a' := by
    rw [pos_self]
    exact pos_lt_pos_of_ne hne
  have hfd1 : fdist a' b = L - pos a a' + pos a b :=
    fdist_eq_wrap_of_pos_gt a a' b hpos_gt
  have hfd2 : fdist a' a = L - pos a a' := by
    have h' := fdist_eq_wrap_of_pos_gt a a' a hpos_a'_a
    rw [pos_self, Nat.add_zero] at h'
    exact h'
  have hle' : fdist a' b ≤ fdist a' a := h'.min h.att_a hne
  have hposb : 0 < pos a b := h.fdist_pos
  rw [hfd1, hfd2] at hle'
  omega

/-- Two distinct elements of `U` are not adjacent. -/
lemma not_adj_of_mem_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {u v : V} (hu : u ∈ USucc G cyc H) (hv : v ∈ USucc G cyc H) :
    ¬ G.Adj u v := by
  intro hadj
  by_cases huv : u = v
  · subst v
    exact G.irrefl hadj
  · exact comp_U_indep hmax hconn hdisj hu hv huv hadj

/-- Two distinct elements of `W` are not adjacent. -/
lemma not_adj_of_mem_WPred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {u v : V} (hu : u ∈ WPred G cyc H) (hv : v ∈ WPred G cyc H) :
    ¬ G.Adj u v := by
  intro hadj
  by_cases huv : u = v
  · subst v
    exact G.irrefl hadj
  · exact comp_W_indep hmax hconn hdisj hu hv huv hadj

/-- An element of `U ∩ W` is never an exceptional vertex. -/
lemma not_isExcVertex_of_mem_intersection {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {x : V} (hxU : x ∈ USucc G cyc H) (hxW : x ∈ WPred G cyc H) :
    ¬ IsExcVertex G cyc H x := by
  rintro ⟨a, b, i, j, hex, hcase⟩
  have hpath := hex
  obtain ⟨hnexta, hnexti, hne, hadj⟩ := hpath
  have hbW : cyc (cPred b) ∈ WPred G cyc H :=
    mem_WPred.mpr ⟨b, hnexta.att_b, rfl⟩
  have hiU : cyc (cSucc i) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨i, hnexti.att_a, rfl⟩
  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact not_adj_of_mem_WPred hmax hconn hdisj hxW hbW hadj.symm
  · exact not_adj_of_mem_USucc hmax hconn hdisj hxU hiU hadj

/-- Consecutive attachments cannot be at cyclic distance `2` when `U` and `W`
are disjoint: otherwise the middle vertex would lie in `U ∩ W`. -/
lemma IsNextAtt.fdist_ge_three_of_disjoint {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hnext : IsNextAtt G cyc H a b)
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False) :
    3 ≤ fdist a b := by
  have hge2 : 2 ≤ fdist a b := hnext.fdist_ge_two hmax hconn hdisj
  by_contra hlt
  have hd2 : fdist a b = 2 := by omega
  have hL : 3 ≤ L := hmax.1.1
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hpred_pos : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hsucc_pos : pos a (cSucc a) = 1 := pos_cSucc_self hL a
  have hpos_eq : pos a (cPred b) = pos a (cSucc a) := by
    rw [hpred_pos, hsucc_pos]
    change fdist a b - 1 = 1
    omega
  have hidx : cPred b = cSucc a := pos_injective a hpos_eq
  have hmemU : cyc (cSucc a) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨a, hnext.att_a, rfl⟩
  have hmemW : cyc (cSucc a) ∈ WPred G cyc H := by
    apply mem_WPred.mpr
    refine ⟨b, hnext.att_b, ?_⟩
    rw [hidx]
  exact hUW _ hmemU hmemW

/-- Membership in a wrapping forward cycle segment, in terms of positions. -/
lemma mem_cycSegWalk_support_pos_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hc : IsCycleEmb G L cyc) {base u v t : Fin L}
    (huv : pos base v < pos base u) :
    cyc t ∈ (cycSegWalk hc u v).support ↔
      pos base u ≤ pos base t ∨ pos base t ≤ pos base v := by
  rw [mem_cycSegWalk_iff hc]
  have hduv : fdist u v = L - pos base u + pos base v :=
    fdist_eq_wrap_of_pos_gt base u v huv
  rw [hduv]
  by_cases hle : pos base u ≤ pos base t
  · constructor
    · intro _; exact Or.inl hle
    · intro _
      have hdt : fdist u t = pos base t - pos base u :=
        fdist_eq_sub_of_pos_le base u t hle
      have hpt : pos base t < L := pos_lt base t
      omega
  · have hlt : pos base t < pos base u := by omega
    constructor
    · intro hle'
      right
      have hdt : fdist u t = L - pos base u + pos base t :=
        fdist_eq_wrap_of_pos_gt base u t hlt
      omega
    · intro hor
      rcases hor with h | h
      · omega
      · have hdt : fdist u t = L - pos base u + pos base t :=
          fdist_eq_wrap_of_pos_gt base u t hlt
        omega

/-! ## Exceptional paths, corners, and reversal -/

/-- `w_b` is a `W`-corner of the exceptional path: it is joined to `p_i`. -/
def IsWCorner (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (b i : Fin L) : Prop :=
  G.Adj (cyc (cPred b)) (cyc (cSucc (cSucc i)))

/-- `u_i` is a `U`-corner of the exceptional path: it is joined to `q_b`. -/
def IsUCorner (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (b i : Fin L) : Prop :=
  G.Adj (cyc (cSucc i)) (cyc (cPred (cPred b)))

/-- A genuine exceptional path: `IsExcPath` together with at least one corner. -/
def IsGenuineExcPath (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V)
    (a b i j : Fin L) : Prop :=
  IsExcPath G cyc H a b i j ∧
    (IsUCorner G cyc b i ∨ IsWCorner G cyc b i)

/-- Length of the subpath `C[w_b, u_i]` in edges. -/
def excLen {L : ℕ} (b i : Fin L) : ℕ :=
  fdist (cPred b) (cSucc i)

lemma IsGenuineExcPath.isExcPath {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b i j : Fin L}
    (h : IsGenuineExcPath G cyc H a b i j) :
    IsExcPath G cyc H a b i j := h.1

lemma IsExcVertex.exists_genuine {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} (hx : IsExcVertex G cyc H x) :
    ∃ a b i j : Fin L,
      IsGenuineExcPath G cyc H a b i j ∧
        ((x = cyc (cSucc i) ∧ IsUCorner G cyc b i) ∨
         (x = cyc (cPred b) ∧ IsWCorner G cyc b i)) := by
  obtain ⟨a, b, i, j, hpath, hcase⟩ := hx
  refine ⟨a, b, i, j, ⟨hpath, ?_⟩, ?_⟩
  · rcases hcase with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rcases hcase with ⟨hx, h⟩ | ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

lemma IsGenuineExcPath.isExcVertex_of_UCorner {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b i j : Fin L}
    (hg : IsGenuineExcPath G cyc H a b i j) (hc : IsUCorner G cyc b i) :
    IsExcVertex G cyc H (cyc (cSucc i)) :=
  ⟨a, b, i, j, hg.1, Or.inl ⟨rfl, hc⟩⟩

lemma IsGenuineExcPath.isExcVertex_of_WCorner {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b i j : Fin L}
    (hg : IsGenuineExcPath G cyc H a b i j) (hc : IsWCorner G cyc b i) :
    IsExcVertex G cyc H (cyc (cPred b)) :=
  ⟨a, b, i, j, hg.1, Or.inr ⟨rfl, hc⟩⟩

lemma IsExcPath.ne_b_of_ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b i j : Fin L}
    (h : IsExcPath G cyc H a b i j) : j ≠ b := by
  intro hjb
  have h1 : IsNextAtt G cyc H a b := h.1
  have h2 : IsNextAtt G cyc H i b := by
    have hi := h.2.1
    rwa [hjb] at hi
  have hai : a = i := isNextAtt_left_unique h1 h2
  exact h.2.2.1 hai

/-- A `W`-corner's `p_i` cannot belong to `W`. -/
lemma not_mem_WPred_pSucc_of_WCorner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b i j : Fin L} (hpath : IsExcPath G cyc H a b i j)
    (hc : IsWCorner G cyc b i) :
    cyc (cSucc (cSucc i)) ∉ WPred G cyc H := by
  intro hmem
  have hwb : cyc (cPred b) ∈ WPred G cyc H :=
    mem_WPred.mpr ⟨b, hpath.1.att_b, rfl⟩
  exact not_adj_of_mem_WPred hmax hconn hdisj hwb hmem hc

/-! ## Reversing the cycle -/

lemma revIdx_cPred {L : ℕ} (k : Fin L) : revIdx (cPred k) = cSucc (revIdx k) := by
  have h := revIdx_cSucc (revIdx k)
  rw [revIdx_involutive] at h
  have h' := congrArg revIdx h
  simpa only [revIdx_involutive] using h'.symm

lemma isExcPath_revIdx {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b i j : Fin L} (h : IsExcPath G cyc H a b i j) :
    IsExcPath G (fun k => cyc (revIdx k)) H
      (revIdx j) (revIdx i) (revIdx b) (revIdx a) := by
  refine ⟨isNextAtt_revIdx h.2.1, isNextAtt_revIdx h.1, ?_, ?_⟩
  · intro heq
    exact IsExcPath.ne_b_of_ne h (revIdx_injective heq)
  · change G.Adj
      (cyc (revIdx (cPred (revIdx i))))
      (cyc (revIdx (cSucc (revIdx b))))
    have h1 : revIdx (cPred (revIdx i)) = cSucc i := by
      rw [revIdx_cPred, revIdx_involutive]
    have h2 : revIdx (cSucc (revIdx b)) = cPred b := by
      rw [revIdx_cSucc, revIdx_involutive]
    rw [h1, h2]
    exact h.2.2.2.symm

lemma isUCorner_revIdx_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {b i : Fin L} :
    IsUCorner G (fun k => cyc (revIdx k)) (revIdx i) (revIdx b) ↔
      IsWCorner G cyc b i := by
  unfold IsUCorner IsWCorner
  constructor <;> intro h
  · change G.Adj (cyc (revIdx (cSucc (revIdx b))))
      (cyc (revIdx (cPred (cPred (revIdx i))))) at h
    have h1 : revIdx (cSucc (revIdx b)) = cPred b := by
      rw [revIdx_cSucc, revIdx_involutive]
    have h2 : revIdx (cPred (cPred (revIdx i))) = cSucc (cSucc i) := by
      rw [revIdx_cPred, revIdx_cPred, revIdx_involutive]
    rwa [h1, h2] at h
  · change G.Adj (cyc (revIdx (cSucc (revIdx b))))
      (cyc (revIdx (cPred (cPred (revIdx i)))))
    have h1 : revIdx (cSucc (revIdx b)) = cPred b := by
      rw [revIdx_cSucc, revIdx_involutive]
    have h2 : revIdx (cPred (cPred (revIdx i))) = cSucc (cSucc i) := by
      rw [revIdx_cPred, revIdx_cPred, revIdx_involutive]
    rw [h1, h2]
    exact h

lemma isWCorner_revIdx_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {b i : Fin L} :
    IsWCorner G (fun k => cyc (revIdx k)) (revIdx i) (revIdx b) ↔
      IsUCorner G cyc b i := by
  unfold IsWCorner IsUCorner
  constructor <;> intro h
  · change G.Adj (cyc (revIdx (cPred (revIdx i))))
      (cyc (revIdx (cSucc (cSucc (revIdx b))))) at h
    have h1 : revIdx (cPred (revIdx i)) = cSucc i := by
      rw [revIdx_cPred, revIdx_involutive]
    have h2 : revIdx (cSucc (cSucc (revIdx b))) = cPred (cPred b) := by
      rw [revIdx_cSucc, revIdx_cSucc, revIdx_involutive]
    rwa [h1, h2] at h
  · change G.Adj (cyc (revIdx (cPred (revIdx i))))
      (cyc (revIdx (cSucc (cSucc (revIdx b)))))
    have h1 : revIdx (cPred (revIdx i)) = cSucc i := by
      rw [revIdx_cPred, revIdx_involutive]
    have h2 : revIdx (cSucc (cSucc (revIdx b))) = cPred (cPred b) := by
      rw [revIdx_cSucc, revIdx_cSucc, revIdx_involutive]
    rw [h1, h2]
    exact h

lemma isGenuineExcPath_revIdx {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b i j : Fin L}
    (h : IsGenuineExcPath G cyc H a b i j) :
    IsGenuineExcPath G (fun k => cyc (revIdx k)) H
      (revIdx j) (revIdx i) (revIdx b) (revIdx a) := by
  refine ⟨isExcPath_revIdx h.1, ?_⟩
  rcases h.2 with hu | hw
  · exact Or.inr (isWCorner_revIdx_iff.mpr hu)
  · exact Or.inl (isUCorner_revIdx_iff.mpr hw)

lemma excLen_revIdx {L : ℕ} (b i : Fin L) :
    excLen (revIdx i) (revIdx b) = excLen b i := by
  unfold excLen
  rw [← revIdx_cSucc i, ← revIdx_cPred b, fdist_revIdx]

lemma isExcVertex_revIdx_forward {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} (hx : IsExcVertex G cyc H x) :
    IsExcVertex G (fun k => cyc (revIdx k)) H x := by
  obtain ⟨a, b, i, j, hpath, hcase⟩ := hx
  have hpathR : IsExcPath G (fun k => cyc (revIdx k)) H
      (revIdx j) (revIdx i) (revIdx b) (revIdx a) :=
    isExcPath_revIdx hpath
  refine ⟨revIdx j, revIdx i, revIdx b, revIdx a, hpathR, ?_⟩
  rcases hcase with ⟨hxeq, hcorner⟩ | ⟨hxeq, hcorner⟩
  · -- original `U`-corner becomes reversed `W`-corner
    refine Or.inr ⟨?_, ?_⟩
    · change x = cyc (revIdx (cPred (revIdx i)))
      have h1 : revIdx (cPred (revIdx i)) = cSucc i := by
        rw [revIdx_cPred, revIdx_involutive]
      rw [h1]
      exact hxeq
    · change G.Adj (cyc (revIdx (cPred (revIdx i))))
        (cyc (revIdx (cSucc (cSucc (revIdx b)))))
      have h1 : revIdx (cPred (revIdx i)) = cSucc i := by
        rw [revIdx_cPred, revIdx_involutive]
      have h2 : revIdx (cSucc (cSucc (revIdx b))) = cPred (cPred b) := by
        rw [revIdx_cSucc, revIdx_cSucc, revIdx_involutive]
      rw [h1, h2]
      exact hcorner
  · -- original `W`-corner becomes reversed `U`-corner
    refine Or.inl ⟨?_, ?_⟩
    · change x = cyc (revIdx (cSucc (revIdx b)))
      have h1 : revIdx (cSucc (revIdx b)) = cPred b := by
        rw [revIdx_cSucc, revIdx_involutive]
      rw [h1]
      exact hxeq
    · change G.Adj (cyc (revIdx (cSucc (revIdx b))))
        (cyc (revIdx (cPred (cPred (revIdx i)))))
      have h1 : revIdx (cSucc (revIdx b)) = cPred b := by
        rw [revIdx_cSucc, revIdx_involutive]
      have h2 : revIdx (cPred (cPred (revIdx i))) = cSucc (cSucc i) := by
        rw [revIdx_cPred, revIdx_cPred, revIdx_involutive]
      rw [h1, h2]
      exact hcorner

lemma isExcVertex_revIdx_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {x : V} :
    IsExcVertex G (fun k => cyc (revIdx k)) H x ↔ IsExcVertex G cyc H x := by
  constructor
  · intro h
    have h' := isExcVertex_revIdx_forward h
    simpa only [revIdx_involutive] using h'
  · exact isExcVertex_revIdx_forward

/-! ## Minimal exceptional paths and two corners -/

lemma fdist_lt_of_onOpen_cPred {L : ℕ} (hL : 3 ≤ L) {p w2 w : Fin L}
    (h : OnOpen p w2 w) (hw2 : w2 ≠ cPred p) :
    fdist w2 (cPred p) < fdist w (cPred p) := by
  have hpb : pos p w < pos p w2 := by
    simpa [pos] using h.2
  have hpc : pos p (cPred p) = L - 1 :=
    pos_eq_pred_of_cSucc_eq_base hL (cSucc_cPred p)
  have hw2_lt : pos p w2 < pos p (cPred p) := by
    rw [hpc]
    have hlt := pos_lt p w2
    have hne : pos p w2 ≠ L - 1 := by
      intro he
      apply hw2
      apply pos_injective p
      rw [hpc]
      exact he
    omega
  have hw_lt2 : pos p w < pos p w2 := hpb
  have hw_lt : pos p w < pos p (cPred p) := lt_trans hw_lt2 hw2_lt
  have hfd2 : fdist w2 (cPred p) = pos p (cPred p) - pos p w2 :=
    fdist_eq_sub_of_pos_le p w2 (cPred p) (le_of_lt hw2_lt)
  have hfdw : fdist w (cPred p) = pos p (cPred p) - pos p w :=
    fdist_eq_sub_of_pos_le p w (cPred p) (le_of_lt hw_lt)
  rw [hfd2, hfdw]
  omega

lemma minimal_path_corners {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False)
    {a b i j : Fin L} (hpath : IsExcPath G cyc H a b i j)
    (hW : IsWCorner G cyc b i)
    (hmin : ∀ a' b' i' j' : Fin L,
      IsGenuineExcPath G cyc H a' b' i' j' → excLen b i ≤ excLen b' i')
    {a2 b2 i2 j2 : Fin L} (hpath2 : IsExcPath G cyc H a2 b2 i2 j2)
    (hU2 : IsUCorner G cyc b2 i2) (hi2 : i2 = i) :
    b2 = b ∧ IsUCorner G cyc b i := by
  subst i2
  by_cases hb : b2 = b
  · subst b2
    exact ⟨rfl, hU2⟩
  exfalso
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu_mem : cyc (cSucc i) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨i, hpath.2.1.att_a, rfl⟩
  have hw_b_mem : cyc (cPred b) ∈ WPred G cyc H :=
    mem_WPred.mpr ⟨b, hpath.1.att_b, rfl⟩
  have hw2_mem : cyc (cPred b2) ∈ WPred G cyc H :=
    mem_WPred.mpr ⟨b2, hpath2.1.att_b, rfl⟩
  have hpi_notW : cyc (cSucc (cSucc i)) ∉ WPred G cyc H :=
    not_mem_WPred_pSucc_of_WCorner hmax hconn hdisj hpath hW
  have h_i1j1 : cPred b2 ≠ cSucc i := by
    intro heq
    have huW : cyc (cSucc i) ∈ WPred G cyc H := by
      have hEq : cyc (cPred b2) = cyc (cSucc i) := by rw [heq]
      rw [← hEq]
      exact hw2_mem
    exact hUW _ hu_mem huW
  have h_j1i2 : cPred b2 ≠ cSucc (cSucc i) := by
    intro heq
    apply hpi_notW
    have hEq : cyc (cPred b2) = cyc (cSucc (cSucc i)) := by rw [heq]
    rw [← hEq]
    exact hw2_mem
  have h_i1j2 : cPred b ≠ cSucc i := by
    intro heq
    have huW : cyc (cSucc i) ∈ WPred G cyc H := by
      have hEq : cyc (cPred b) = cyc (cSucc i) := by rw [heq]
      rw [← hEq]
      exact hw_b_mem
    exact hUW _ hu_mem huW
  have h_j2i2 : cPred b ≠ cSucc (cSucc i) := by
    intro heq
    apply hpi_notW
    have hEq : cyc (cPred b) = cyc (cSucc (cSucc i)) := by rw [heq]
    rw [← hEq]
    exact hw_b_mem
  have h_j12 : cPred b2 ≠ cPred b := by
    intro heq
    exact hb (cPred_injective' heq)
  have B1 : Arc G cyc H (cyc (cSucc i)) (cyc (cPred b2)) :=
    Arc.of_adj hpath2.2.2.2.symm
  have B2 : Arc G cyc H (cyc (cSucc (cSucc i))) (cyc (cPred b)) :=
    Arc.of_adj hW.symm
  have hOn : OnOpen (cSucc (cSucc i)) (cPred b2) (cPred b) :=
    lemma2_WW hmax hconn hdisj (i1 := cSucc i) (i2 := cSucc (cSucc i))
      (j1 := cPred b2) (j2 := cPred b) rfl
      ⟨b2, hpath2.1.att_b, rfl⟩ ⟨b, hpath.1.att_b, rfl⟩
      h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B1 B2
  have hw2_ne_predp : cPred b2 ≠ cPred (cSucc (cSucc i)) := by
    simpa [cPred_cSucc] using h_i1j1
  have hshort : excLen b2 i < excLen b i := by
    unfold excLen
    have hlt := fdist_lt_of_onOpen_cPred hmax.1.1 (p := cSucc (cSucc i))
      (w2 := cPred b2) (w := cPred b) hOn hw2_ne_predp
    simpa [cPred_cSucc] using hlt
  have hle := hmin a2 b2 i j2 ⟨hpath2, Or.inl hU2⟩
  omega

lemma minimal_path_UCorner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False)
    (hall : ∀ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H → IsExcVertex G cyc H x)
    {a b i j : Fin L} (hpath : IsExcPath G cyc H a b i j)
    (hW : IsWCorner G cyc b i)
    (hmin : ∀ a' b' i' j' : Fin L,
      IsGenuineExcPath G cyc H a' b' i' j' → excLen b i ≤ excLen b' i') :
    IsUCorner G cyc b i := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hu_mem : cyc (cSucc i) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨i, hpath.2.1.att_a, rfl⟩
  have hex : IsExcVertex G cyc H (cyc (cSucc i)) :=
    hall _ (Finset.mem_union_left _ hu_mem)
  obtain ⟨a2, b2, i2, j2, hpath2, hcase⟩ := hex
  rcases hcase with ⟨hxU, hU2⟩ | ⟨hxW, _hW2⟩
  · have hs : cSucc i = cSucc i2 := hcyc hxU
    have hi2 : i2 = i := (cSucc_injective hs).symm
    exact (minimal_path_corners hmax hconn hdisj hUW hpath hW hmin
      hpath2 hU2 hi2).2
  · exfalso
    have huW : cyc (cSucc i) ∈ WPred G cyc H := by
      rw [hxW]
      exact mem_WPred.mpr ⟨b2, hpath2.1.att_b, rfl⟩
    exact hUW _ hu_mem huW

/-! ## Cyclic-order helpers for the case split -/

lemma IsNextAtt.succ_onOpen_of_onOpen_ne_pred {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {a b t : Fin L}
    (hmax : IsLongestCycle G L cyc)
    (hnext : IsNextAtt G cyc H a b)
    (ht : OnOpen a b t) (htne : t ≠ cPred b) :
    OnOpen a b (cSucc t) := by
  have hL : 3 ≤ L := hmax.1.1
  have hd : fdist a b < L := fdist_lt a b
  have ht_pos : 0 < fdist a t := ht.1
  have ht_lt : fdist a t < fdist a b := ht.2
  have hwb : fdist a (cPred b) = fdist a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have ht_lt_pred : fdist a t < fdist a (cPred b) := by
    have hne_val : fdist a t ≠ fdist a (cPred b) := by
      intro he
      apply htne
      apply pos_injective a
      simpa [pos] using he
    omega
  have hts_ne_a : cSucc t ≠ a := by
    intro heq
    have hpred : t = cPred a := by
      have hc := congrArg cPred heq
      simpa [cPred_cSucc] using hc
    have hpos : fdist a t = L - 1 := by
      rw [hpred]
      exact pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := cPred a) (cSucc_cPred a)
    have hd' : fdist a b < L := hd
    omega
  have hsucc : fdist a (cSucc t) = fdist a t + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := a) (a := t) hts_ne_a
  exact ⟨by omega, by omega⟩

lemma pos_between_of_onOpen_rev {L : ℕ} {base t u w : Fin L}
    (htu : pos base t < pos base u) (h : OnOpen w t u) :
    pos base t < pos base w ∧ pos base w < pos base u := by
  have hwlt : pos base w < L := pos_lt base w
  have htlt : pos base t < L := pos_lt base t
  have hult : pos base u < L := pos_lt base u
  have hw_ne_t : w ≠ t := by
    intro hwt
    have h2 := h.2
    rw [hwt, fdist_eq_zero_iff.mpr rfl] at h2
    omega
  have hw_ne_u : w ≠ u := by
    intro hwu
    have h1 := h.1
    rw [hwu, fdist_eq_zero_iff.mpr rfl] at h1
    omega
  have hwt_pos : pos base t < pos base w := by
    by_contra hle
    have hle' : pos base w ≤ pos base t := le_of_not_gt hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have hfd_tu : fdist w u = pos base u - pos base w :=
        fdist_eq_sub_of_pos_le base w u (by omega)
      have hfd_tt : fdist w t = pos base t - pos base w :=
        fdist_eq_sub_of_pos_le base w t (le_of_lt hlt)
      have h2 := h.2
      rw [hfd_tu, hfd_tt] at h2
      omega
    · exact hw_ne_t (pos_injective base heq)
  have hwu_lt : pos base w < pos base u := by
    by_contra hge
    have hge' : pos base u ≤ pos base w := le_of_not_gt hge
    rcases lt_or_eq_of_le hge' with hlt | heq
    · have hfd_tu : fdist w u = L - pos base w + pos base u :=
        fdist_eq_wrap_of_pos_gt base w u hlt
      have hwt_gt : pos base t < pos base w := hwt_pos
      have hfd_tt : fdist w t = L - pos base w + pos base t :=
        fdist_eq_wrap_of_pos_gt base w t hwt_gt
      have h2 := h.2
      rw [hfd_tu, hfd_tt] at h2
      omega
    · exact hw_ne_u (pos_injective base heq).symm
  exact ⟨hwt_pos, hwu_lt⟩

lemma eq_b_or_succ_of_onOpen_self {L : ℕ} (hL : 3 ≤ L) {b w : Fin L}
    (h : OnOpen (cSucc (cSucc b)) w (cPred b)) :
    w = b ∨ w = cSucc b := by
  have hcs1 : pos b (cSucc b) = 1 := pos_cSucc_self hL b
  have hp_ne_b : cSucc (cSucc b) ≠ b := by
    intro heq
    have h1 : cSucc (cSucc b) = cSucc (cPred b) := by
      rw [cSucc_cPred]
      exact heq
    have h2 : cSucc b = cPred b := cSucc_injective h1
    have hpos1 : pos b (cSucc b) = 1 := hcs1
    have hpos2 : pos b (cPred b) = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hL (base := b) (a := cPred b) (cSucc_cPred b)
    have hpos_eq : pos b (cSucc b) = pos b (cPred b) := by rw [h2]
    omega
  have hp : pos b (cSucc (cSucc b)) = 2 := by
    have h' := pos_cSucc_of_ne (base := b) (a := cSucc b) hp_ne_b
    rw [h'] at *
    omega
  have hwb : pos b (cPred b) = L - 1 :=
    pos_eq_pred_of_cSucc_eq_base hL (base := b) (a := cPred b) (cSucc_cPred b)
  have hfd_pw : fdist (cSucc (cSucc b)) (cPred b) = L - 3 := by
    have hle : pos b (cSucc (cSucc b)) ≤ pos b (cPred b) := by omega
    have hsub := fdist_eq_sub_of_pos_le b (cSucc (cSucc b)) (cPred b) hle
    rw [hsub, hp, hwb]
    omega
  have hgt : L - 3 < fdist (cSucc (cSucc b)) w := by
    rw [← hfd_pw]
    exact h.2
  have hw_lt_two : pos b w < 2 := by
    by_contra hge
    have hge' : 2 ≤ pos b w := le_of_not_gt hge
    have hsub : fdist (cSucc (cSucc b)) w = pos b w - 2 := by
      have hle : pos b (cSucc (cSucc b)) ≤ pos b w := by omega
      have h := fdist_eq_sub_of_pos_le b (cSucc (cSucc b)) w hle
      rw [h, hp]
    have hwle : pos b w ≤ L - 1 := by have := pos_lt b w; omega
    omega
  have hw_ltL : pos b w < L := pos_lt b w
  have hcases : pos b w = 0 ∨ pos b w = 1 := by omega
  rcases hcases with h0 | h1
  · left
    apply pos_injective b
    rw [pos_self]
    exact h0
  · right
    apply pos_injective b
    rw [hcs1]
    exact h1

/-! ## The case `i = b` -/

lemma case_i_eq_b_false {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False)
    {a b j : Fin L} (hpath : IsExcPath G cyc H a b b j)
    (hW : IsWCorner G cyc b b) (hU : IsUCorner G cyc b b) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hnexta : IsNextAtt G cyc H a b := hpath.1
  have hnextb : IsNextAtt G cyc H b j := hpath.2.1
  have hbase : G.Adj (cyc (cPred b)) (cyc (cSucc b)) := hpath.2.2.2
  let ub : V := cyc (cSucc b)
  let wb : V := cyc (cPred b)
  let Wm : Finset V := (WPred G cyc H).erase wb
  have hu_a_mem : cyc (cSucc a) ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨a, hnexta.att_a, rfl⟩
  have hu_b_mem : ub ∈ USucc G cyc H :=
    mem_USucc.mpr ⟨b, hnexta.att_b, rfl⟩
  have hwb_mem : wb ∈ WPred G cyc H :=
    mem_WPred.mpr ⟨b, hnexta.att_b, rfl⟩
  have hWm_indep : G.IsIndepSet ((Wm : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    exact comp_W_indep hmax hconn hdisj
      (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne hadj
  -- The maximal vertex `t` in the segment `C[v_a,v_b]` not adjacent to `ub`.
  let S : Finset (Fin L) :=
    Finset.univ.filter (fun t : Fin L => OnOpen a b t ∧ ¬ G.Adj (cyc t) ub)
  have hSne : S.Nonempty := by
    refine ⟨cSucc a, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨IsNextAtt.succ_onOpen hmax hconn hdisj hnexta,
      not_adj_of_mem_USucc hmax hconn hdisj hu_a_mem hu_b_mem⟩
  obtain ⟨t, htS, htmax⟩ :=
    Finset.exists_max_image S (fun t : Fin L => fdist a t) hSne
  have htOn : OnOpen a b t := (Finset.mem_filter.mp htS).2.1
  have ht_notadj : ¬ G.Adj (cyc t) ub := (Finset.mem_filter.mp htS).2.2
  have ht_ne_pred : t ≠ cPred b := by
    intro heq
    apply ht_notadj
    change G.Adj (cyc t) (cyc (cSucc b))
    rw [heq]
    exact hbase
  have htsOn : OnOpen a b (cSucc t) :=
    IsNextAtt.succ_onOpen_of_onOpen_ne_pred hmax hnexta htOn ht_ne_pred
  have hts_ne_a : cSucc t ≠ a := by
    intro heq
    have hpred : t = cPred a := by
      have hc := congrArg cPred heq
      simpa [cPred_cSucc] using hc
    have hpos : fdist a t = L - 1 := by
      rw [hpred]
      exact pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := cPred a) (cSucc_cPred a)
    have := htOn.2
    have hdlt := fdist_lt a b
    omega
  have hts_adj : G.Adj (cyc (cSucc t)) ub := by
    by_contra hnot
    have hmem : cSucc t ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨htsOn, hnot⟩
    have hle : fdist a (cSucc t) ≤ fdist a t := htmax (cSucc t) hmem
    have hfd : fdist a (cSucc t) = fdist a t + 1 := by
      simpa [pos] using pos_cSucc_of_ne (base := a) (a := t) hts_ne_a
    omega
  have ht_notW : cyc t ∉ WPred G cyc H := by
    intro hmem
    exact ht_ne_pred ((mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnexta htOn).mp hmem)
  have ht_notatt : ¬ AttIdx G cyc H t := hnexta.not_att_of_onOpen htOn
  have hy_notH : cyc t ∉ H := fun hy => hdisj (cyc t) hy t rfl
  have hcsb_ne_a : cSucc b ≠ a := by
    intro heq
    exact false_of_att_consec hmax hconn hdisj hnexta.att_b (by rw [heq]; exact hnexta.att_a)
  have hub_pos : pos a (cSucc b) = pos a b + 1 :=
    pos_cSucc_of_ne (base := a) (a := b) hcsb_ne_a
  have ht_ne_csb : t ≠ cSucc b := by
    intro heq
    have hlt : fdist a t < fdist a b := htOn.2
    have hfd : fdist a (cSucc b) = fdist a b + 1 := by
      have h := hub_pos
      simpa [pos] using h
    rw [heq] at hlt
    omega
  have hy_ne_ub : cyc t ≠ ub := by
    intro heq
    apply ht_ne_csb
    exact hcyc heq
  obtain ⟨h, hhH, hh_adj⟩ := hnexta.att_a
  have hh_notW : h ∉ WPred G cyc H := by
    intro hmem
    obtain ⟨c, -, hceq⟩ := mem_WPred.mp hmem
    exact hdisj h hhH (cPred c) hceq.symm
  have hh_notWm : h ∉ Wm := fun hm => hh_notW (Finset.mem_of_mem_erase hm)
  have hno_h : ∀ w ∈ Wm, ¬ G.Adj h w :=
    fun w hw => H_no_adj_WPred hmax hconn hdisj hhH (Finset.mem_of_mem_erase hw)
  have hSh_indep : G.IsIndepSet ((insert h Wm : Finset V) : Set V) :=
    isIndepSet_insert_of_no_adj hWm_indep hno_h
  -- Non-adjacency of `ub` to `Wm`.
  have hub_no_Wm : ∀ w ∈ Wm, ¬ G.Adj ub w := by
    intro w hw hadj
    have hwne : w ≠ wb := (Finset.mem_erase.mp hw).1
    have hwW : w ∈ WPred G cyc H := (Finset.mem_erase.mp hw).2
    obtain ⟨c, hcatt, hweq⟩ := mem_WPred.mp hwW
    have h_i1j1 : cPred c ≠ cSucc b := by
      intro heq
      have hubW : ub ∈ WPred G cyc H := by
        have hw_eq_ub : w = ub := by
          rw [← hweq]
          change cyc (cPred c) = cyc (cSucc b)
          rw [heq]
        rw [← hw_eq_ub]
        exact hwW
      exact hUW ub hu_b_mem hubW
    have h_j1i2 : cPred c ≠ cSucc (cSucc b) := by
      intro heq
      apply not_mem_WPred_pSucc_of_WCorner hmax hconn hdisj hpath hW
      have hw_eq_p : w = cyc (cSucc (cSucc b)) := by
        rw [← hweq]
        rw [heq]
      rw [← hw_eq_p]
      exact hwW
    have h_i1j2 : cPred b ≠ cSucc b := by
      intro heq
      have hubW : ub ∈ WPred G cyc H := by
        have hwb_eq_ub : wb = ub := by
          change cyc (cPred b) = cyc (cSucc b)
          rw [heq]
        rw [← hwb_eq_ub]
        exact hwb_mem
      exact hUW ub hu_b_mem hubW
    have h_j2i2 : cPred b ≠ cSucc (cSucc b) := by
      intro heq
      apply not_mem_WPred_pSucc_of_WCorner hmax hconn hdisj hpath hW
      have hEq : wb = cyc (cSucc (cSucc b)) := by
        change cyc (cPred b) = cyc (cSucc (cSucc b))
        rw [heq]
      rw [← hEq]
      exact hwb_mem
    have h_j12 : cPred c ≠ cPred b := by
      intro heq
      apply hwne
      rw [← hweq]
      change cyc (cPred c) = cyc (cPred b)
      rw [heq]
    have B1 : Arc G cyc H (cyc (cSucc b)) (cyc (cPred c)) := by
      refine Arc.of_adj ?_
      rwa [hweq]
    have B2 : Arc G cyc H (cyc (cSucc (cSucc b))) (cyc (cPred b)) :=
      Arc.of_adj hW.symm
    have hOn : OnOpen (cSucc (cSucc b)) (cPred c) (cPred b) :=
      lemma2_WW hmax hconn hdisj (i1 := cSucc b) (i2 := cSucc (cSucc b))
        (j1 := cPred c) (j2 := cPred b) rfl
        ⟨c, hcatt, rfl⟩ ⟨b, hnexta.att_b, rfl⟩
        h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B1 B2
    have hcpred_cases : cPred c = b ∨ cPred c = cSucc b :=
      eq_b_or_succ_of_onOpen_self hL hOn
    rcases hcpred_cases with hcb | hcu
    · have hcsb : cSucc b = c := by
        rw [← hcb]
        exact cSucc_cPred c
      exact false_of_att_consec hmax hconn hdisj hnexta.att_b (by rwa [hcsb])
    · have hubW : ub ∈ WPred G cyc H := by
        have hw_eq_ub : w = ub := by
          rw [← hweq]
          change cyc (cPred c) = cyc (cSucc b)
          rw [hcu]
        rw [← hw_eq_ub]
        exact hwW
      exact hUW ub hu_b_mem hubW
  -- Non-adjacency of `cyc t` to `Wm`.
  have hy_no_Wm : ∀ w ∈ Wm, ¬ G.Adj (cyc t) w := by
    intro w hw hadj
    have hwne : w ≠ wb := (Finset.mem_erase.mp hw).1
    have hwW : w ∈ WPred G cyc H := (Finset.mem_erase.mp hw).2
    obtain ⟨c, hcatt, hweq⟩ := mem_WPred.mp hwW
    have h_i1j1 : cPred c ≠ t := by
      intro heq
      apply ht_notW
      have hwt : w = cyc t := by
        rw [← hweq]
        rw [heq]
      rw [← hwt]
      exact hwW
    have h_j1i2 : cPred c ≠ cSucc t := by
      intro heq
      have hEqW : w = cyc (cSucc t) := by
        rw [← hweq]
        rw [heq]
      have hts_memW : cyc (cSucc t) ∈ WPred G cyc H := by
        rw [← hEqW]
        exact hwW
      have hts_eq_pred : cSucc t = cPred b :=
        (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnexta htsOn).mp hts_memW
      apply hwne
      rw [← hweq]
      change cyc (cPred c) = cyc (cPred b)
      rw [heq, hts_eq_pred]
    have h_i1j2 : cSucc b ≠ t := fun he => ht_ne_csb he.symm
    have h_j2i2 : cSucc b ≠ cSucc t := by
      intro heq
      have hbt : b = t := cSucc_injective heq
      have := htOn.2
      rw [hbt] at this
      omega
    have h_j12 : cPred c ≠ cSucc b := by
      intro heq
      have hubW : ub ∈ WPred G cyc H := by
        have hw_eq_ub : w = ub := by
          rw [← hweq]
          change cyc (cPred c) = cyc (cSucc b)
          rw [heq]
        rw [← hw_eq_ub]
        exact hwW
      exact hUW ub hu_b_mem hubW
    have B1 : Arc G cyc H (cyc t) (cyc (cPred c)) := by
      refine Arc.of_adj ?_
      rwa [hweq]
    have B2 : Arc G cyc H (cyc (cSucc t)) (cyc (cSucc b)) := by
      refine Arc.of_adj ?_
      simpa [ub] using hts_adj
    have hOnWU : OnOpen (cPred c) t (cSucc b) :=
      lemma2_WU hmax hconn hdisj (i1 := t) (i2 := cSucc t)
        (j1 := cPred c) (j2 := cSucc b) rfl
        ⟨c, hcatt, rfl⟩ ⟨b, hnexta.att_b, rfl⟩
        h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B1 B2
    have htu_pos : pos a t < pos a (cSucc b) := by
      have h1 : fdist a t < fdist a b := htOn.2
      have h2 : pos a (cSucc b) = pos a b + 1 := hub_pos
      have h3 : pos a t = fdist a t := rfl
      have h4 : pos a b = fdist a b := rfl
      omega
    have hbetween := pos_between_of_onOpen_rev (base := a) (t := t)
      (u := cSucc b) (w := cPred c) htu_pos hOnWU
    have ht_pos : 0 < pos a t := by simpa [pos] using htOn.1
    have hcpos_pos : 0 < pos a (cPred c) := lt_trans ht_pos hbetween.1
    have hcpos_le : pos a (cPred c) ≤ pos a b := by
      have h2 : pos a (cSucc b) = pos a b + 1 := hub_pos
      omega
    have hcpos_ne : pos a (cPred c) ≠ pos a b := by
      intro heq
      have hcpred_eq_b : cPred c = b := pos_injective a heq
      have hcsb : cSucc b = c := by
        rw [← hcpred_eq_b]
        exact cSucc_cPred c
      have hcatt' : AttIdx G cyc H (cSucc b) := by rwa [hcsb]
      exact false_of_att_consec hmax hconn hdisj hnexta.att_b hcatt'
    have hOn_c : OnOpen a b (cPred c) := by
      refine ⟨hcpos_pos, ?_⟩
      simpa [pos] using lt_of_le_of_ne hcpos_le hcpos_ne
    have hcpred_eq : cPred c = cPred b :=
      (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnexta hOn_c).mp
        (mem_WPred.mpr ⟨c, hcatt, rfl⟩)
    apply hwne
    rw [← hweq]
    change cyc (cPred c) = cyc (cPred b)
    rw [hcpred_eq]
  -- Building the independent set `{ub, cyc t, h} ∪ (W \ {wb})`.
  have hy_notWm : cyc t ∉ Wm := fun hm =>
    ht_notW (Finset.mem_of_mem_erase hm)
  have hy_not_h : cyc t ≠ h := fun he => hy_notH (he ▸ hhH)
  have hub_ne_h : ub ≠ h := by
    intro heq
    exact hdisj h hhH (cSucc b) heq.symm
  have hub_notWm : ub ∉ Wm := by
    intro hm
    exact hUW ub hu_b_mem (Finset.mem_of_mem_erase hm)
  have hy_notSh : cyc t ∉ (insert h Wm : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hy_not_h, hy_notWm⟩
  have hub_notSh : ub ∉ (insert h Wm : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hub_ne_h, hub_notWm⟩
  have hno_y_sh : ∀ w ∈ (insert h Wm : Finset V), ¬ G.Adj (cyc t) w := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with hwh | hw
    · intro hadj
      rw [hwh] at hadj
      exact ht_notatt ⟨h, hhH, hadj⟩
    · exact hy_no_Wm w hw
  have hno_ub_sh : ∀ w ∈ (insert h Wm : Finset V), ¬ G.Adj ub w := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · intro hadj
      exact att_no_adj_succ hmax hconn hdisj hnexta.att_b hhH hadj.symm
    · exact hub_no_Wm w hw
  have hS2_indep : G.IsIndepSet
      ((insert ub (insert (cyc t) (insert h Wm)) : Finset V) : Set V) :=
    isIndepSet_insert_insert_of hSh_indep hy_notSh hub_notSh hy_ne_ub
      hno_y_sh hno_ub_sh ht_notadj
  have hub_not_in2 : ub ∉ (insert (cyc t) (insert h Wm) : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hy_ne_ub.symm, hub_ne_h, hub_notWm⟩
  have hcardWm : Wm.card = (AttSet G cyc H).card - 1 := by
    dsimp [Wm, wb]
    rw [Finset.card_erase_of_mem hwb_mem, card_WPred_eq_AttSet hcyc]
  have hcardS2 : (insert ub (insert (cyc t) (insert h Wm)) : Finset V).card =
      (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem hub_not_in2,
      Finset.card_insert_of_notMem hy_notSh,
      Finset.card_insert_of_notMem hh_notWm]
    have hApos : 0 < (AttSet G cyc H).card := by
      have haA : a ∈ AttSet G cyc H := mem_AttSet.mpr hnexta.att_a
      exact Finset.card_pos.mpr ⟨a, haA⟩
    omega
  have hle := halpha (insert ub (insert (cyc t) (insert h Wm))) hS2_indep
  omega

/-! ## Reversal of all hypotheses -/

lemma isLongestCycle_rev {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) :
    IsLongestCycle G L (fun k => cyc (revIdx k)) := by
  refine ⟨?_, hmax.2⟩
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  refine ⟨hL, hinj.comp revIdx_injective, fun k => ?_⟩
  change G.Adj (cyc (revIdx k)) (cyc (revIdx (cSucc k)))
  rw [revIdx_cSucc]
  simpa [cSucc_cPred] using (hadj (cPred (revIdx k))).symm

lemma mem_USucc_rev_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x : V} :
    x ∈ USucc G (fun k => cyc (revIdx k)) H ↔ x ∈ WPred G cyc H := by
  constructor
  · intro hx
    rw [mem_USucc] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : AttIdx G cyc H (revIdx i) := (attIdx_revIdx_iff i).mp hi
    exact mem_WPred.mpr ⟨revIdx i, hi', by
      rw [revIdx_cSucc]⟩
  · intro hx
    rw [mem_WPred] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_USucc]
    refine ⟨revIdx j, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx j)).mpr (by simpa [revIdx_involutive] using hj)
    · rw [revIdx_cSucc, revIdx_involutive]

lemma mem_WPred_rev_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {x : V} :
    x ∈ WPred G (fun k => cyc (revIdx k)) H ↔ x ∈ USucc G cyc H := by
  constructor
  · intro hx
    rw [mem_WPred] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : AttIdx G cyc H (revIdx i) := (attIdx_revIdx_iff i).mp hi
    exact mem_USucc.mpr ⟨revIdx i, hi', by
      rw [cSucc_revIdx]⟩
  · intro hx
    rw [mem_USucc] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_WPred]
    refine ⟨revIdx j, ?_, ?_⟩
    · exact (attIdx_revIdx_iff (revIdx j)).mpr (by simpa [revIdx_involutive] using hj)
    · rw [revIdx_cPred, revIdx_involutive]

/-! ## Second cyclic-order lemma -/

lemma next_next_pos_order {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b c i : Fin L}
    (hnexta : IsNextAtt G cyc H a b)
    (hnextc : IsNextAtt G cyc H b c)
    (hi : AttIdx G cyc H i)
    (hia : a ≠ i) (hib : i ≠ b) :
    c ≠ a ∧ pos a b < pos a c ∧ pos a c ≤ pos a i := by
  have hbi : b ≠ i := Ne.symm hib
  have hbi' := hbi
  have hbi_att := hnexta.att_b
  have hfb_le : fdist a b ≤ fdist a i := hnexta.min hi (Ne.symm hia)
  have hfb_lt : fdist a b < fdist a i := by
    refine lt_of_le_of_ne hfb_le ?_
    intro heq
    have hib_eq : i = b := by
      calc i = (next^[fdist a i]) a := (next_iter_fdist a i).symm
        _ = (next^[fdist a b]) a := by rw [heq]
        _ = b := next_iter_fdist a b
    exact hib hib_eq
  have hcba : c ≠ a := by
    intro hca
    have hnextc' : IsNextAtt G cyc H b a := by simpa [hca] using hnextc
    have hle : fdist b a ≤ fdist b i := hnextc'.min hi hib
    have hbi_sub : fdist b i = fdist a i - fdist a b := by
      have hle_pos : pos a b ≤ pos a i := le_of_lt hfb_lt
      have h := fdist_eq_sub_of_pos_le a b i hle_pos
      simpa [pos] using h
    have hsum : fdist a b + fdist b a = L :=
      fdist_add_fdist_eq hnexta.ne
    have hltL : fdist a i < L := fdist_lt a i
    omega
  have hfac_ge : fdist a b ≤ fdist a c := hnexta.min hnextc.att_b hcba
  have hfac_gt : fdist a b < fdist a c := by
    refine lt_of_le_of_ne hfac_ge ?_
    intro heq
    have hcb_eq : c = b := by
      calc c = (next^[fdist a c]) a := (next_iter_fdist a c).symm
        _ = (next^[fdist a b]) a := by rw [heq]
        _ = b := next_iter_fdist a b
    exact hnextc.ne hcb_eq.symm
  have hpos_bc : pos a b < pos a c := hfac_gt
  have hle_bc : fdist b c ≤ fdist b i := hnextc.min hi hib
  have hle_pos_bc : pos a b ≤ pos a c := le_of_lt hpos_bc
  have hle_pos_bi : pos a b ≤ pos a i := by simpa [pos] using le_of_lt hfb_lt
  have hfd_bc : fdist b c = pos a c - pos a b := by
    simpa [pos] using fdist_eq_sub_of_pos_le a b c hle_pos_bc
  have hfd_bi : fdist b i = pos a i - pos a b := by
    simpa [pos] using fdist_eq_sub_of_pos_le a b i hle_pos_bi
  refine ⟨hcba, hpos_bc, ?_⟩
  omega

/-! ## Local spanning-path contradiction and chain helpers -/

lemma false_of_spanning_path {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {s t : Fin L} (hs : AttIdx G cyc H s) (ht : AttIdx G cyc H t) (hst : s ≠ t)
    (P : G.Walk (cyc s) (cyc t)) (hP : P.IsPath)
    (hall : ∀ i : Fin L, cyc i ∈ P.support)
    (hnotH : ∀ z ∈ P.support, z ∉ H) : False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  obtain ⟨Q, z, hzQ, hzs, hzt, hzH⟩ := exists_HPath hcyc hconn hdisj hs ht hst
  have hQlen : 2 ≤ Q.p.length := HPath.length_ge_two Q hzQ hzs hzt
  have hPlen : L ≤ P.length + 1 := by
    have hsub : Finset.univ.image cyc ⊆ P.support.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset]
      exact hall i
    have himg : (Finset.univ.image cyc).card = L := by
      rw [Finset.card_image_of_injective _ hcyc]
      simp
    have hcard := Finset.card_le_card hsub
    rw [himg] at hcard
    have htof : P.support.toFinset.card = P.support.length :=
      List.toFinset_card_of_nodup hP.support_nodup
    have hlen := P.length_support
    omega
  let Qs : HPath G cyc H (cyc t) (cyc s) := Q.symm
  have hdisjTails : P.support.tail.Disjoint Qs.p.support.tail := by
    rw [List.disjoint_left]
    intro w hwP hwQ
    have hwS : w ∈ P.support := List.mem_of_mem_tail hwP
    by_cases hwC : Cmem cyc w
    · have hweq : w = cyc s := Qs.Cmem_of_mem_tail hdisj hwQ hwC
      exact start_not_mem_tail hP (hweq ▸ hwP)
    · have hwH : w ∈ H := Qs.mem_H_of_mem_tail hwQ hwC
      exact (hnotH w hwS) hwH
  have hQslen : Qs.p.length = Q.p.length := by
    dsimp only [Qs, HPath.symm]
    rw [Walk.length_reverse]
  have hPgt : 1 < P.length := by omega
  have hQgt : 1 < Qs.p.length := by omega
  have hlong : L < P.length + Qs.p.length := by omega
  exact false_of_two_paths' hmax hP Qs.isPath hdisjTails hPgt hQgt hlong

lemma adj_toWalk_tail_mem {G : SimpleGraph V} {x y : V} (h : G.Adj x y) (z : V) :
    z ∈ h.toWalk.support.tail ↔ z = y := by
  simp [SimpleGraph.Adj.toWalk, Walk.support_cons, Walk.support_nil]

lemma pos_k_of_mem_succArc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b c i j k : Fin L}
    (hnexta : IsNextAtt G cyc H a b)
    (hnextc : IsNextAtt G cyc H b c)
    (hnexti : IsNextAtt G cyc H i j)
    (hk : AttIdx G cyc H k)
    (hia : a ≠ i) (hib : i ≠ b)
    (hinArc : fdist (cSucc j) (cSucc k) ≤ fdist (cSucc j) (cSucc a)) :
    c ≠ a ∧ pos a b < pos a c ∧ pos a c ≤ pos a i ∧
      (k = a ∨ (pos a i + 2 ≤ pos a k ∧ pos a k ≤ L - 2)) := by
  have hiatt : AttIdx G cyc H i := hnexti.att_a
  have hjatt : AttIdx G cyc H j := hnexti.att_b
  obtain ⟨hcba, hpos_bc, hpos_ci⟩ :=
    next_next_pos_order hnexta hnextc hiatt hia hib
  have ha_att : AttIdx G cyc H a := hnexta.att_a
  have huk_pos : pos a (cSucc k) = pos a k + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hk).1
  have huk_le : pos a (cSucc k) ≤ L - 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hk).2
  have hpk_le : pos a k ≤ L - 2 := by omega
  refine ⟨hcba, hpos_bc, hpos_ci, ?_⟩
  by_cases hka : k = a
  · exact Or.inl hka
  right
  have hpk_pos : 0 < pos a k := by
    apply pos_lt_pos_of_ne
    intro hEq
    exact hka hEq.symm
  have hPi_lt_Pk : pos a i < pos a k := by
    by_contra hnot
    have hle_ki : pos a k ≤ pos a i := by omega
    have hua_pos : pos a (cSucc a) = 1 := by
      have h := (pos_cSucc_att hmax hconn hdisj ha_att ha_att).1
      rw [pos_self] at h
      exact h
    have hja : j ≠ a := by
      intro hja
      have huj_pos : pos a (cSucc j) = 1 := by
        rw [hja]
        exact hua_pos
      have harc : fdist (cSucc j) (cSucc a) = 0 := by
        rw [hja]
        exact fdist_eq_zero_iff.mpr rfl
      have hle0 : fdist (cSucc j) (cSucc k) = 0 := by omega
      have hEqidx : cSucc j = cSucc k := fdist_eq_zero_iff.mp hle0
      have hjk : j = k := cSucc_injective hEqidx
      exact hka (hjk.symm.trans hja)
    have hPi_lt_Pj : pos a i < pos a j := by
      have hia' : a ≠ i := hia
      have hle_ij : fdist i j ≤ fdist i a := hnexti.min ha_att hia
      by_contra hnot2
      have hle_ji : pos a j ≤ pos a i := by omega
      have hPj_ne0 : pos a j ≠ 0 := by
        intro h0
        apply hja
        apply pos_injective a
        rw [h0, pos_self]
      have hPj_pos : 0 < pos a j := Nat.pos_of_ne_zero hPj_ne0
      have hfd_ij : fdist i j = L - pos a i + pos a j := by
        have hgt : pos a j < pos a i := by
          rcases lt_or_eq_of_le hle_ji with hlt | heq
          · exact hlt
          · exact absurd (pos_injective a heq) (fun hji => hnexti.ne hji.symm)
        exact fdist_eq_wrap_of_pos_gt a i j hgt
      have hfd_ia : fdist i a = L - pos a i := by
        have hgt : pos a a < pos a i := by
          rw [pos_self]
          have hpi_pos : 0 < pos a i := by
            apply pos_lt_pos_of_ne
            intro hEq
            exact hia hEq
          exact hpi_pos
        have h' := fdist_eq_wrap_of_pos_gt a i a hgt
        rw [pos_self, Nat.add_zero] at h'
        exact h'
      rw [hfd_ij, hfd_ia] at hle_ij
      omega
    have hstart_pos : pos a (cSucc j) = pos a j + 1 :=
      (pos_cSucc_att hmax hconn hdisj ha_att hjatt).1
    have hend_pos : pos a (cSucc a) = 1 := by
      have h := (pos_cSucc_att hmax hconn hdisj ha_att ha_att).1
      rw [pos_self] at h
      exact h
    have hstart_gt1 : 1 < pos a (cSucc j) := by
      rw [hstart_pos]
      have hpi_pos : 0 < pos a i := by
        apply pos_lt_pos_of_ne
        intro hEq
        exact hia hEq
      omega
    have huk_lt_start : pos a (cSucc k) < pos a (cSucc j) := by
      rw [huk_pos, hstart_pos]
      omega
    have hfd_arc : fdist (cSucc j) (cSucc a) =
        L - pos a (cSucc j) + pos a (cSucc a) :=
      fdist_eq_wrap_of_pos_gt a (cSucc j) (cSucc a) (by rw [hend_pos]; exact hstart_gt1)
    have hfd_arc_k : fdist (cSucc j) (cSucc k) =
        L - pos a (cSucc j) + pos a (cSucc k) :=
      fdist_eq_wrap_of_pos_gt a (cSucc j) (cSucc k) huk_lt_start
    rw [hfd_arc_k, hfd_arc, hend_pos, huk_pos] at hinArc
    have hpk0 : pos a k = 0 := by omega
    apply hka
    apply pos_injective a
    rw [hpk0, pos_self]
  have hik_ne : i ≠ k := by
    intro hik
    rw [hik] at hPi_lt_Pk
    omega
  have hfd_ik_ge : 2 ≤ fdist i k :=
    (att_fdist_bounds hmax hconn hdisj hiatt hk hik_ne).1
  have hsub : fdist i k = pos a k - pos a i := by
    have hle : pos a i ≤ pos a k := le_of_lt hPi_lt_Pk
    simpa [pos] using fdist_eq_sub_of_pos_le a i k hle
  exact ⟨by omega, hpk_le⟩

lemma chain7_pairTail {G : SimpleGraph V} {a b c d e f g h : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g) (w7 : G.Walk g h)
    (h12 : w1.support.tail.Disjoint w2.support.tail)
    (h13 : w1.support.tail.Disjoint w3.support.tail)
    (h14 : w1.support.tail.Disjoint w4.support.tail)
    (h15 : w1.support.tail.Disjoint w5.support.tail)
    (h16 : w1.support.tail.Disjoint w6.support.tail)
    (h17 : w1.support.tail.Disjoint w7.support.tail)
    (h23 : w2.support.tail.Disjoint w3.support.tail)
    (h24 : w2.support.tail.Disjoint w4.support.tail)
    (h25 : w2.support.tail.Disjoint w5.support.tail)
    (h26 : w2.support.tail.Disjoint w6.support.tail)
    (h27 : w2.support.tail.Disjoint w7.support.tail)
    (h34 : w3.support.tail.Disjoint w4.support.tail)
    (h35 : w3.support.tail.Disjoint w5.support.tail)
    (h36 : w3.support.tail.Disjoint w6.support.tail)
    (h37 : w3.support.tail.Disjoint w7.support.tail)
    (h45 : w4.support.tail.Disjoint w5.support.tail)
    (h46 : w4.support.tail.Disjoint w6.support.tail)
    (h47 : w4.support.tail.Disjoint w7.support.tail)
    (h56 : w5.support.tail.Disjoint w6.support.tail)
    (h57 : w5.support.tail.Disjoint w7.support.tail)
    (h67 : w6.support.tail.Disjoint w7.support.tail) :
    (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))))).PairTail := by
  have h7 : ∀ t ∈ (Chain.nil (G := G) h).tails, w7.support.tail.Disjoint t := by
    intro t ht
    simp [Chain.tails] at ht
  have h6 : ∀ t ∈ (Chain.cons w7 (Chain.nil (G := G) h)).tails,
      w6.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h67
    · simp at ht
  have h5 : ∀ t ∈ (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h))).tails,
      w5.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h56
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h57
    · simp at ht
  have h4 : ∀ t ∈ (Chain.cons w5 (Chain.cons w6 (Chain.cons w7
      (Chain.nil (G := G) h)))).tails, w4.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h45
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h46
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h47
    · simp at ht
  have h3 : ∀ t ∈ (Chain.cons w4 (Chain.cons w5 (Chain.cons w6
      (Chain.cons w7 (Chain.nil (G := G) h))))).tails,
      w3.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h34
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h35
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h36
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h37
    · simp at ht
  have h2 : ∀ t ∈ (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))).tails,
      w2.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h23
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h24
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h25
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h26
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h27
    · simp at ht
  have h1 : ∀ t ∈ (Chain.cons w2 (Chain.cons w3 (Chain.cons w4 (Chain.cons w5
      (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h))))))).tails,
      w1.support.tail.Disjoint t := by
    intro t ht
    simp only [Chain.tails] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h12
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h13
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h14
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h15
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h16
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h17
    · simp at ht
  exact ⟨⟨⟨⟨⟨⟨⟨trivial, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩

lemma mem_tails7_iff {G : SimpleGraph V} {a b c d e f g h : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (w3 : G.Walk c d) (w4 : G.Walk d e)
    (w5 : G.Walk e f) (w6 : G.Walk f g) (w7 : G.Walk g h) {z : V} :
    z ∈ (Chain.cons w1 (Chain.cons w2 (Chain.cons w3 (Chain.cons w4
      (Chain.cons w5 (Chain.cons w6 (Chain.cons w7 (Chain.nil (G := G) h)))))))).tails.flatten ↔
      z ∈ w1.support.tail ∨ z ∈ w2.support.tail ∨
        z ∈ w3.support.tail ∨ z ∈ w4.support.tail ∨
        z ∈ w5.support.tail ∨ z ∈ w6.support.tail ∨ z ∈ w7.support.tail := by
  simp [Chain.tails]

lemma tail_disjoint_of_preds {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {x1 y1 x2 y2 : V} {W1 : G.Walk x1 y1} {W2 : G.Walk x2 y2}
    (hcyc : Function.Injective cyc)
    (h1mem : ∀ z ∈ W1.support.tail, Cmem cyc z)
    {P1 P2 : Fin L → Prop}
    (h1 : ∀ t, cyc t ∈ W1.support.tail ↔ P1 t)
    (h2 : ∀ t, cyc t ∈ W2.support.tail ↔ P2 t)
    (hno : ∀ t, P1 t → P2 t → False) :
    W1.support.tail.Disjoint W2.support.tail := by
  rw [List.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, ht⟩ := h1mem z hz1
  have hz1' : cyc t ∈ W1.support.tail := by rwa [← ht] at hz1
  have hz2' : cyc t ∈ W2.support.tail := by rwa [← ht] at hz2
  exact hno t ((h1 t).mp hz1') ((h2 t).mp hz2')

lemma surgery_contradiction {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False)
    {a b c i j a0 k j0 : Fin L}
    (hpath : IsExcPath G cyc H a b i j)
    (hnextc : IsNextAtt G cyc H b c)
    (hpath2 : IsExcPath G cyc H a0 c k j0)
    (hW : IsWCorner G cyc b i) (hU : IsUCorner G cyc b i)
    (hib : i ≠ b)
    (hinArc : fdist (cSucc j) (cSucc k) ≤ fdist (cSucc j) (cSucc a)) :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hc : IsCycleEmb G L cyc := hmax.1
  have hnexta : IsNextAtt G cyc H a b := hpath.1
  have hnexti : IsNextAtt G cyc H i j := hpath.2.1
  have hia : a ≠ i := hpath.2.2.1
  have ha_att : AttIdx G cyc H a := hnexta.att_a
  have hcatt : AttIdx G cyc H c := hnextc.att_b
  have hiatt : AttIdx G cyc H i := hnexti.att_a
  have hjatt : AttIdx G cyc H j := hnexti.att_b
  have hkatt : AttIdx G cyc H k := hpath2.2.1.att_a
  have hfb3 : 3 ≤ pos a b :=
    IsNextAtt.fdist_ge_three_of_disjoint hmax hconn hdisj hnexta hUW
  obtain ⟨hcba, hpos_bc, hpos_ci, hkcase⟩ :=
    pos_k_of_mem_succArc hmax hconn hdisj hnexta hnextc hnexti hkatt hia hib hinArc
  have hPk_ge_Pi2 : k ≠ a → pos a i + 2 ≤ pos a k := by
    intro hkne
    rcases hkcase with hk | hk
    · exact absurd hk hkne
    · exact hk.1
  have hpk0_of_eq : k = a → pos a k = 0 := by
    intro hka
    rw [hka]
    exact pos_self a
  have hpos_cb : pos a (cPred b) = pos a b - 1 :=
    pos_cPred_of_ne (base := a) (a := b) hnexta.ne
  have hpos_cc : pos a (cPred c) = pos a c - 1 :=
    pos_cPred_of_ne (base := a) (a := c) (Ne.symm hcba)
  have hpredb_ne_a : a ≠ cPred b := by
    intro he
    have h := hpos_cb
    rw [← he, pos_self] at h
    omega
  have hpos_qb : pos a (cPred (cPred b)) = pos a b - 2 := by
    have h := pos_cPred_of_ne (base := a) (a := cPred b) hpredb_ne_a
    rw [hpos_cb] at h
    omega
  have hpos_uk : pos a (cSucc k) = pos a k + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hkatt).1
  have hpos_ui : pos a (cSucc i) = pos a i + 1 :=
    (pos_cSucc_att hmax hconn hdisj ha_att hiatt).1
  have hPi_pos : 0 < pos a i := pos_lt_pos_of_ne hia
  have hPi_le_L2 : pos a i ≤ L - 2 := by
    have hfd_ia : fdist i a = L - pos a i := by
      have hgt : pos a a < pos a i := by rw [pos_self]; exact hPi_pos
      have h' := fdist_eq_wrap_of_pos_gt a i a hgt
      rw [pos_self, Nat.add_zero] at h'
      exact h'
    have hbd := (att_fdist_bounds hmax hconn hdisj hiatt ha_att (Ne.symm hia)).1
    omega
  let W1 : G.Walk (cyc k) (cyc (cSucc (cSucc i))) :=
    (cycSegWalk hc (cSucc (cSucc i)) k).reverse
  let W2 : G.Walk (cyc (cSucc (cSucc i))) (cyc (cPred b)) := hW.symm.toWalk
  let W3 : G.Walk (cyc (cPred b)) (cyc (cPred c)) :=
    cycSegWalk hc (cPred b) (cPred c)
  let W4 : G.Walk (cyc (cPred c)) (cyc (cSucc k)) := hpath2.2.2.2.toWalk
  let W5 : G.Walk (cyc (cSucc k)) (cyc (cPred (cPred b))) :=
    cycSegWalk hc (cSucc k) (cPred (cPred b))
  let W6 : G.Walk (cyc (cPred (cPred b))) (cyc (cSucc i)) := hU.symm.toWalk
  let W7 : G.Walk (cyc (cSucc i)) (cyc c) :=
    (cycSegWalk hc c (cSucc i)).reverse
  have hpos_q_lt : pos a i + 2 < L → pos a (cSucc (cSucc i)) = pos a i + 2 := by
    intro hlt
    have hq_ne_a : cSucc (cSucc i) ≠ a := by
      intro hqa
      have hpred : pos a (cSucc i) = L - 1 :=
        pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := cSucc i) hqa
      omega
    have h1 : pos a (cSucc (cSucc i)) = pos a (cSucc i) + 1 :=
      pos_cSucc_of_ne (base := a) (a := cSucc i) (by intro he; exact hq_ne_a he)
    omega
  have hW1tail : ∀ t, cyc t ∈ W1.support.tail ↔
      pos a i + 2 ≤ pos a t ∧ (k = a ∨ pos a t < pos a k) := by
    intro t
    by_cases hka : k = a
    · by_cases hqa : cSucc (cSucc i) = a
      · have hbound : pos a i + 2 = L := by
          have hpred : pos a (cSucc i) = L - 1 :=
            pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := cSucc i) hqa
          omega
        have hmem : cyc t ∈ W1.support.tail ↔
            fdist (cSucc (cSucc i)) t ≤ fdist (cSucc (cSucc i)) k ∧ t ≠ k := by
          dsimp only [W1]
          exact mem_cycSegWalk_reverse_tail_iff hc
        constructor
        · intro hm
          rw [hmem, hqa, hka] at hm
          exfalso
          have hzero : fdist a a = 0 := fdist_eq_zero_iff.mpr rfl
          have hle0 : fdist a t ≤ 0 := by simpa [hzero] using hm.1
          have hfd0 : fdist a t = 0 := Nat.eq_zero_of_le_zero hle0
          exact hm.2 (fdist_eq_zero_iff.mp hfd0).symm
        · intro hR
          have hlt := pos_lt a t
          omega
      · have hqpos : pos a (cSucc (cSucc i)) = pos a i + 2 := by
          have h1 : pos a (cSucc (cSucc i)) = pos a (cSucc i) + 1 :=
            pos_cSucc_of_ne (base := a) (a := cSucc i) (by intro he; exact hqa he)
          omega
        have hkpos : pos a k = 0 := by rw [hka]; exact pos_self a
        have hgt : pos a k < pos a (cSucc (cSucc i)) := by
          rw [hkpos, hqpos]; omega
        have hseg : cyc t ∈ W1.support.tail ↔ pos a i + 2 ≤ pos a t := by
          dsimp only [W1]
          rw [mem_cycSegWalk_reverse_tail_pos_of_gt hc (base := a) hgt,
            hkpos, hqpos]
          simp
        rw [hseg]
        constructor
        · intro h
          exact ⟨h, Or.inl hka⟩
        · intro h
          exact h.1
    · have hPi2_le_Pk := hPk_ge_Pi2 hka
      have hPk_le_L2 : pos a k ≤ L - 2 := by
        rcases hkcase with hk | hk
        · exact absurd hk hka
        · exact hk.2
      have hqpos : pos a (cSucc (cSucc i)) = pos a i + 2 :=
        hpos_q_lt (by omega)
      have hle_qk : pos a (cSucc (cSucc i)) ≤ pos a k := by rw [hqpos]; exact hPi2_le_Pk
      have hseg : cyc t ∈ W1.support.tail ↔
          pos a (cSucc (cSucc i)) ≤ pos a t ∧ pos a t < pos a k := by
        dsimp only [W1]
        exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hle_qk
      rw [hseg, hqpos]
      constructor
      · intro h
        exact ⟨h.1, Or.inr h.2⟩
      · intro h
        rcases h.2 with hka' | hlt
        · exact absurd hka' hka
        · exact ⟨h.1, hlt⟩
  have hW2tail : ∀ t, cyc t ∈ W2.support.tail ↔ pos a t = pos a b - 1 := by
    intro t
    have hmem : cyc t ∈ W2.support.tail ↔ cyc t = cyc (cPred b) := by
      dsimp only [W2]
      exact adj_toWalk_tail_mem hW.symm (cyc t)
    rw [hmem]
    constructor
    · intro heq
      rw [hcyc heq, hpos_cb]
    · intro hp
      apply congrArg cyc
      apply pos_injective a
      rw [hpos_cb]
      exact hp
  have hW3tail : ∀ t, cyc t ∈ W3.support.tail ↔
      pos a b ≤ pos a t ∧ pos a t ≤ pos a c - 1 := by
    intro t
    have hle : pos a (cPred b) ≤ pos a (cPred c) := by
      rw [hpos_cb, hpos_cc]
      omega
    have hseg : cyc t ∈ W3.support.tail ↔
        pos a (cPred b) < pos a t ∧ pos a t ≤ pos a (cPred c) := by
      dsimp only [W3]
      exact mem_cycSegWalk_tail_pos_of_le hc (base := a) hle
    rw [hseg, hpos_cb, hpos_cc]
    constructor
    · intro h
      constructor <;> omega
    · intro h
      constructor <;> omega
  have hW4tail : ∀ t, cyc t ∈ W4.support.tail ↔ pos a t = pos a k + 1 := by
    intro t
    have hmem : cyc t ∈ W4.support.tail ↔ cyc t = cyc (cSucc k) := by
      dsimp only [W4]
      exact adj_toWalk_tail_mem hpath2.2.2.2 (cyc t)
    rw [hmem]
    constructor
    · intro heq
      rw [hcyc heq, hpos_uk]
    · intro hp
      apply congrArg cyc
      apply pos_injective a
      rw [hpos_uk]
      exact hp
  have hW5tail : ∀ t, cyc t ∈ W5.support.tail ↔
      (k = a ∧ 1 < pos a t ∧ pos a t ≤ pos a b - 2) ∨
        (k ≠ a ∧ (pos a k + 1 < pos a t ∨ pos a t ≤ pos a b - 2)) := by
    intro t
    by_cases hka : k = a
    · have hpos_uk1 : pos a (cSucc k) = 1 := by
        rw [hpos_uk, hka, pos_self]
      have hle_uk_q : pos a (cSucc k) ≤ pos a (cPred (cPred b)) := by
        rw [hpos_uk1, hpos_qb]
        omega
      have hseg : cyc t ∈ W5.support.tail ↔
          1 < pos a t ∧ pos a t ≤ pos a b - 2 := by
        dsimp only [W5]
        rw [mem_cycSegWalk_tail_pos_of_le hc (base := a) hle_uk_q,
          hpos_uk1, hpos_qb]
      rw [hseg]
      constructor
      · intro h
        exact Or.inl ⟨hka, h⟩
      · intro h
        rcases h with h | h
        · exact h.2
        · exact absurd hka h.1
    · have hPi2_le_Pk := hPk_ge_Pi2 hka
      have hpos_uk_gt_q : pos a (cPred (cPred b)) < pos a (cSucc k) := by
        rw [hpos_uk, hpos_qb]
        omega
      have hseg : cyc t ∈ W5.support.tail ↔
          pos a (cSucc k) < pos a t ∨ pos a t ≤ pos a (cPred (cPred b)) := by
        dsimp only [W5]
        exact mem_cycSegWalk_tail_pos_of_gt hc (base := a) hpos_uk_gt_q
      rw [hseg, hpos_uk, hpos_qb]
      constructor
      · intro h
        exact Or.inr ⟨hka, h⟩
      · intro h
        rcases h with h | h
        · exact absurd h.1 hka
        · exact h.2
  have hW6tail : ∀ t, cyc t ∈ W6.support.tail ↔ pos a t = pos a i + 1 := by
    intro t
    have hmem : cyc t ∈ W6.support.tail ↔ cyc t = cyc (cSucc i) := by
      dsimp only [W6]
      exact adj_toWalk_tail_mem hU.symm (cyc t)
    rw [hmem]
    constructor
    · intro heq
      rw [hcyc heq, hpos_ui]
    · intro hp
      apply congrArg cyc
      apply pos_injective a
      rw [hpos_ui]
      exact hp
  have hW7tail : ∀ t, cyc t ∈ W7.support.tail ↔
      pos a c ≤ pos a t ∧ pos a t ≤ pos a i := by
    intro t
    have hle : pos a c ≤ pos a (cSucc i) := by
      rw [hpos_ui]
      omega
    have hseg : cyc t ∈ W7.support.tail ↔
        pos a c ≤ pos a t ∧ pos a t < pos a (cSucc i) := by
      dsimp only [W7]
      exact mem_cycSegWalk_reverse_tail_pos_of_le hc (base := a) hle
    rw [hseg, hpos_ui]
    constructor
    · intro h
      constructor <;> omega
    · intro h
      constructor <;> omega
  have hW1C : ∀ z ∈ W1.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_reverse_tail_mem_Cmem hc (cSucc (cSucc i)) k (by simpa [W1] using hz)
  have hW2C : ∀ z ∈ W2.support.tail, Cmem cyc z := by
    intro z hz
    have hz' := hz
    dsimp only [W2] at hz'
    rw [adj_toWalk_tail_mem] at hz'
    exact ⟨cPred b, hz'.symm⟩
  have hW3C : ∀ z ∈ W3.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc (cPred b) (cPred c) (by simpa [W3] using hz)
  have hW4C : ∀ z ∈ W4.support.tail, Cmem cyc z := by
    intro z hz
    have hz' := hz
    dsimp only [W4] at hz'
    rw [adj_toWalk_tail_mem] at hz'
    exact ⟨cSucc k, hz'.symm⟩
  have hW5C : ∀ z ∈ W5.support.tail, Cmem cyc z := by
    intro z hz
    exact cycSegWalk_tail_mem_Cmem hc (cSucc k) (cPred (cPred b)) (by simpa [W5] using hz)
  have hW6C : ∀ z ∈ W6.support.tail, Cmem cyc z := by
    intro z hz
    have hz' := hz
    dsimp only [W6] at hz'
    rw [adj_toWalk_tail_mem] at hz'
    exact ⟨cSucc i, hz'.symm⟩
  have D12 : W1.support.tail.Disjoint W2.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW2tail ?_
    intro t h1 h2
    have h1' := h1.1
    omega
  have D13 : W1.support.tail.Disjoint W3.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW3tail ?_
    intro t h1 h2
    have h1' := h1.1
    omega
  have D14 : W1.support.tail.Disjoint W4.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW4tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      have h1' := h1.1
      omega
    · rcases h1.2 with hka' | hlt
      · exact absurd hka' hka
      · omega
  have D15 : W1.support.tail.Disjoint W5.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW5tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · rcases h2 with h2 | h2
      · have h1' := h1.1
        omega
      · exact absurd hka h2.1
    · rcases h2 with h2 | h2
      · exact absurd h2.1 hka
      · rcases h2.2 with hgt | hle
        · rcases h1.2 with hka' | hlt
          · exact absurd hka' hka
          · omega
        · have h1' := h1.1
          omega
  have D16 : W1.support.tail.Disjoint W6.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW6tail ?_
    intro t h1 h2
    have h1' := h1.1
    omega
  have D17 : W1.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW1C hW1tail hW7tail ?_
    intro t h1 h2
    have h1' := h1.1
    omega
  have D23 : W2.support.tail.Disjoint W3.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW2C hW2tail hW3tail ?_
    intro t h1 h2
    omega
  have D24 : W2.support.tail.Disjoint W4.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW2C hW2tail hW4tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      omega
    · have hPk2 := hPk_ge_Pi2 hka
      omega
  have D25 : W2.support.tail.Disjoint W5.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW2C hW2tail hW5tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · rcases h2 with h2 | h2
      · omega
      · exact absurd hka h2.1
    · rcases h2 with h2 | h2
      · exact absurd h2.1 hka
      · rcases h2.2 with hgt | hle
        · have hPk2 := hPk_ge_Pi2 hka
          omega
        · omega
  have D26 : W2.support.tail.Disjoint W6.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW2C hW2tail hW6tail ?_
    intro t h1 h2
    omega
  have D27 : W2.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW2C hW2tail hW7tail ?_
    intro t h1 h2
    omega
  have D34 : W3.support.tail.Disjoint W4.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW3C hW3tail hW4tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      omega
    · have hPk2 := hPk_ge_Pi2 hka
      omega
  have D35 : W3.support.tail.Disjoint W5.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW3C hW3tail hW5tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · rcases h2 with h2 | h2
      · omega
      · exact absurd hka h2.1
    · rcases h2 with h2 | h2
      · exact absurd h2.1 hka
      · rcases h2.2 with hgt | hle
        · have hPk2 := hPk_ge_Pi2 hka
          omega
        · omega
  have D36 : W3.support.tail.Disjoint W6.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW3C hW3tail hW6tail ?_
    intro t h1 h2
    omega
  have D37 : W3.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW3C hW3tail hW7tail ?_
    intro t h1 h2
    omega
  have D45 : W4.support.tail.Disjoint W5.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW4C hW4tail hW5tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      rcases h2 with h2 | h2
      · omega
      · exact absurd hka h2.1
    · rcases h2 with h2 | h2
      · exact absurd h2.1 hka
      · rcases h2.2 with hgt | hle
        · omega
        · have hPk2 := hPk_ge_Pi2 hka
          omega
  have D46 : W4.support.tail.Disjoint W6.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW4C hW4tail hW6tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      omega
    · have hPk2 := hPk_ge_Pi2 hka
      omega
  have D47 : W4.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW4C hW4tail hW7tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · have hpk0 := hpk0_of_eq hka
      omega
    · have hPk2 := hPk_ge_Pi2 hka
      omega
  have D56 : W5.support.tail.Disjoint W6.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW5C hW5tail hW6tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · rcases h1 with h1 | h1
      · omega
      · exact absurd hka h1.1
    · rcases h1 with h1 | h1
      · exact absurd h1.1 hka
      · rcases h1.2 with hgt | hle
        · have hPk2 := hPk_ge_Pi2 hka
          omega
        · omega
  have D57 : W5.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW5C hW5tail hW7tail ?_
    intro t h1 h2
    by_cases hka : k = a
    · rcases h1 with h1 | h1
      · omega
      · exact absurd hka h1.1
    · rcases h1 with h1 | h1
      · exact absurd h1.1 hka
      · rcases h1.2 with hgt | hle
        · have hPk2 := hPk_ge_Pi2 hka
          omega
        · omega
  have D67 : W6.support.tail.Disjoint W7.support.tail := by
    refine tail_disjoint_of_preds (cyc := cyc) hcyc hW6C hW6tail hW7tail ?_
    intro t h1 h2
    omega
  have hcover_tails : ∀ t : Fin L, cyc t = cyc k ∨
      cyc t ∈ (Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
        (Chain.cons W5 (Chain.cons W6 (Chain.cons W7
          (Chain.nil (G := G) (cyc c))))))))).tails.flatten := by
    intro t
    by_cases htk : t = k
    · exact Or.inl (by rw [htk])
    · right
      have hpt_ne_pk : pos a t ≠ pos a k := by
        intro hp
        exact htk (pos_injective a hp)
      rw [mem_tails7_iff]
      by_cases hka : k = a
      · have hpk0 : pos a k = 0 := by rw [hka]; exact pos_self a
        have hta : t ≠ a := by
          intro hta
          exact htk (hta.trans hka.symm)
        have hpt_pos : 0 < pos a t := pos_lt_pos_of_ne (Ne.symm hta)
        have hpt_lt : pos a t < L := pos_lt a t
        by_cases hp1 : pos a t = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ((hW4tail t).mpr (by rw [hp1, hpk0])))))
        · have hp_gt1 : 1 < pos a t := by omega
          by_cases hlow : pos a t ≤ pos a b - 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((hW5tail t).mpr (Or.inl ⟨hka, hp_gt1, hlow⟩))))))
          · by_cases hwb : pos a t = pos a b - 1
            · exact Or.inr (Or.inl ((hW2tail t).mpr hwb))
            · have hge_pb : pos a b ≤ pos a t := by omega
              by_cases hle_pc : pos a t ≤ pos a c - 1
              · exact Or.inr (Or.inr (Or.inl ((hW3tail t).mpr ⟨hge_pb, hle_pc⟩)))
              · have hge_pc : pos a c ≤ pos a t := by omega
                by_cases hle_pi : pos a t ≤ pos a i
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ((hW7tail t).mpr ⟨hge_pc, hle_pi⟩))))))
                · have hgt_pi : pos a i < pos a t := by omega
                  by_cases hui : pos a t = pos a i + 1
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ((hW6tail t).mpr hui))))))
                  · have hge_pi2 : pos a i + 2 ≤ pos a t := by omega
                    exact Or.inl ((hW1tail t).mpr ⟨hge_pi2, Or.inl hka⟩)
      · have hPi2_le_Pk := hPk_ge_Pi2 hka
        have hpt_lt : pos a t < L := pos_lt a t
        rcases lt_or_gt_of_ne hpt_ne_pk with hlt | hgt
        · by_cases hlow : pos a t ≤ pos a b - 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((hW5tail t).mpr (Or.inr ⟨hka, Or.inr hlow⟩))))))
          · by_cases hwb : pos a t = pos a b - 1
            · exact Or.inr (Or.inl ((hW2tail t).mpr hwb))
            · have hge_pb : pos a b ≤ pos a t := by omega
              by_cases hle_pc : pos a t ≤ pos a c - 1
              · exact Or.inr (Or.inr (Or.inl ((hW3tail t).mpr ⟨hge_pb, hle_pc⟩)))
              · have hge_pc : pos a c ≤ pos a t := by omega
                by_cases hle_pi : pos a t ≤ pos a i
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ((hW7tail t).mpr ⟨hge_pc, hle_pi⟩))))))
                · have hgt_pi : pos a i < pos a t := by omega
                  by_cases hui : pos a t = pos a i + 1
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ((hW6tail t).mpr hui))))))
                  · have hge_pi2 : pos a i + 2 ≤ pos a t := by omega
                    exact Or.inl ((hW1tail t).mpr ⟨hge_pi2, Or.inr hlt⟩)
        · by_cases hpk1 : pos a t = pos a k + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((hW4tail t).mpr hpk1))))
          · have hgt_pk1 : pos a k + 1 < pos a t := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((hW5tail t).mpr (Or.inr ⟨hka, Or.inl hgt_pk1⟩))))))
  let C : Chain V G (cyc k) (cyc c) :=
    Chain.cons W1 (Chain.cons W2 (Chain.cons W3 (Chain.cons W4
      (Chain.cons W5 (Chain.cons W6 (Chain.cons W7 (Chain.nil (G := G) (cyc c))))))))
  have hW1p : W1.IsPath :=
    (cycSegWalk_isPath hc (cSucc (cSucc i)) k).reverse
  have hW2p : W2.IsPath := hW.symm.isPath_toWalk
  have hW3p : W3.IsPath := cycSegWalk_isPath hc (cPred b) (cPred c)
  have hW4p : W4.IsPath := hpath2.2.2.2.isPath_toWalk
  have hW5p : W5.IsPath := cycSegWalk_isPath hc (cSucc k) (cPred (cPred b))
  have hW6p : W6.IsPath := hU.symm.isPath_toWalk
  have hW7p : W7.IsPath := (cycSegWalk_isPath hc c (cSucc i)).reverse
  have hAll : C.AllPath := ⟨hW1p, hW2p, hW3p, hW4p, hW5p, hW6p, hW7p, trivial⟩
  have hPair : C.PairTail :=
    chain7_pairTail W1 W2 W3 W4 W5 W6 W7
      D12 D13 D14 D15 D16 D17 D23 D24 D25 D26 D27 D34 D35 D36 D37
      D45 D46 D47 D56 D57 D67
  have hsnot : cyc k ∉ C.tails.flatten := by
    intro hm
    have hm' := hm
    dsimp only [C] at hm'
    rw [mem_tails7_iff] at hm'
    rcases hm' with h1 | hrest
    · have hc1 := (hW1tail k).mp h1
      rcases hc1.2 with hka | hlt
      · have hpk0 := hpk0_of_eq hka
        omega
      · omega
    rcases hrest with h2 | hrest
    · have hk2 := (hW2tail k).mp h2
      by_cases hka : k = a
      · have hpk0 := hpk0_of_eq hka
        omega
      · have hPi2 := hPk_ge_Pi2 hka
        omega
    rcases hrest with h3 | hrest
    · have hk3 := (hW3tail k).mp h3
      by_cases hka : k = a
      · have hpk0 := hpk0_of_eq hka
        omega
      · have hPi2 := hPk_ge_Pi2 hka
        omega
    rcases hrest with h4 | hrest
    · have hk4 := (hW4tail k).mp h4
      omega
    rcases hrest with h5 | hrest
    · have h5' := (hW5tail k).mp h5
      by_cases hka : k = a
      · rcases h5' with hleft | hright
        · have hpk0 := hpk0_of_eq hka
          omega
        · exact absurd hka hright.1
      · rcases h5' with hleft | hright
        · exact absurd hleft.1 hka
        · rcases hright.2 with hgt | hle
          · omega
          · have hPi2 := hPk_ge_Pi2 hka
            omega
    rcases hrest with h6 | h7
    · have hk6 := (hW6tail k).mp h6
      by_cases hka : k = a
      · have hpk0 := hpk0_of_eq hka
        omega
      · have hPi2 := hPk_ge_Pi2 hka
        omega
    · have hk7 := (hW7tail k).mp h7
      by_cases hka : k = a
      · have hpk0 := hpk0_of_eq hka
        omega
      · have hPi2 := hPk_ge_Pi2 hka
        omega
  have hP_mem_cycle : ∀ z ∈ C.toWalk.support, Cmem cyc z := by
    intro z hz
    have hzcase : z = cyc k ∨ z ∈ C.tails.flatten := by
      have hsup : C.toWalk.support = cyc k :: C.tails.flatten := by
        rw [← Walk.cons_tail_support C.toWalk, C.support_tail_toWalk]
      rw [hsup] at hz
      rcases List.mem_cons.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hzcase with h | h
    · exact ⟨k, h.symm⟩
    · have h' := h
      dsimp only [C] at h'
      rw [mem_tails7_iff] at h'
      rcases h' with h1 | hrest
      · exact hW1C z h1
      rcases hrest with h2 | hrest
      · exact hW2C z h2
      rcases hrest with h3 | hrest
      · exact hW3C z h3
      rcases hrest with h4 | hrest
      · exact hW4C z h4
      rcases hrest with h5 | hrest
      · exact hW5C z h5
      rcases hrest with h6 | h7
      · exact hW6C z h6
      · exact cycSegWalk_reverse_tail_mem_Cmem hc c (cSucc i)
          (by simpa [W7] using h7)
  have hnotH : ∀ z ∈ C.toWalk.support, z ∉ H := by
    intro z hz hzH
    obtain ⟨t, ht⟩ := hP_mem_cycle z hz
    exact hdisj z hzH t ht.symm
  have hcover_support : ∀ t : Fin L, cyc t ∈ C.toWalk.support := by
    intro t
    rcases hcover_tails t with heq | hmem
    · rw [heq]
      exact Walk.start_mem_support C.toWalk
    · have hsup : C.toWalk.support = cyc k :: C.tails.flatten := by
        rw [← Walk.cons_tail_support C.toWalk, C.support_tail_toWalk]
      rw [hsup]
      exact List.mem_cons_of_mem _ hmem
  have hkc_ne : k ≠ c := by
    intro hkc
    by_cases hka : k = a
    · exact hcba (hkc.symm.trans hka)
    · have hPi2 := hPk_ge_Pi2 hka
      have hp_eq : pos a k = pos a c := by rw [hkc]
      omega
  have hCpath : C.toWalk.IsPath :=
    Chain.toWalk_isPath_of_pairTail C hAll hPair hsnot
  exact false_of_spanning_path hmax hconn hdisj hkatt hcatt hkc_ne
    C.toWalk hCpath hcover_support hnotH

lemma false_of_minimal_W_path {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False)
    (hall : ∀ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H → IsExcVertex G cyc H x)
    {a b i j : Fin L} (hpath : IsExcPath G cyc H a b i j)
    (hW : IsWCorner G cyc b i)
    (hmin : ∀ a' b' i' j' : Fin L,
      IsGenuineExcPath G cyc H a' b' i' j' → excLen b i ≤ excLen b' i') :
    False := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hnexta : IsNextAtt G cyc H a b := hpath.1
  have hnexti : IsNextAtt G cyc H i j := hpath.2.1
  have hia : a ≠ i := hpath.2.2.1
  have ha_att : AttIdx G cyc H a := hnexta.att_a
  have hiatt : AttIdx G cyc H i := hnexti.att_a
  have hjatt : AttIdx G cyc H j := hnexti.att_b
  have hU : IsUCorner G cyc b i :=
    minimal_path_UCorner hmax hconn hdisj hUW hall hpath hW hmin
  by_cases hib : i = b
  · subst i
    exact case_i_eq_b_false hmax hconn hdisj halpha hUW hpath hW hU
  · obtain ⟨c, hnextc⟩ :=
      exists_isNextAtt hpath.1.att_b ⟨a, hpath.1.att_a, hpath.1.ne⟩
    have hcatt : AttIdx G cyc H c := hnextc.att_b
    have hwcmem : cyc (cPred c) ∈ WPred G cyc H :=
      mem_WPred.mpr ⟨c, hcatt, rfl⟩
    have hexc : IsExcVertex G cyc H (cyc (cPred c)) :=
      hall _ (Finset.mem_union_right _ hwcmem)
    obtain ⟨a0, b0, k0, j0, hgen0, hcase0⟩ := IsExcVertex.exists_genuine hexc
    have hmain : IsExcPath G cyc H a0 c k0 j0 ∧ IsWCorner G cyc c k0 := by
      rcases hcase0 with ⟨hxU, _hU0⟩ | ⟨hxW, hW0⟩
      · exfalso
        have hu0 : cyc (cSucc k0) ∈ USucc G cyc H :=
          mem_USucc.mpr ⟨k0, hgen0.1.2.1.att_a, rfl⟩
        have huc : cyc (cPred c) ∈ USucc G cyc H := by
          rw [hxU]
          exact hu0
        exact hUW _ huc hwcmem
      · have hb0c : b0 = c := by
          apply cPred_injective'
          have hcEq : cPred c = cPred b0 := hcyc hxW
          exact hcEq.symm
        subst b0
        exact ⟨hgen0.1, hW0⟩
    obtain ⟨hpath2, hWc⟩ := hmain
    have hkatt : AttIdx G cyc H k0 := hpath2.2.1.att_a
    have hk_ne_b : k0 ≠ b := by
      intro hkb
      have hnext_b_j0 : IsNextAtt G cyc H b j0 := by
        simpa [hkb] using hpath2.2.1
      have hj0c : j0 = c := IsNextAtt.unique hnext_b_j0 hnextc
      exact (IsExcPath.ne_b_of_ne hpath2) hj0c
    by_cases hinArc : fdist (cSucc j) (cSucc k0) ≤ fdist (cSucc j) (cSucc a)
    · exact surgery_contradiction hmax hconn hdisj hUW hpath hnextc hpath2 hW hU hib hinArc
    · exfalso
      have hnotArc : fdist (cSucc j) (cSucc a) <
          fdist (cSucc j) (cSucc k0) := Nat.lt_of_not_ge hinArc
      obtain ⟨hcba, hpos_bc, hpos_ci⟩ :=
        next_next_pos_order hnexta hnextc hiatt hia hib
      have hPi_pos : 0 < pos a i := pos_lt_pos_of_ne hia
      have hpos_ua : pos a (cSucc a) = 1 := pos_cSucc_self hL a
      have hpos_uj :=
        (pos_cSucc_att hmax hconn hdisj ha_att hjatt).1
      have hpos_ui :=
        (pos_cSucc_att hmax hconn hdisj ha_att hiatt).1
      have hpos_uk_all := pos_cSucc_att hmax hconn hdisj ha_att hkatt
      have hpos_uk : pos a (cSucc k0) = pos a k0 + 1 := hpos_uk_all.1
      have hpos_uk_le : pos a (cSucc k0) ≤ L - 1 := hpos_uk_all.2
      have hk_ne_a : k0 ≠ a := by
        intro hka
        rw [hka] at hnotArc
        exact lt_irrefl _ hnotArc
      have hPc_le_Pk : pos a c ≤ pos a k0 := by
        by_contra hnot
        have hPk_lt_Pc : pos a k0 < pos a c := by omega
        have hPb_le_Pk : pos a b ≤ pos a k0 := by
          have h := hnexta.min hkatt hk_ne_a
          simpa [pos] using h
        have hPk_ne_Pb : pos a k0 ≠ pos a b := by
          intro heq
          exact hk_ne_b (pos_injective a heq)
        have hPb_lt_Pk : pos a b < pos a k0 := by omega
        have hle := hnextc.min hkatt hk_ne_b
        have hfd_bc := fdist_eq_sub_of_pos_le a b c (le_of_lt hpos_bc)
        have hfd_bk := fdist_eq_sub_of_pos_le a b k0 (le_of_lt hPb_lt_Pk)
        rw [hfd_bc, hfd_bk] at hle
        omega
      have hPk_le_Pi : pos a k0 ≤ pos a i := by
        by_cases hja : j = a
        · by_cases hki : k0 = i
          · rw [hki]
          · have hle := hnexti.min hkatt hki
            by_contra hnot
            have hgt : pos a i < pos a k0 := by omega
            have hfd_ia : fdist i a = L - pos a i := by
              have hgt0 : pos a a < pos a i := by
                rw [pos_self]
                exact hPi_pos
              have h' := fdist_eq_wrap_of_pos_gt a i a hgt0
              rw [pos_self, Nat.add_zero] at h'
              exact h'
            have hfd_ik := fdist_eq_sub_of_pos_le a i k0 (le_of_lt hgt)
            rw [hja, hfd_ia, hfd_ik] at hle
            have hk_lt_L := pos_lt a k0
            omega
        · have hPj_pos : 0 < pos a j := pos_lt_pos_of_ne (fun h => hja h.symm)
          have hPi_lt_Pj : pos a i < pos a j := by
            by_contra hnot
            have hle_ji : pos a j ≤ pos a i := by omega
            have hne_ji : pos a j ≠ pos a i := by
              intro heq
              exact hnexti.ne (pos_injective a heq).symm
            have hlt_ji : pos a j < pos a i := lt_of_le_of_ne hle_ji hne_ji
            have hle := hnexti.min ha_att hia
            have hfd_ij := fdist_eq_wrap_of_pos_gt a i j hlt_ji
            have hfd_ia : fdist i a = L - pos a i := by
              have hgt0 : pos a a < pos a i := by
                rw [pos_self]
                exact hPi_pos
              have h' := fdist_eq_wrap_of_pos_gt a i a hgt0
              rw [pos_self, Nat.add_zero] at h'
              exact h'
            rw [hfd_ij, hfd_ia] at hle
            omega
          have hS_gt : 1 < pos a (cSucc j) := by
            rw [hpos_uj]
            omega
          have hfd_uj_ua : fdist (cSucc j) (cSucc a) =
              L - pos a (cSucc j) + 1 := by
            have hlt : pos a (cSucc a) < pos a (cSucc j) := by
              rw [hpos_ua]
              exact hS_gt
            rw [fdist_eq_wrap_of_pos_gt a (cSucc j) (cSucc a) hlt, hpos_ua]
          have hT_lt_S : pos a (cSucc k0) < pos a (cSucc j) := by
            by_contra hnot
            have hle : pos a (cSucc j) ≤ pos a (cSucc k0) := by omega
            have hfd_uk :=
              fdist_eq_sub_of_pos_le a (cSucc j) (cSucc k0) hle
            rw [hfd_uj_ua, hfd_uk] at hnotArc
            omega
          have hT_gt_1 : 1 < pos a (cSucc k0) := by
            have hfd_uk :=
              fdist_eq_wrap_of_pos_gt a (cSucc j) (cSucc k0) hT_lt_S
            rw [hfd_uj_ua, hfd_uk] at hnotArc
            omega
          have hPk_lt_Pj : pos a k0 < pos a j := by
            rw [hpos_uk, hpos_uj] at hT_lt_S
            rw [hpos_uk] at hT_gt_1
            omega
          by_cases hki : k0 = i
          · rw [hki]
          · have hle := hnexti.min hkatt hki
            by_contra hnot
            have hgt : pos a i < pos a k0 := by omega
            have hfd_ij := fdist_eq_sub_of_pos_le a i j (le_of_lt hPi_lt_Pj)
            have hfd_ik := fdist_eq_sub_of_pos_le a i k0 (le_of_lt hgt)
            rw [hfd_ij, hfd_ik] at hle
            omega
      have hlen_lt : excLen c k0 < excLen b i := by
        unfold excLen
        have hcpos : pos a (cPred c) = pos a c - 1 :=
          pos_cPred_of_ne (base := a) (a := c) (Ne.symm hcba)
        have hbpos : pos a (cPred b) = pos a b - 1 :=
          pos_cPred_of_ne (base := a) (a := b) hnexta.ne
        have hckle : pos a (cPred c) ≤ pos a (cSucc k0) := by
          rw [hcpos, hpos_uk]
          omega
        have hbile : pos a (cPred b) ≤ pos a (cSucc i) := by
          rw [hbpos, hpos_ui]
          omega
        have hfd_ck := fdist_eq_sub_of_pos_le a (cPred c) (cSucc k0) hckle
        have hfd_bi := fdist_eq_sub_of_pos_le a (cPred b) (cSucc i) hbile
        rw [hfd_ck, hfd_bi, hcpos, hbpos, hpos_uk, hpos_ui]
        have hPb_pos : 0 < pos a b := pos_lt_pos_of_ne hnexta.ne
        have hPc_ge1 : 1 ≤ pos a c := by omega
        have hsub_ck :
            (pos a k0 + 1) - (pos a c - 1) = pos a k0 - pos a c + 2 := by omega
        have hsub_bi :
            (pos a i + 1) - (pos a b - 1) = pos a i - pos a b + 2 := by omega
        rw [hsub_ck, hsub_bi]
        have hsub_le : pos a k0 - pos a c ≤ pos a i - pos a c := by omega
        have hsub_lt : pos a i - pos a c < pos a i - pos a b := by omega
        omega
      have hgen2 : IsGenuineExcPath G cyc H a0 c k0 j0 := ⟨hpath2, Or.inr hWc⟩
      have hlemin := hmin a0 c k0 j0 hgen2
      omega

/-- Bigalke–Jung (1979), Lemma 14 (component form): under a longest cycle,
a connected off-cycle component `H`, the independence bound
`AlphaLe G (|AttSet| + 1)`, and nontrivial attachment data, some vertex of
`U ∪ W` is not exceptional. -/
theorem lemma14 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hcard_ne_one : (AttSet G cyc H).card ≠ 1)
    (hAtt : (AttSet G cyc H).Nonempty) :
    ∃ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H ∧ ¬ IsExcVertex G cyc H x := by
  classical
  by_cases hInter : ∃ x : V, x ∈ USucc G cyc H ∧ x ∈ WPred G cyc H
  · obtain ⟨x, hxU, hxW⟩ := hInter
    exact ⟨x, Finset.mem_union_left _ hxU,
      not_isExcVertex_of_mem_intersection hmax hconn hdisj hxU hxW⟩
  · have hUW : ∀ x : V, x ∈ USucc G cyc H → x ∈ WPred G cyc H → False := by
      intro x hxU hxW
      exact hInter ⟨x, hxU, hxW⟩
    by_contra hno
    have hall : ∀ x : V, x ∈ USucc G cyc H ∪ WPred G cyc H →
        IsExcVertex G cyc H x := by
      intro x hx
      by_contra hxn
      exact hno ⟨x, hx, hxn⟩
    obtain ⟨i, hiSet⟩ := hAtt
    have hiatt : AttIdx G cyc H i := mem_AttSet.mp hiSet
    have hxU : cyc (cSucc i) ∈ USucc G cyc H :=
      mem_USucc.mpr ⟨i, hiatt, rfl⟩
    have hex : IsExcVertex G cyc H (cyc (cSucc i)) :=
      hall _ (Finset.mem_union_left _ hxU)
    have hexLen : ∃ n : ℕ, ∃ a b i j : Fin L,
        IsGenuineExcPath G cyc H a b i j ∧ excLen b i = n := by
      obtain ⟨a, b, i, j, hgen, _⟩ := IsExcVertex.exists_genuine hex
      exact ⟨excLen b i, a, b, i, j, hgen, rfl⟩
    let m := Nat.find hexLen
    obtain ⟨a, b, i, j, hgen, hlen⟩ := Nat.find_spec hexLen
    have hmin : ∀ a' b' i' j' : Fin L,
        IsGenuineExcPath G cyc H a' b' i' j' → excLen b i ≤ excLen b' i' := by
      intro a' b' i' j' hgen'
      have hge : m ≤ excLen b' i' :=
        Nat.find_min' hexLen ⟨a', b', i', j', hgen', rfl⟩
      rw [hlen]
      exact hge
    rcases hgen.2 with hUc | hWc
    · let cycR : Fin L → V := fun k => cyc (revIdx k)
      have hmaxR : IsLongestCycle G L cycR := isLongestCycle_rev hmax
      have halphaR : AlphaLe G ((AttSet G cycR H).card + 1) := by
        dsimp only [cycR]
        rw [card_AttSet_revIdx]
        exact halpha
      have hUWR : ∀ x : V, x ∈ USucc G cycR H → x ∈ WPred G cycR H → False := by
        intro x hxU hxW
        have hxU' : x ∈ WPred G cyc H :=
          (mem_USucc_rev_iff (cyc := cyc)).mp hxU
        have hxW' : x ∈ USucc G cyc H :=
          (mem_WPred_rev_iff (cyc := cyc)).mp hxW
        exact hUW x hxW' hxU'
      have hallR : ∀ x : V,
          x ∈ USucc G cycR H ∪ WPred G cycR H → IsExcVertex G cycR H x := by
        intro x hx
        have hx' : x ∈ USucc G cyc H ∪ WPred G cyc H := by
          rcases Finset.mem_union.mp hx with h | h
          · exact Finset.mem_union_right _
              ((mem_USucc_rev_iff (cyc := cyc)).mp h)
          · exact Finset.mem_union_left _
              ((mem_WPred_rev_iff (cyc := cyc)).mp h)
        exact (isExcVertex_revIdx_iff (cyc := cyc)).mpr (hall x hx')
      have hdisjR : ∀ x ∈ H, ∀ i : Fin L, x ≠ cycR i := by
        intro x hx i
        exact hdisj x hx (revIdx i)
      have hgenR : IsGenuineExcPath G cycR H
          (revIdx j) (revIdx i) (revIdx b) (revIdx a) :=
        isGenuineExcPath_revIdx hgen
      have hWR : IsWCorner G cycR (revIdx i) (revIdx b) :=
        (isWCorner_revIdx_iff (cyc := cyc)).mpr hUc
      have hminR : ∀ a' b' i' j' : Fin L,
          IsGenuineExcPath G cycR H a' b' i' j' →
            excLen (revIdx i) (revIdx b) ≤ excLen b' i' := by
        intro a' b' i' j' hgen'
        have hback : IsGenuineExcPath G cyc H
            (revIdx j') (revIdx i') (revIdx b') (revIdx a') := by
          have h := isGenuineExcPath_revIdx hgen'
          simpa [cycR, revIdx_involutive] using h
        have hle := hmin (revIdx j') (revIdx i') (revIdx b') (revIdx a') hback
        have hlenR : excLen (revIdx i') (revIdx b') = excLen b' i' :=
          excLen_revIdx b' i'
        rw [hlenR] at hle
        rw [excLen_revIdx b i]
        exact hle
      exact false_of_minimal_W_path hmaxR hconn hdisjR halphaR hUWR hallR
        hgenR.1 hWR hminR
    · exact false_of_minimal_W_path hmax hconn hdisj halpha hUW hall
        hgen.1 hWc hmin

end ProofGen.Conjecture199.BJCompLemma14
