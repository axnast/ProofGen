import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompSegments
import ProofGen.Conjecture199.Conjecture199BJS0S8

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 4 (Module #47)

Component-level, arc-faithful formalization of the first part of Bigalke–Jung
Lemma 4:

Let `cyc : Fin L → V` be a longest cycle, `H` a connected off-cycle component,
`a,b` consecutive attachment indices of `H`, `u = u_a = cyc (cSucc a)` and
`w = w_b = cyc (cPred b)`, and `AlphaLe G (r+1)` where `r` is the number of
attachment vertices.  If there is an arc `u → w`, then:

- `adj_inner_of_arc`: `u` and `w` are adjacent to every vertex of the strict
  segment interior `C(u,w)` (Lemma 4(4));
- `inner_is_clique_of_arc`: every two vertices of `C(u,w)` are adjacent
  (Lemma 4(5)).

Supporting cycle-surgery lemmas (valid without the independence bound):
- `no_arc_succ_to_WPred_other`: no arc from `x⁺` to `W \ {w}` when `x` is joined
  to `w` by an arc;
- `no_arc_pred_to_USucc_other`: the mirror statement for `U \ {u}`.

Zero `sorry`, zero custom axioms.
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

namespace ProofGen.Conjecture199.BJCompLemma4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Small arithmetic and order helpers -/

lemma fdist_next_iter {L : ℕ} (base : Fin L) {k : ℕ} (hk : k < L) :
    fdist base ((next^[k]) base) = k := by
  have hlt : fdist base ((next^[k]) base) < L := fdist_lt _ _
  have h1 : (next^[fdist base ((next^[k]) base)]) base = (next^[k]) base :=
    next_iter_fdist base _
  have h2 : (next^[fdist base ((next^[k]) base)]) base =
      (next^[k]) base := by rw [next_iter_fdist]
  exact next_iter_eq_iff hlt hk |>.mp h2

lemma cPred_injective' {L : ℕ} : Function.Injective (@cPred L) := by
  intro a b h
  have := congrArg cSucc h
  simpa only [cSucc_cPred] using this

lemma cPred_injective'' {L : ℕ} : Function.Injective (@cPred L) := cPred_injective'

/-- If `i` and `j` lie in a segment with `pos i < pos j`, and `z` lies strictly on
the forward arc from `i` to `j`, then `z` lies in the same segment. -/
lemma onOpen_of_onOpen_between {L : ℕ} {a b i j z : Fin L}
    (hi : OnOpen a b i) (hj : OnOpen a b j) (hij : fdist a i < fdist a j)
    (hz : OnOpen i j z) : OnOpen a b z := by
  have hi0 : 0 < fdist a i := hi.1
  have hjlt : fdist a j < fdist a b := hj.2
  have hpi : fdist a i < L := fdist_lt a i
  have hpj : fdist a j < L := fdist_lt a j
  have hfdij : fdist i j = fdist a j - fdist a i :=
    fdist_eq_sub_of_pos_le a i j (le_of_lt hij)
  have hz1 : 0 < fdist i z := hz.1
  have hz2 : fdist i z < fdist i j := hz.2
  rcases lt_trichotomy (fdist a z) (fdist a i) with hlt | heq | hgt
  · have hwrap : fdist i z = L - fdist a i + fdist a z :=
      fdist_eq_wrap_of_pos_gt a i z hlt
    omega
  · have hzi : z = i := pos_injective a heq
    subst z
    rw [fdist_eq_zero_iff.mpr rfl] at hz1
    omega
  · have hsub : fdist i z = fdist a z - fdist a i :=
      fdist_eq_sub_of_pos_le a i z (le_of_lt hgt)
    have hpz_lt : fdist a z < fdist a j := by omega
    refine ⟨by omega, by omega⟩

/-- For a consecutive attachment `b` after `a`, a vertex of `H` has no neighbour
in `W` (the predecessors of attachments). -/
lemma H_no_adj_WPred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {h w : V} (hhH : h ∈ H) (hw : w ∈ WPred G cyc H) : ¬ G.Adj h w := by
  intro hadj
  rw [mem_WPred] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have hpred : AttIdx G cyc H (cPred c) := ⟨h, hhH, hadj.symm⟩
  have hc' : AttIdx G cyc H (cSucc (cPred c)) := by simpa [cSucc_cPred] using hc
  exact false_of_att_consec hmax hconn hdisj hpred hc'

/-- A vertex of `H` has no neighbour in `U` (the successors of attachments). -/
lemma H_no_adj_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {h u : V} (hhH : h ∈ H) (hu : u ∈ USucc G cyc H) : ¬ G.Adj h u := by
  intro hadj
  rw [mem_USucc] at hu
  obtain ⟨c, hc, rfl⟩ := hu
  exact false_of_att_consec hmax hconn hdisj hc ⟨h, hhH, hadj.symm⟩

/-- Generic independence helper used throughout Lemma 4: adjoining two vertices
`h, x` to an independent set `W` when neither is adjacent to `W` and they are
not adjacent to each other. -/
lemma isIndepSet_insert_insert_of {G : SimpleGraph V} {W : Finset V} {h x : V}
    (hW : G.IsIndepSet (W : Set V))
    (hhW : h ∉ W) (hxW : x ∉ W) (hhx : h ≠ x)
    (hno_h : ∀ w ∈ W, ¬ G.Adj h w)
    (hno_x : ∀ w ∈ W, ¬ G.Adj x w)
    (hno_hx : ¬ G.Adj h x) :
    G.IsIndepSet ((insert x (insert h W) : Finset V) : Set V) := by
  intro a ha b hb hne hadj
  simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | rfl | haW
  · rcases hb with rfl | rfl | hbW
    · exact hne rfl
    · exact hno_hx hadj.symm
    · exact hno_x b hbW hadj
  · rcases hb with rfl | rfl | hbW
    · exact hno_hx hadj
    · exact hne rfl
    · exact hno_h b hbW hadj
  · rcases hb with rfl | rfl | hbW
    · exact hno_x a haW hadj.symm
    · exact hno_h a haW hadj.symm
    · exact hW haW hbW hne hadj

/-- For consecutive attachments `a,b`, any successor of a different attachment
lies strictly after `b` in the cyclic order from `a`. -/
lemma pos_succ_att_gt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc) (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    {c : Fin L} (hc : AttIdx G cyc H c) (hca : c ≠ a) :
    fdist a b < fdist a (cSucc c) := by
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_pos : 0 < fdist a b := hnext.fdist_pos
  have hd_lt : fdist a b < L := fdist_lt a b
  have hge : fdist a b ≤ fdist a c := hnext.min hc hca
  have hcs_ne_a : cSucc c ≠ a := by
    intro hEq
    have hcp : c = cPred a := by
      have hc' := congrArg cPred hEq
      simpa [cPred_cSucc] using hc'
    have hpredAtt : AttIdx G cyc H (cPred a) := by simpa [hcp] using hc
    have hcs : AttIdx G cyc H (cSucc (cPred a)) := by
      simpa [cSucc_cPred] using hnext.att_a
    exact false_of_att_consec hmax hconn hdisj hpredAtt hcs
  have hpos_succ : fdist a (cSucc c) = fdist a c + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := a) (a := c) hcs_ne_a
  omega

/-! ## Pure longest-cycle surgery: no arcs from `x⁺`/`x⁻` to other `W`/`U` -/

/-- **Lemma 4 auxiliary (no arc from `x⁺` to `W \ {w_b}`).** If `x` is joined
to `w_b = cyc (cPred b)` by an arc and `x⁺` is still strictly inside the segment,
then there is no arc from `x⁺` to any other predecessor of an attachment. -/
lemma no_arc_succ_to_WPred_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    {x : Fin L} (hx1 : 1 ≤ fdist a x) (hx2 : fdist a x + 2 < fdist a b)
    (B : Arc G cyc H (cyc x) (cyc (cPred b)))
    {w : V} (hw : w ∈ WPred G cyc H) (hwne : w ≠ cyc (cPred b)) :
    Arc G cyc H (cyc (cSucc x)) w → False := by
  intro B2
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_pos : 0 < fdist a b := hnext.fdist_pos
  have hd_lt : fdist a b < L := fdist_lt a b
  have hdx_pos : 0 < fdist a x := by omega
  have hdx_lt : fdist a x < fdist a b := by omega
  have hxB_x : x ≠ a := by
    intro hEq
    subst x
    rw [fdist_eq_zero_iff.mpr rfl] at hdx_pos
    omega
  have hxs_ne_a : cSucc x ≠ a := by
    intro hEq
    have hxp : x = cPred a := by
      have := congrArg cPred hEq
      simpa [cPred_cSucc] using this
    have hpos : fdist a x = L - 1 := by
      rw [hxp]
      exact pos_eq_pred_of_cSucc_eq_base hL (cSucc_cPred a)
    omega
  have hpos_xs : fdist a (cSucc x) = fdist a x + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := a) (a := x) hxs_ne_a
  have hxs_pos : 0 < fdist a (cSucc x) := by omega
  have hxs_lt : fdist a (cSucc x) < fdist a b := by omega
  have hseg_x : OnOpen a b x := ⟨hdx_pos, hdx_lt⟩
  have hseg_xs : OnOpen a b (cSucc x) := ⟨hxs_pos, hxs_lt⟩
  have hwpos : fdist a (cPred b) = fdist a b - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hseg_w : OnOpen a b (cPred b) := by
    refine ⟨by omega, by omega⟩
  have hxd : fdist a x < fdist a (cPred b) := by omega
  have hxsd : fdist a (cSucc x) < fdist a (cPred b) := by omega
  rw [mem_WPred] at hw
  obtain ⟨c, hc, hweq⟩ := hw
  have hcp_ne : cPred c ≠ cPred b := by
    intro heq
    exact hwne (by rw [← hweq, heq])
  have hx_ne_w : cPred b ≠ x := by
    intro heq
    have hf : fdist a (cPred b) = fdist a x := by rw [heq]
    omega
  have hxs_ne_w : cPred b ≠ cSucc x := by
    intro heq
    have hf : fdist a (cPred b) = fdist a (cSucc x) := by rw [heq]
    omega
  have hx_ne_cpredc : cPred c ≠ x := by
    intro heq
    have hmem : cyc x ∈ WPred G cyc H := by
      have hcEq : cyc x = cyc (cPred c) := by rw [heq]
      rw [hcEq]
      exact mem_WPred.mpr ⟨c, hc, rfl⟩
    have hEq := (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hseg_x).mp hmem
    exact hx_ne_w hEq.symm
  have hxs_ne_cpredc : cPred c ≠ cSucc x := by
    intro heq
    have hmem : cyc (cSucc x) ∈ WPred G cyc H := by
      have hcEq : cyc (cSucc x) = cyc (cPred c) := by rw [heq]
      rw [hcEq]
      exact mem_WPred.mpr ⟨c, hc, rfl⟩
    have hEq := (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hseg_xs).mp hmem
    exact hxs_ne_w hEq.symm
  have hW1 : WEnd G cyc H (cPred b) := ⟨b, hnext.att_b, rfl⟩
  have hW2 : WEnd G cyc H (cPred c) := ⟨c, hc, rfl⟩
  have B2' : Arc G cyc H (cyc (cSucc x)) (cyc (cPred c)) := by
    rw [hweq]
    exact B2
  have hOn := lemma2_WW hmax hconn hdisj (i1 := x) (i2 := cSucc x)
    (j1 := cPred b) (j2 := cPred c) rfl hW1 hW2
    hx_ne_w hxs_ne_w hx_ne_cpredc hxs_ne_cpredc (Ne.symm hcp_ne) B B2'
  have hseg_cpredc : OnOpen a b (cPred c) :=
    onOpen_of_onOpen_between hseg_xs hseg_w hxsd hOn
  have hmem_c : cyc (cPred c) ∈ WPred G cyc H := mem_WPred.mpr ⟨c, hc, rfl⟩
  exact hcp_ne ((mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hseg_cpredc).mp hmem_c)

/-- **Lemma 4 auxiliary (no arc from `x⁻` to `U \ {u_a}`).** If `x` is joined
to `u_a = cyc (cSucc a)` by an arc and `x⁻` is still strictly inside the segment,
then there is no arc from `x⁻` to any other successor of an attachment. -/
lemma no_arc_pred_to_USucc_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    {x : Fin L} (hx1 : 3 ≤ fdist a x) (hx2 : fdist a x < fdist a b)
    (B : Arc G cyc H (cyc x) (cyc (cSucc a)))
    {u : V} (hu : u ∈ USucc G cyc H) (hune : u ≠ cyc (cSucc a)) :
    Arc G cyc H (cyc (cPred x)) u → False := by
  intro B2
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hd_lt : fdist a b < L := fdist_lt a b
  have hdx_pos : 0 < fdist a x := by omega
  have hax : a ≠ x := by
    intro hEq
    subst x
    rw [fdist_eq_zero_iff.mpr rfl] at hdx_pos
    omega
  have hx'_pos : fdist a (cPred x) = fdist a x - 1 := by
    simpa [pos] using pos_cPred_of_ne (base := a) (a := x) hax
  have hu_pos : fdist a (cSucc a) = 1 := by
    simpa [pos] using pos_cSucc_self hL a
  have hxseg_pos : 0 < fdist a (cPred x) := by omega
  have hxseg_lt : fdist a (cPred x) < fdist a b := by omega
  have hseg_x' : OnOpen a b (cPred x) := ⟨hxseg_pos, hxseg_lt⟩
  rw [mem_USucc] at hu
  obtain ⟨c, hc, hueq⟩ := hu
  have hca : c ≠ a := by
    intro hEq
    apply hune
    rw [← hueq, hEq]
  have hp_gt : fdist a b < fdist a (cSucc c) :=
    pos_succ_att_gt hmax hconn hdisj hnext hc hca
  have hp_lt : fdist a (cSucc c) < L := fdist_lt a (cSucc c)
  have h_i1j1 : cSucc c ≠ cPred x := by
    intro heq
    have hf : fdist a (cSucc c) = fdist a (cPred x) := by rw [heq]
    omega
  have h_j1i2 : cSucc c ≠ x := by
    intro heq
    have hf : fdist a (cSucc c) = fdist a x := by rw [heq]
    omega
  have h_i1j2 : cSucc a ≠ cPred x := by
    intro heq
    have hf : fdist a (cSucc a) = fdist a (cPred x) := by rw [heq]
    omega
  have h_j2i2 : cSucc a ≠ x := by
    intro heq
    have hf : fdist a (cSucc a) = fdist a x := by rw [heq]
    omega
  have h_j12 : cSucc c ≠ cSucc a := by
    intro heq
    exact hca (cSucc_injective heq)
  have hU1 : UEnd G cyc H (cSucc c) := ⟨c, hc, rfl⟩
  have hU2 : UEnd G cyc H (cSucc a) := ⟨a, hnext.att_a, rfl⟩
  have B2' : Arc G cyc H (cyc (cPred x)) (cyc (cSucc c)) := by
    rw [hueq]
    exact B2
  have hOn := lemma2_UU hmax hconn hdisj (i1 := cPred x) (i2 := x)
    (j1 := cSucc c) (j2 := cSucc a) (cSucc_cPred x).symm hU1 hU2
    h_i1j1 h_j1i2 h_i1j2 h_j2i2 h_j12 B2' B
  have hdx_le : fdist a x ≤ fdist a (cSucc c) := le_of_lt (by omega)
  have hu_pos' : pos a (cSucc a) = 1 := by simpa [pos] using hu_pos
  have hfd_u : fdist x (cSucc a) = L - fdist a x + 1 := by
    have hlt : pos a (cSucc a) < pos a x := by
      have hfdlt : fdist a (cSucc a) < fdist a x := by omega
      simpa [pos] using hfdlt
    rw [fdist_eq_wrap_of_pos_gt a x (cSucc a) hlt, hu_pos']
    simp [pos]
  have hfd_c : fdist x (cSucc c) = fdist a (cSucc c) - fdist a x :=
    fdist_eq_sub_of_pos_le a x (cSucc c) hdx_le
  unfold OnOpen at hOn
  rw [hfd_u, hfd_c] at hOn
  omega

/-- `cPred` commutes with one iterate of `next`. -/
lemma cPred_next_iter {L : ℕ} (a : Fin L) {q : ℕ} (hq : 1 ≤ q) :
    cPred ((next^[q]) a) = (next^[q - 1]) a := by
  apply cSucc_injective
  rw [cSucc_cPred]
  have hstep : (next^[q]) a = next ((next^[q - 1]) a) := by
    have hq' : q = (q - 1).succ := by omega
    conv_lhs => rw [hq']
    exact Function.iterate_succ_apply' next (q - 1) a
  rw [hstep]
  exact (cSucc_eq_next ((next^[q - 1]) a)).symm

/-- Forward induction step for Lemma 4(4): if `x` on `C[u_a, w_b)` is joined to
`w_b = cPred b` by an arc and `x⁺` remains strictly inside the segment, then
`x⁺` is adjacent to `w_b`. -/
lemma adj_next_of_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q + 2 < fdist a b)
    (B : Arc G cyc H (cyc ((next^[q]) a)) (cyc (cPred b))) :
    G.Adj (cyc ((next^[q + 1]) a)) (cyc (cPred b)) := by
  classical
  set x : Fin L := (next^[q]) a
  set zIdx : Fin L := (next^[q + 1]) a
  set d : ℕ := fdist a b
  have hdlt : d < L := fdist_lt a b
  have hq_lt : q < L := by omega
  have hz_lt : q + 1 < L := by omega
  have hfd_x : fdist a x = q := fdist_next_iter a hq_lt
  have hfd_z : fdist a zIdx = q + 1 := fdist_next_iter a hz_lt
  have hcs : cSucc x = zIdx := by
    dsimp [x, zIdx]
    rw [cSucc_eq_next]
    exact (Function.iterate_succ_apply' next q a).symm
  have hseg_z : OnOpen a b zIdx := by
    unfold OnOpen
    rw [hfd_z]
    omega
  have hseg_x : OnOpen a b x := by
    unfold OnOpen
    rw [hfd_x]
    omega
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hwpos : fdist a (cPred b) = d - 1 := by
    simpa [d, pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hz_notW : cyc zIdx ∉ WPred G cyc H := by
    intro hmem
    have hEq := (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hseg_z).mp hmem
    have hf : fdist a zIdx = fdist a (cPred b) := by rw [hEq]
    omega
  obtain ⟨h, hhH, _⟩ := hnext.att_a
  have hnotatt_z : ¬ AttIdx G cyc H zIdx := hnext.not_att_of_onOpen hseg_z
  have hno_hz : ¬ G.Adj h (cyc zIdx) := by
    intro hadj
    exact hnotatt_z ⟨h, hhH, hadj.symm⟩
  have hW_indep : G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hh_notW : h ∉ WPred G cyc H := by
    intro hmem
    rw [mem_WPred] at hmem
    obtain ⟨c, _, hceq⟩ := hmem
    exact hdisj h hhH (cPred c) hceq.symm
  have hno_hW : ∀ w ∈ WPred G cyc H, ¬ G.Adj h w :=
    fun w hw => H_no_adj_WPred hmax hconn hdisj hhH hw
  by_contra hnotadj
  have hno_zW : ∀ w ∈ WPred G cyc H, ¬ G.Adj (cyc zIdx) w := by
    intro w hw hadj
    by_cases hweq : w = cyc (cPred b)
    · rw [hweq] at hadj
      exact hnotadj hadj
    · have hadj' : G.Adj (cyc (cSucc x)) w := by
        rw [hcs]
        exact hadj
      exact no_arc_succ_to_WPred_other hmax hconn hdisj hnext
        (by omega) (by omega) B hw hweq (Arc.of_adj hadj')
  have hS_indep : G.IsIndepSet
      ((insert (cyc zIdx) (insert h (WPred G cyc H)) : Finset V) : Set V) :=
    isIndepSet_insert_insert_of hW_indep hh_notW hz_notW
      (hdisj h hhH zIdx) hno_hW hno_zW hno_hz
  have hz_ne_h : cyc zIdx ≠ h := (hdisj h hhH zIdx).symm
  have hcardS : (insert (cyc zIdx) (insert h (WPred G cyc H))).card =
      (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hz_ne_h, hz_notW⟩)]
    rw [Finset.card_insert_of_notMem hh_notW]
    rw [card_WPred_eq_AttSet hcyc]
  have hle := halpha (insert (cyc zIdx) (insert h (WPred G cyc H))) hS_indep
  omega

/-- Backward induction step for Lemma 4(4): mirror of `adj_next_of_arc`. -/
lemma adj_pred_of_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {q : ℕ} (hq1 : 3 ≤ q) (hq2 : q < fdist a b)
    (B : Arc G cyc H (cyc ((next^[q]) a)) (cyc (cSucc a))) :
    G.Adj (cyc ((next^[q - 1]) a)) (cyc (cSucc a)) := by
  classical
  set x : Fin L := (next^[q]) a
  set yIdx : Fin L := (next^[q - 1]) a
  set d : ℕ := fdist a b
  have hdlt : d < L := fdist_lt a b
  have hq_lt : q < L := by omega
  have hqm1_lt : q - 1 < L := by omega
  have hfd_x : fdist a x = q := fdist_next_iter a hq_lt
  have hfd_y : fdist a yIdx = q - 1 := by
    dsimp [yIdx]
    exact fdist_next_iter a hqm1_lt
  have hpred_eq : cPred x = yIdx := by
    dsimp [x, yIdx]
    exact cPred_next_iter a (by omega)
  have hseg_y : OnOpen a b yIdx := by
    unfold OnOpen
    rw [hfd_y]
    omega
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hy_notU : cyc yIdx ∉ USucc G cyc H := by
    intro hmem
    have hEq := (mem_USucc_iff_of_InSeg hcyc hmax hconn hdisj hnext hseg_y).mp hmem
    have hf : fdist a yIdx = fdist a (cSucc a) := by rw [hEq]
    have h1 : fdist a (cSucc a) = 1 := by
      simpa [pos] using pos_cSucc_self hmax.1.1 a
    omega
  obtain ⟨h, hhH, _⟩ := hnext.att_a
  have hnotatt_y : ¬ AttIdx G cyc H yIdx := hnext.not_att_of_onOpen hseg_y
  have hno_hy : ¬ G.Adj h (cyc yIdx) := by
    intro hadj
    exact hnotatt_y ⟨h, hhH, hadj.symm⟩
  have hU_indep : G.IsIndepSet ((USucc G cyc H : Finset V) : Set V) :=
    comp_U_indep hmax hconn hdisj
  have hh_notU : h ∉ USucc G cyc H := by
    intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨c, _, hceq⟩ := hmem
    exact hdisj h hhH (cSucc c) hceq.symm
  have hno_hU : ∀ u ∈ USucc G cyc H, ¬ G.Adj h u :=
    fun u hu => H_no_adj_USucc hmax hconn hdisj hhH hu
  by_contra hnotadj
  have hno_yU : ∀ u ∈ USucc G cyc H, ¬ G.Adj (cyc yIdx) u := by
    intro u hu hadj
    by_cases hueq : u = cyc (cSucc a)
    · rw [hueq] at hadj
      exact hnotadj hadj
    · have hadj' : G.Adj (cyc (cPred x)) u := by
        rw [hpred_eq]
        exact hadj
      exact no_arc_pred_to_USucc_other hmax hconn hdisj hnext
        (by omega) (by omega) B hu hueq (Arc.of_adj hadj')
  have hS_indep : G.IsIndepSet
      ((insert (cyc yIdx) (insert h (USucc G cyc H)) : Finset V) : Set V) :=
    isIndepSet_insert_insert_of hU_indep hh_notU hy_notU
      (hdisj h hhH yIdx) hno_hU hno_yU hno_hy
  have hy_ne_h : cyc yIdx ≠ h := (hdisj h hhH yIdx).symm
  have hcardS : (insert (cyc yIdx) (insert h (USucc G cyc H))).card =
      (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hy_ne_h, hy_notU⟩)]
    rw [Finset.card_insert_of_notMem hh_notU]
    rw [card_USucc_eq_AttSet hcyc]
  have hle := halpha (insert (cyc yIdx) (insert h (USucc G cyc H))) hS_indep
  omega

/-- **Lemma 4(4), forward half:** if `u_a = cyc (cSucc a)` is joined to
`w_b = cyc (cPred b)` by an arc, then every strict interior vertex of the
segment `L_1 = C[u_a, w_b]` is adjacent to `w_b`. -/
lemma inner_adj_wPred_of_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc t) (cyc (cPred b)) := by
  set d : ℕ := fdist a b
  have hd : 4 ≤ d := ht.1
  have hp1 : 2 ≤ fdist a t := ht.2.1
  have hp2 : fdist a t + 2 ≤ d := ht.2.2
  have harc : ∀ m, m ≤ d - 4 → Arc G cyc H (cyc ((next^[1 + m]) a)) (cyc (cPred b)) := by
    intro m hm
    induction m with
    | zero =>
        have h0 : (next^[1 + 0]) a = cSucc a := by
          rw [show 1 + 0 = 1 by omega, Function.iterate_one, cSucc_eq_next]
        rw [h0]
        exact B0
    | succ m ih =>
        have hm' : m ≤ d - 4 := by omega
        have hprev := ih hm'
        have hq1 : 1 ≤ 1 + m := by omega
        have hq2 : (1 + m) + 2 < d := by omega
        have hadj := adj_next_of_arc hmax hconn hdisj hnext halpha hq1 hq2 hprev
        have heq : (1 + m) + 1 = 1 + (m + 1) := by omega
        rw [heq] at hadj
        exact Arc.of_adj hadj
  set p : ℕ := fdist a t
  have hm : p - 2 ≤ d - 4 := by omega
  have harc_prev := harc (p - 2) hm
  have hidx : 1 + (p - 2) = p - 1 := by omega
  rw [hidx] at harc_prev
  have hq1 : 1 ≤ p - 1 := by omega
  have hq2 : (p - 1) + 2 < d := by omega
  have hadj := adj_next_of_arc hmax hconn hdisj hnext halpha hq1 hq2 harc_prev
  have hidx2 : (p - 1) + 1 = p := by omega
  rw [hidx2] at hadj
  have hiter : (next^[p]) a = t := next_iter_fdist a t
  rw [hiter] at hadj
  exact hadj

/-- **Lemma 4(4), backward half:** every strict interior vertex of the segment
`L_1 = C[u_a, w_b]` is adjacent to `u_a = cyc (cSucc a)`. -/
lemma inner_adj_USucc_of_arc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc t) (cyc (cSucc a)) := by
  set d : ℕ := fdist a b
  have hd : 4 ≤ d := ht.1
  have hp1 : 2 ≤ fdist a t := ht.2.1
  have hp2 : fdist a t + 2 ≤ d := ht.2.2
  have hdlt : d < L := fdist_lt a b
  have hwpos : fdist a (cPred b) = d - 1 := by
    simpa [d, pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hbase_idx : (next^[d - 1]) a = cPred b := by
    calc (next^[d - 1]) a = (next^[fdist a (cPred b)]) a := by rw [hwpos]
      _ = cPred b := next_iter_fdist a (cPred b)
  have hbase : Arc G cyc H (cyc ((next^[d - 1]) a)) (cyc (cSucc a)) := by
    rw [hbase_idx]
    exact B0.symm
  have harc : ∀ m, m ≤ d - 4 → Arc G cyc H (cyc ((next^[d - 1 - m]) a)) (cyc (cSucc a)) := by
    intro m hm
    induction m with
    | zero =>
        have h0 : d - 1 - 0 = d - 1 := by omega
        rw [h0]
        exact hbase
    | succ m ih =>
        have hm' : m ≤ d - 4 := by omega
        have hprev := ih hm'
        have hq1 : 3 ≤ d - 1 - m := by omega
        have hq2 : d - 1 - m < d := by omega
        have hadj := adj_pred_of_arc hmax hconn hdisj hnext halpha hq1 hq2 hprev
        have hpredr : d - 1 - m - 1 = d - 1 - (m + 1) := by omega
        rw [hpredr] at hadj
        exact Arc.of_adj hadj
  set p : ℕ := fdist a t
  have hm : d - p - 2 ≤ d - 4 := by omega
  have harc_x := harc (d - p - 2) hm
  have hidx : d - 1 - (d - p - 2) = p + 1 := by omega
  rw [hidx] at harc_x
  have hq1 : 3 ≤ p + 1 := by omega
  have hq2 : p + 1 < d := by omega
  have hadj := adj_pred_of_arc hmax hconn hdisj hnext halpha hq1 hq2 harc_x
  rw [show p + 1 - 1 = p by omega, next_iter_fdist] at hadj
  exact hadj

/-- No arc from a strict interior vertex of `L_1` to `W \ {w_b}`. -/
lemma no_arc_inner_to_WPred_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x)
    {w : V} (hw : w ∈ WPred G cyc H) (hwne : w ≠ cyc (cPred b)) :
    Arc G cyc H (cyc x) w → False := by
  intro B2
  set d : ℕ := fdist a b
  have hd : 4 ≤ d := hx.1
  have hpx : 2 ≤ fdist a x := hx.2.1
  have hpx2 : fdist a x + 2 ≤ d := hx.2.2
  have hdlt : d < L := fdist_lt a b
  have hx_ne_a : x ≠ a := hx.ne_zero
  have hax : a ≠ x := hx_ne_a.symm
  have hpred_pos : fdist a (cPred x) = fdist a x - 1 := by
    simpa [d, pos] using pos_cPred_of_ne (base := a) (a := x) hax
  have hcs_pred : cSucc (cPred x) = x := cSucc_cPred x
  -- predecessor of `x` has an arc to `w_b`
  have hBpred : Arc G cyc H (cyc (cPred x)) (cyc (cPred b)) := by
    by_cases hfirst : fdist a x = 2
    · have hpred_eq : cPred x = cSucc a := by
        apply pos_injective a
        have h1 : fdist a (cPred x) = 1 := by omega
        have h2 : fdist a (cSucc a) = 1 := by
          simpa [pos] using pos_cSucc_self hmax.1.1 a
        simpa [pos] using h1.trans h2.symm
      rw [hpred_eq]
      exact B0
    · have hin : InInner a b (cPred x) := by
        refine ⟨hd, ?_, ?_⟩
        · rw [hpred_pos]; omega
        · rw [hpred_pos]; omega
      exact Arc.of_adj (inner_adj_wPred_of_arc hmax hconn hdisj hnext halpha B0 hin)
  have hf1 : 1 ≤ fdist a (cPred x) := by omega
  have hf2 : fdist a (cPred x) + 2 < fdist a b := by omega
  have B2' : Arc G cyc H (cyc (cSucc (cPred x))) w := by
    rwa [hcs_pred]
  exact no_arc_succ_to_WPred_other hmax hconn hdisj hnext hf1 hf2 hBpred hw hwne B2'

/-- No arc from a strict interior vertex of `L_1` to `U \ {u_a}`. -/
lemma no_arc_inner_to_USucc_other {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x : Fin L} (hx : InInner a b x)
    {u : V} (hu : u ∈ USucc G cyc H) (hune : u ≠ cyc (cSucc a)) :
    Arc G cyc H (cyc x) u → False := by
  intro B2
  set d : ℕ := fdist a b
  have hd : 4 ≤ d := hx.1
  have hpx : 2 ≤ fdist a x := hx.2.1
  have hpx2 : fdist a x + 2 ≤ d := hx.2.2
  have hdlt : d < L := fdist_lt a b
  have hcs_ne_a : cSucc x ≠ a := by
    intro hEq
    have hx_eq : x = cPred a := by
      have hc := congrArg cPred hEq
      simpa [cPred_cSucc] using hc
    have hpos_pred : fdist a (cPred a) = L - 1 :=
      pos_eq_pred_of_cSucc_eq_base hmax.1.1 (cSucc_cPred a)
    have hfx : fdist a x = L - 1 := by rw [hx_eq]; exact hpos_pred
    omega
  have hsucc_gt : fdist a (cSucc x) = fdist a x + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := a) (a := x) hcs_ne_a
  have hwpos : fdist a (cPred b) = d - 1 := by
    simpa [d, pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
  have hBsucc : Arc G cyc H (cyc (cSucc x)) (cyc (cSucc a)) := by
    by_cases hlast : fdist a x + 1 = d - 1
    · have hy_eq : cSucc x = cPred b := by
        apply pos_injective a
        have hpos_eq : fdist a (cSucc x) = fdist a (cPred b) := by
          rw [hsucc_gt, hwpos]
          exact hlast
        simpa [pos] using hpos_eq
      rw [hy_eq]
      exact B0.symm
    · have hin : InInner a b (cSucc x) := by
        refine ⟨hd, ?_, ?_⟩ <;> omega
      exact Arc.of_adj (inner_adj_USucc_of_arc hmax hconn hdisj hnext halpha B0 hin)
  have hq1 : 3 ≤ fdist a (cSucc x) := by rw [hsucc_gt]; omega
  have hq2 : fdist a (cSucc x) < d := by rw [hsucc_gt]; omega
  have B2' : Arc G cyc H (cyc (cPred (cSucc x))) u := by
    rwa [cPred_cSucc]
  exact no_arc_pred_to_USucc_other hmax hconn hdisj hnext hq1 hq2 hBsucc hu hune B2'

/-- **Lemma 4(4)** (component arc version): if `u_a = cyc (cSucc a)` is joined
to `w_b = cyc (cPred b)` by an arc, then both `u_a` and `w_b` are adjacent to
every strict interior vertex of the segment `L_1 = C[u_a, w_b]`. -/
theorem lemma4_4 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {t : Fin L} (ht : InInner a b t) :
    G.Adj (cyc t) (cyc (cPred b)) ∧ G.Adj (cyc t) (cyc (cSucc a)) :=
  ⟨inner_adj_wPred_of_arc hmax hconn hdisj hnext halpha B0 ht,
   inner_adj_USucc_of_arc hmax hconn hdisj hnext halpha B0 ht⟩

/-- **Lemma 4(5)** (component arc version): the strict interior vertices of the
segment `L_1 = C[u_a, w_b]` form a clique. -/
theorem lemma4_5 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b : Fin L} (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (B0 : Arc G cyc H (cyc (cSucc a)) (cyc (cPred b)))
    {x y : Fin L} (hx : InInner a b x) (hy : InInner a b y) (hxy : x ≠ y) :
    G.Adj (cyc x) (cyc y) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  obtain ⟨h, hhH, _⟩ := hnext.att_a
  set W := WPred G cyc H
  set w1 : V := cyc (cPred b)
  have hw1_mem : w1 ∈ W := mem_WPred.mpr ⟨b, hnext.att_b, rfl⟩
  set Wm : Finset V := W.erase w1
  have hW_indep : G.IsIndepSet ((W : Finset V) : Set V) :=
    comp_W_indep hmax hconn hdisj
  have hWm_indep : G.IsIndepSet ((Wm : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    exact hW_indep (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hne hadj
  have hh_notW : h ∉ W := by
    intro hmem
    rw [mem_WPred] at hmem
    obtain ⟨c, _, hceq⟩ := hmem
    exact hdisj h hhH (cPred c) hceq.symm
  have hh_notWm : h ∉ Wm := fun hm => hh_notW (Finset.mem_of_mem_erase hm)
  have hx_notW : cyc x ∉ W := by
    intro hmem
    have hEq := (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hx.onOpen).mp hmem
    have hf1 := hx.2.1
    have hf2 := hx.2.2
    have hwpos : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have : fdist a x = fdist a (cPred b) := by rw [hEq]
    omega
  have hy_notW : cyc y ∉ W := by
    intro hmem
    have hEq := (mem_WPred_iff_of_InSeg hcyc hmax hconn hdisj hnext hy.onOpen).mp hmem
    have hf1 := hy.2.1
    have hf2 := hy.2.2
    have hwpos : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hnext.ne
    have : fdist a y = fdist a (cPred b) := by rw [hEq]
    omega
  have hx_notWm : cyc x ∉ Wm := fun hm => hx_notW (Finset.mem_of_mem_erase hm)
  have hy_notWm : cyc y ∉ Wm := fun hm => hy_notW (Finset.mem_of_mem_erase hm)
  have hy_not_x : cyc y ≠ cyc x := fun he => hxy (hcyc he).symm
  have hx_not_y : cyc x ≠ cyc y := fun he => hxy (hcyc he)
  have hx_not_h : cyc x ≠ h := (hdisj h hhH x).symm
  have hy_not_h : cyc y ≠ h := (hdisj h hhH y).symm
  have h_yx : cyc y ≠ cyc x := hy_not_x
  have hh_noWm : ∀ w ∈ Wm, ¬ G.Adj h w :=
    fun w hw => H_no_adj_WPred hmax hconn hdisj hhH (Finset.mem_of_mem_erase hw)
  have hx_noWm : ∀ w ∈ Wm, ¬ G.Adj (cyc x) w := by
    intro w hw hadj
    have hwW : w ∈ W := Finset.mem_of_mem_erase hw
    have hwne : w ≠ w1 := (Finset.mem_erase.mp hw).1
    exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hx hwW hwne
      (Arc.of_adj hadj)
  have hy_noWm : ∀ w ∈ Wm, ¬ G.Adj (cyc y) w := by
    intro w hw hadj
    have hwW : w ∈ W := Finset.mem_of_mem_erase hw
    have hwne : w ≠ w1 := (Finset.mem_erase.mp hw).1
    exact no_arc_inner_to_WPred_other hmax hconn hdisj hnext halpha B0 hy hwW hwne
      (Arc.of_adj hadj)
  have hnotatt_x : ¬ AttIdx G cyc H x := hnext.not_att_of_onOpen hx.onOpen
  have hnotatt_y : ¬ AttIdx G cyc H y := hnext.not_att_of_onOpen hy.onOpen
  have hh_nox : ¬ G.Adj h (cyc x) := by
    intro hadj
    exact hnotatt_x ⟨h, hhH, hadj.symm⟩
  have hh_noy : ¬ G.Adj h (cyc y) := by
    intro hadj
    exact hnotatt_y ⟨h, hhH, hadj.symm⟩
  have hSh_indep : G.IsIndepSet ((insert h Wm : Finset V) : Set V) :=
    isIndepSet_insert_of_no_adj hWm_indep hh_noWm
  have hno_yh : ∀ w ∈ (insert h Wm : Finset V), ¬ G.Adj (cyc y) w := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact fun hadj => hh_noy hadj.symm
    · exact hy_noWm w hw
  have hno_xh : ∀ w ∈ (insert h Wm : Finset V), ¬ G.Adj (cyc x) w := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact fun hadj => hh_nox hadj.symm
    · exact hx_noWm w hw
  have hx_notS1 : cyc x ∉ (insert h Wm : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hx_not_h, hx_notWm⟩
  have hy_notS1 : cyc y ∉ (insert h Wm : Finset V) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hy_not_h, hy_notWm⟩
  by_contra hnotadj
  have hno_xy : ¬ G.Adj (cyc y) (cyc x) := fun hadj => hnotadj hadj.symm
  have hS_indep : G.IsIndepSet
      ((insert (cyc x) (insert (cyc y) (insert h Wm)) : Finset V) : Set V) :=
    isIndepSet_insert_insert_of hSh_indep hy_notS1 hx_notS1
      hy_not_x hno_yh hno_xh hno_xy
  have h1 : cyc x ∉ insert (cyc y) (insert h Wm) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hx_not_y, hx_not_h, hx_notWm⟩
  have h2 : cyc y ∉ insert h Wm := hy_notS1
  have h3 : h ∉ Wm := hh_notWm
  have hcardS : (insert (cyc x) (insert (cyc y) (insert h Wm))).card =
      (AttSet G cyc H).card + 2 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3]
    have hcardWm : Wm.card = (AttSet G cyc H).card - 1 := by
      dsimp [Wm, W]
      rw [Finset.card_erase_of_mem hw1_mem, card_WPred_eq_AttSet hcyc]
    have hApos : 0 < (AttSet G cyc H).card := by
      have haA : a ∈ AttSet G cyc H := mem_AttSet.mpr hnext.att_a
      exact Finset.card_pos.mpr ⟨a, haA⟩
    omega
  have hle := halpha (insert (cyc x) (insert (cyc y) (insert h Wm))) hS_indep
  omega

end ProofGen.Conjecture199.BJCompLemma4
