import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJCompRegime
import ProofGen.Conjecture199.Conjecture199BJArcLemma2

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Segments (Module #46)

Foundational cyclic-order infrastructure for the component-level Bigalke–Jung
Satz 3 chain.  For a longest cycle `cyc` and a connected off-cycle component `H`:

- `AttSet G cyc H`: the finset of attachment indices of `H`;
- `WPred G cyc H`: the predecessors of attachments (the paper's set `W`);
- `WPred_card`, `comp_W_indep`: `W` has the same cardinality as the attachment
  set and is independent (mirror of `USucc` / `comp_U_indep`);
- `IsNextAtt G cyc H a b`: `b` is the first attachment after `a` in the cyclic
  order of `cyc`;
- `InSeg` / `InInner`: membership in the paper's segment `L_a = C(u_a,w_a)` and
  its strict interior `C(u_a,w_a)`;
- `mem_USucc_iff_of_InSeg`, `mem_WPred_iff_of_InSeg`: inside a segment, the only
  `U`-vertex is its first vertex `u_a` and the only `W`-vertex is its last vertex
  `w_a = cPred b`.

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

namespace ProofGen.Conjecture199.BJCompSegments

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompLemma1
open ProofGen.Conjecture199.BJArcLemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Attachment set and the predecessor set `W` -/

/-- The finset of attachment indices of the component `H` on `cyc`. -/
noncomputable def AttSet (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i => AttIdx G cyc H i)

lemma mem_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {i : Fin L} : i ∈ AttSet G cyc H ↔ AttIdx G cyc H i := by
  classical
  simp [AttSet]

lemma attIdx_iff_mem_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {i : Fin L} : AttIdx G cyc H i ↔ i ∈ AttSet G cyc H :=
  (mem_AttSet).symm

/-- The set `W` of predecessors of attachments of `H`. -/
noncomputable def WPred (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) : Finset V :=
  (AttSet G cyc H).image (fun i => cyc (cPred i))

lemma mem_WPred {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {v : V} : v ∈ WPred G cyc H ↔ ∃ i : Fin L, AttIdx G cyc H i ∧ cyc (cPred i) = v := by
  classical
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i, mem_AttSet.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, mem_AttSet.mpr hi, rfl⟩

lemma card_USucc_eq_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (hcyc : Function.Injective cyc) :
    (USucc G cyc H).card = (AttSet G cyc H).card := by
  classical
  have hfilter : (Finset.univ.filter (fun i : Fin L => AttIdx G cyc H i)) =
      AttSet G cyc H := by
    ext i
    simp [AttSet]
  dsimp [USucc]
  rw [hfilter]
  rw [Finset.card_image_of_injective _ (fun a b hab => cSucc_injective (hcyc hab))]

lemma card_WPred_eq_AttSet {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} (hcyc : Function.Injective cyc) :
    (WPred G cyc H).card = (AttSet G cyc H).card := by
  classical
  dsimp [WPred]
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    have h := hcyc hab
    have := congrArg cSucc h
    simpa only [cSucc_cPred] using this)]

/-- Reversing a cycle: index reflection `i ↦ L - 1 - i`. -/
def revIdx {L : ℕ} (i : Fin L) : Fin L :=
  ⟨L - 1 - i.val, by have := i.isLt; omega⟩

lemma revIdx_involutive {L : ℕ} (i : Fin L) : revIdx (revIdx i) = i := by
  apply Fin.ext
  simp only [revIdx]
  have := i.isLt
  omega

lemma revIdx_injective {L : ℕ} : Function.Injective (@revIdx L) := by
  intro a b hab
  have ha := revIdx_involutive a
  have hb := revIdx_involutive b
  rw [← ha, ← hb, hab]

lemma cSucc_revIdx {L : ℕ} (i : Fin L) : cSucc (revIdx i) = revIdx (cPred i) := by
  apply Fin.ext
  have hi := i.isLt
  change ((L - 1 - i.val + 1) % L) = L - 1 - ((i.val + L - 1) % L)
  by_cases h0 : i.val = 0
  · rw [h0, Nat.sub_zero, show L - 1 + 1 = L by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    omega
  · have hL1 : L - 1 - i.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hL1]
    rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < L)]
    omega

lemma revIdx_cSucc {L : ℕ} (k : Fin L) : revIdx (cSucc k) = cPred (revIdx k) := by
  have h := cSucc_revIdx (revIdx k)
  rw [revIdx_involutive] at h
  have := congrArg revIdx h
  simpa only [revIdx_involutive] using this

/-- `W` is independent: mirror of `comp_U_indep` via reversing the longest cycle. -/
theorem comp_W_indep {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) :
    G.IsIndepSet ((WPred G cyc H : Finset V) : Set V) := by
  classical
  intro u hu v hv hne huv
  simp only [Finset.mem_coe] at hu hv
  rw [mem_WPred] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hij : i ≠ j := by
    intro h
    subst h
    exact hne (by simp)
  let cycR : Fin L → V := fun k => cyc (revIdx k)
  have hmaxR : IsLongestCycle G L cycR := by
    refine ⟨?_, hmax.2⟩
    obtain ⟨hL, hinj, hadj⟩ := hmax.1
    refine ⟨hL, hinj.comp revIdx_injective, fun k => ?_⟩
    dsimp [cycR]
    rw [revIdx_cSucc]
    have h := hadj (cPred (revIdx k))
    rw [cSucc_cPred] at h
    exact h.symm
  have hdisjR : ∀ x ∈ H, ∀ k : Fin L, x ≠ cycR k := by
    intro x hx k hk
    exact hdisj x hx (revIdx k) hk
  have hiR : AttIdx G cycR H (revIdx i) := by
    rcases hi with ⟨x, hxH, hxa⟩
    refine ⟨x, hxH, ?_⟩
    dsimp [cycR]
    rw [revIdx_involutive]
    exact hxa
  have hjR : AttIdx G cycR H (revIdx j) := by
    rcases hj with ⟨x, hxH, hxa⟩
    refine ⟨x, hxH, ?_⟩
    dsimp [cycR]
    rw [revIdx_involutive]
    exact hxa
  have hneR : revIdx i ≠ revIdx j := fun h => hij (revIdx_injective h)
  have hadjR : G.Adj (cycR (cSucc (revIdx i))) (cycR (cSucc (revIdx j))) := by
    dsimp [cycR]
    rw [cSucc_revIdx, revIdx_involutive, cSucc_revIdx, revIdx_involutive]
    exact huv
  exact no_edge_between_succs_of_component hmaxR hconn hdisjR hneR hiR hjR hadjR

/-! ## The next attachment in cyclic order -/

/-- `b` is the first attachment of `H` strictly after `a` in the cyclic order
of `cyc`. -/
def IsNextAtt (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V) (H : Finset V)
    (a b : Fin L) : Prop :=
  AttIdx G cyc H a ∧ AttIdx G cyc H b ∧ a ≠ b ∧
    ∀ c : Fin L, AttIdx G cyc H c → c ≠ a → fdist a b ≤ fdist a c

lemma IsNextAtt.att_a {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (h : IsNextAtt G cyc H a b) : AttIdx G cyc H a := h.1

lemma IsNextAtt.att_b {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (h : IsNextAtt G cyc H a b) : AttIdx G cyc H b := h.2.1

lemma IsNextAtt.ne {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (h : IsNextAtt G cyc H a b) : a ≠ b := h.2.2.1

lemma IsNextAtt.min {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b c : Fin L} (h : IsNextAtt G cyc H a b) (hc : AttIdx G cyc H c) (hca : c ≠ a) :
    fdist a b ≤ fdist a c := h.2.2.2 c hc hca

lemma IsNextAtt.unique {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b b' : Fin L} (h : IsNextAtt G cyc H a b) (h' : IsNextAtt G cyc H a b') : b = b' := by
  have hle1 : fdist a b ≤ fdist a b' := h.min h'.att_b (h'.ne.symm)
  have hle2 : fdist a b' ≤ fdist a b := h'.min h.att_b (h.ne.symm)
  have hd : fdist a b = fdist a b' := le_antisymm hle1 hle2
  calc b = (next^[fdist a b]) a := (next_iter_fdist a b).symm
    _ = (next^[fdist a b']) a := by rw [hd]
    _ = b' := next_iter_fdist a b'

lemma exists_isNextAtt {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a : Fin L} (ha : AttIdx G cyc H a)
    (hex : ∃ c : Fin L, AttIdx G cyc H c ∧ c ≠ a) :
    ∃ b : Fin L, IsNextAtt G cyc H a b := by
  classical
  have hne : ((AttSet G cyc H).erase a).Nonempty := by
    obtain ⟨c, hc, hca⟩ := hex
    exact ⟨c, Finset.mem_erase.mpr ⟨hca, mem_AttSet.mpr hc⟩⟩
  obtain ⟨b, hb, hmin⟩ :=
    Finset.exists_min_image ((AttSet G cyc H).erase a) (fun c : Fin L => fdist a c) hne
  have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb_att : AttIdx G cyc H b := mem_AttSet.mp (Finset.mem_erase.mp hb).2
  refine ⟨b, ha, hb_att, hb_ne.symm, ?_⟩
  intro c hc hca
  exact hmin c (Finset.mem_erase.mpr ⟨hca, mem_AttSet.mpr hc⟩)

lemma IsNextAtt.fdist_pos {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (h : IsNextAtt G cyc H a b) : 0 < fdist a b :=
  fdist_pos_of_ne h.ne

/-- Consecutive attachments of one component cannot be adjacent on the cycle, so
the forward distance between them is at least `2`. -/
lemma IsNextAtt.fdist_ge_two {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b : Fin L} (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (h : IsNextAtt G cyc H a b) : 2 ≤ fdist a b := by
  have hpos := h.fdist_pos
  by_contra hlt
  have hd1 : fdist a b = 1 := by omega
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  have hb_succ : b = cSucc a := by
    have hnext : (next^[1]) a = b := by
      simpa [hd1] using next_iter_fdist a b
    have h1 : cSucc a = next a := cSucc_eq_next a
    exact hnext.symm.trans h1.symm
  exact false_of_att_consec hmax hconn hdisj h.att_a (by simpa [hb_succ] using h.att_b)

lemma IsNextAtt.not_att_of_pos {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {a b t : Fin L} (h : IsNextAtt G cyc H a b)
    (h0 : 0 < fdist a t) (hlt : fdist a t < fdist a b) : ¬ AttIdx G cyc H t := by
  intro ht
  have hta : t ≠ a := by
    intro hEq
    subst hEq
    rw [fdist_eq_zero_iff.mpr rfl] at h0
    omega
  have := h.min ht hta
  omega

lemma IsNextAtt.not_att_of_onOpen {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b t : Fin L} (h : IsNextAtt G cyc H a b)
    (ht : OnOpen a b t) : ¬ AttIdx G cyc H t :=
  h.not_att_of_pos ht.1 ht.2

/-- Inside the segment between consecutive attachments `a,b`, the only vertex of
`U` is `u_a = cyc (cSucc a)`. -/
lemma mem_USucc_iff_of_InSeg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b t : Fin L}
    (hcyc : Function.Injective cyc) (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (h : IsNextAtt G cyc H a b) (ht : OnOpen a b t) :
    cyc t ∈ USucc G cyc H ↔ t = cSucc a := by
  have hL : 3 ≤ L := hmax.1.1
  have hd2 : 2 ≤ fdist a b := h.fdist_ge_two hmax hconn hdisj
  have ht_pos : 0 < fdist a t := ht.1
  have ht_lt : fdist a t < fdist a b := ht.2
  constructor
  · intro hmem
    rw [mem_USucc] at hmem
    obtain ⟨c, hc, hceq⟩ := hmem
    have hct : cSucc c = t := hcyc hceq
    by_cases hca : c = a
    · rw [hca] at hct
      exact hct.symm
    · exfalso
      have hp_ge : fdist a b ≤ fdist a c := h.min hc hca
      by_cases hcs : cSucc c = a
      · have hta : t = a := by rw [← hct, hcs]
        rw [hta, fdist_eq_zero_iff.mpr rfl] at ht_pos
        omega
      · have hpos_succ : fdist a (cSucc c) = fdist a c + 1 := by
          simpa [pos] using pos_cSucc_of_ne (base := a) (a := c) hcs
        rw [hct] at hpos_succ
        omega
  · intro hteq
    rw [hteq]
    exact mem_USucc.mpr ⟨a, h.att_a, rfl⟩

/-- Inside the segment between consecutive attachments `a,b`, the only vertex of
`W` is `w_b = cyc (cPred b)`. -/
lemma mem_WPred_iff_of_InSeg {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b t : Fin L}
    (hcyc : Function.Injective cyc) (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (h : IsNextAtt G cyc H a b) (ht : OnOpen a b t) :
    cyc t ∈ WPred G cyc H ↔ t = cPred b := by
  have hL : 3 ≤ L := hmax.1.1
  have hd2 : 2 ≤ fdist a b := h.fdist_ge_two hmax hconn hdisj
  have ht_pos : 0 < fdist a t := ht.1
  have ht_lt : fdist a t < fdist a b := ht.2
  constructor
  · intro hmem
    rw [mem_WPred] at hmem
    obtain ⟨c, hc, hceq⟩ := hmem
    have hct : cPred c = t := hcyc hceq
    by_cases hcb : c = b
    · rw [hcb] at hct
      exact hct.symm
    · exfalso
      by_cases hca : c = a
      · subst c
        have hpos : fdist a (cPred a) = L - 1 := by
          exact pos_eq_pred_of_cSucc_eq_base hL (base := a) (a := cPred a)
            (by simpa using cSucc_cPred a)
        have hdlt : fdist a b < L := fdist_lt a b
        rw [hct] at hpos
        omega
      · have hp_ge : fdist a b ≤ fdist a c := h.min hc hca
        have hp_gt : fdist a b < fdist a c := by
          by_contra hle
          have hle' : fdist a c ≤ fdist a b := le_of_not_gt hle
          have heq : fdist a c = fdist a b := le_antisymm hle' hp_ge
          have hcb' : c = b := by
            calc c = (next^[fdist a c]) a := (next_iter_fdist a c).symm
              _ = (next^[fdist a b]) a := by rw [heq]
              _ = b := next_iter_fdist a b
          exact hcb hcb'
        have hpred_eq : fdist a (cPred c) = fdist a c - 1 := by
          simpa [pos] using pos_cPred_of_ne (base := a) (a := c) (Ne.symm hca)
        rw [hct] at hpred_eq
        omega
  · intro hteq
    rw [hteq]
    exact mem_WPred.mpr ⟨b, h.att_b, rfl⟩

/-- No inner vertex of the segment is an attachment. -/
lemma IsNextAtt.not_att_of_inner {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {a b t : Fin L} (h : IsNextAtt G cyc H a b)
    (ht : 1 < fdist a t) (ht' : fdist a t < fdist a b) : ¬ AttIdx G cyc H t :=
  h.not_att_of_onOpen ⟨by omega, ht'⟩

/-- The strict interior of a segment: vertices strictly between `u_a = cSucc a`
and `w_b = cPred b`, i.e. forward distance from `a` in `[2, d-2]`. -/
def InInner {L : ℕ} (a b t : Fin L) : Prop :=
  fdist a b ≥ 4 ∧ 2 ≤ fdist a t ∧ fdist a t + 2 ≤ fdist a b

lemma InInner.onOpen {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    OnOpen a b t := by
  have hd : 4 ≤ fdist a b := h.1
  have h2 : 2 ≤ fdist a t := h.2.1
  have h3 : fdist a t + 2 ≤ fdist a b := h.2.2
  refine ⟨by omega, by omega⟩

lemma InInner.pos_lt {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    fdist a t < fdist a b := by
  have h3 : fdist a t + 2 ≤ fdist a b := h.2.2
  omega

lemma InInner.ne_zero {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    t ≠ a := by
  intro hEq
  subst t
  have h2 : 2 ≤ fdist a a := h.2.1
  rw [fdist_eq_zero_iff.mpr rfl] at h2
  omega

lemma InInner.fdist_pos {L : ℕ} {a b t : Fin L} (h : InInner a b t) :
    0 < fdist a t := by
  have h2 : 2 ≤ fdist a t := h.2.1
  omega

lemma InInner.succ_inInner_or_w {L : ℕ} {a b t : Fin L}
    (h : InInner a b t) :
    InInner a b (cSucc t) ∨ cSucc t = cPred b := by
  have hd : 4 ≤ fdist a b := h.1
  have ht2 : 2 ≤ fdist a t := h.2.1
  have ht3 : fdist a t + 2 ≤ fdist a b := h.2.2
  have hdlt : fdist a b < L := fdist_lt a b
  have hL3 : 3 ≤ L := by omega
  have ht_ne_a : t ≠ a := h.ne_zero
  have hts_ne_a : cSucc t ≠ a := by
    intro hEq
    have ht_pred : t = cPred a := by
      have hc := congrArg cPred hEq
      simpa [cPred_cSucc] using hc
    have hpos : fdist a t = L - 1 := by
      rw [ht_pred]
      exact pos_eq_pred_of_cSucc_eq_base hL3 (cSucc_cPred a)
    omega
  have hpos_succ : fdist a (cSucc t) = fdist a t + 1 := by
    simpa [pos] using pos_cSucc_of_ne (base := a) (a := t) hts_ne_a
  have hab_ne : a ≠ b := by
    intro hEq
    subst b
    rw [fdist_eq_zero_iff.mpr rfl] at hd
    omega
  by_cases hlast : fdist a t + 1 = fdist a b - 1
  · right
    apply pos_injective a
    have hwpos : fdist a (cPred b) = fdist a b - 1 := by
      simpa [pos] using pos_cPred_of_ne (base := a) (a := b) hab_ne
    change fdist a (cSucc t) = fdist a (cPred b)
    rw [hpos_succ, hlast, hwpos]
  · left
    have hbetween : fdist a t + 1 < fdist a b - 1 := by omega
    refine ⟨hd, ?_, ?_⟩
    · rw [hpos_succ]; omega
    · rw [hpos_succ]; omega

end ProofGen.Conjecture199.BJCompSegments
