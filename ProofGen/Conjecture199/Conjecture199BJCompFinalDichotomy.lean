import ProofGen.Conjecture199.Conjecture199BJCompExc
import ProofGen.Conjecture199.Conjecture199BJFinalDichotomy
import ProofGen.Conjecture199.Conjecture199BJCompLemma4

/-!
# WOWII Conjecture 199 - component-level final dichotomy (Module #57)

Formalizes the final-dichotomy setup of Bigalke-Jung (1979) pp. 208-210 at the
component level, using `USucc` (`U`), `WPred` (`W`) and the first and second
segment successors `u_i`, `p_i`.

For a fixed cycle vertex `w` and off-cycle component `H`:

* `Astar G cyc H w` is the set of attachment indices `a` whose segment head
  `u_a = cyc (cSucc a)` is adjacent to `w`;
* `Ustar` is `U^* = {u_a : a in Astar}`;
* `Pstar` is `P^* = {p_a = u_a^+ : a in Astar}`.

Under `AlphaLe G (|AttSet| + 1)`, the set
`insert h (insert w (U \ U^*)) union P^*` of size `|U| + 2` cannot be
independent; because `w` is non-adjacent to `P^*`, one obtains either an edge
from `P^*` to `U \ U^*` (case `(beta)`) or an edge inside `P^*` (case `(alpha)`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompFinalDichotomy

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJFinalDichotomy
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Attachment indices `a` whose segment head `u_a = cyc (cSucc a)` is adjacent
to `w`. -/
noncomputable def Astar (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (w : V) : Finset (Fin L) := by
  classical
  exact (Finset.univ.filter (fun a : Fin L => AttIdx G cyc H a)).filter
    (fun a => G.Adj w (cyc (cSucc a)))

/-- `U^*`: the segment heads `u_a` adjacent to `w`. -/
noncomputable def Ustar (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (w : V) : Finset V :=
  (Astar G cyc H w).image (fun a => cyc (cSucc a))

/-- `P^*`: the successors `p_a = u_a^+` of the vertices of `U^*`. -/
noncomputable def Pstar (G : SimpleGraph V) {L : ℕ} (cyc : Fin L → V)
    (H : Finset V) (w : V) : Finset V :=
  (Astar G cyc H w).image (fun a => cyc (cSucc (cSucc a)))

lemma mem_Astar {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {w : V} {a : Fin L} :
    a ∈ Astar G cyc H w ↔ AttIdx G cyc H a ∧ G.Adj w (cyc (cSucc a)) := by
  classical
  simp [Astar]

lemma mem_Ustar {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {w u : V} :
    u ∈ Ustar G cyc H w ↔
      ∃ a : Fin L, AttIdx G cyc H a ∧ G.Adj w (cyc (cSucc a)) ∧
        cyc (cSucc a) = u := by
  classical
  constructor
  · intro hu
    rw [Ustar, Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨h1, h2⟩ := (mem_Astar).mp ha
    exact ⟨a, h1, h2, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩
    exact Finset.mem_image.mpr ⟨a, (mem_Astar).mpr ⟨h1, h2⟩, rfl⟩

lemma mem_Pstar {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    {w p : V} :
    p ∈ Pstar G cyc H w ↔
      ∃ a : Fin L, AttIdx G cyc H a ∧ G.Adj w (cyc (cSucc a)) ∧
        cyc (cSucc (cSucc a)) = p := by
  classical
  constructor
  · intro hp
    rw [Pstar, Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := (mem_Astar).mp ha
    exact ⟨a, h1, h2, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩
    exact Finset.mem_image.mpr ⟨a, (mem_Astar).mpr ⟨h1, h2⟩, rfl⟩

lemma Ustar_subset_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {w : V} :
    Ustar G cyc H w ⊆ USucc G cyc H := by
  intro u hu
  obtain ⟨a, ha, _, rfl⟩ := (mem_Ustar).mp hu
  exact (mem_USucc).mpr ⟨a, ha, rfl⟩

lemma mem_Ustar_iff {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {w u : V} :
    u ∈ Ustar G cyc H w ↔ u ∈ USucc G cyc H ∧ G.Adj w u := by
  constructor
  · intro hu
    obtain ⟨a, ha, hadj, rfl⟩ := (mem_Ustar).mp hu
    exact ⟨(mem_USucc).mpr ⟨a, ha, rfl⟩, hadj⟩
  · rintro ⟨huU, hadj⟩
    obtain ⟨a, ha, rfl⟩ := (mem_USucc).mp huU
    exact (mem_Ustar).mpr ⟨a, ha, hadj, rfl⟩

lemma card_Pstar_eq_Ustar {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {w : V} (hcyc : Function.Injective cyc) :
    (Pstar G cyc H w).card = (Ustar G cyc H w).card := by
  classical
  rw [Pstar, Ustar]
  have hinj1 : Function.Injective (fun a : Fin L => cyc (cSucc a)) :=
    fun a b h => cSucc_injective (hcyc h)
  have hinj2 : Function.Injective (fun a : Fin L => cyc (cSucc (cSucc a))) :=
    fun a b h => cSucc_injective (cSucc_injective (hcyc h))
  rw [Finset.card_image_of_injective _ hinj2,
    Finset.card_image_of_injective _ hinj1]

lemma Pstar_disjoint_USucc {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V} {w : V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) :
    Disjoint (Pstar G cyc H w) (USucc G cyc H) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpU
  obtain ⟨a, ha, _, rfl⟩ := (mem_Pstar).mp hp
  obtain ⟨b, hb, hbeq⟩ := (mem_USucc).mp hpU
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have h1 : cSucc (cSucc a) = cSucc b := hcyc hbeq.symm
  have h2 : cSucc a = b := cSucc_injective h1
  have hb' : AttIdx G cyc H (cSucc a) := by rw [h2]; exact hb
  exact false_of_att_consec hmax hconn hdisj ha hb'

/-- **Component-level final dichotomy.**  Let `w ∈ W` and let `h ∈ H`.  If `w`
is non-adjacent to `P^*` and `h` is non-adjacent to `P^*`, while `w` is not in
`U^*`-complement nor in `P^*`, then either there is an edge from `P^*` to
`U \ U^*` or an edge inside `P^*`. -/
theorem comp_final_dichotomy {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {w h : V} (hhH : h ∈ H) (hwW : w ∈ WPred G cyc H)
    (hnoP : ∀ p ∈ Pstar G cyc H w, ¬ G.Adj h p)
    (hw_notU : w ∉ USucc G cyc H)
    (hw_notP : w ∉ Pstar G cyc H w)
    (hw_noP : ∀ p ∈ Pstar G cyc H w, ¬ G.Adj w p) :
    (∃ p ∈ Pstar G cyc H w,
        ∃ u ∈ USucc G cyc H \ Ustar G cyc H w, G.Adj p u) ∨
      (∃ p1 ∈ Pstar G cyc H w, ∃ p2 ∈ Pstar G cyc H w,
        p1 ≠ p2 ∧ G.Adj p1 p2) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have halpha' : ∀ S : Finset V, G.IsIndepSet (S : Set V) →
      S.card ≤ (USucc G cyc H).card + 1 := by
    intro S hS
    have hle := halpha S hS
    rw [← card_USucc_eq_AttSet (G := G) (cyc := cyc) (H := H) hcyc] at hle
    exact hle
  have hU_sub : Ustar G cyc H w ⊆ USucc G cyc H := Ustar_subset_USucc
  have hP_card : (Pstar G cyc H w).card = (Ustar G cyc H w).card :=
    card_Pstar_eq_Ustar hcyc
  have hdisjPU : Disjoint (Pstar G cyc H w) (USucc G cyc H) :=
    Pstar_disjoint_USucc hmax hconn hdisj
  have hdisj_UP : Disjoint (USucc G cyc H \ Ustar G cyc H w)
      (Pstar G cyc H w) := by
    rw [Finset.disjoint_left]
    intro x hx hxp
    exact (Finset.disjoint_left.mp hdisjPU) hxp (Finset.mem_sdiff.mp hx).1
  have hnotHcycle : ∀ i : Fin L, h ≠ cyc i := fun i => hdisj h hhH i
  have hh_notU : h ∉ USucc G cyc H := by
    intro hm
    obtain ⟨a, _, hEq⟩ := (mem_USucc).mp hm
    exact hnotHcycle (cSucc a) hEq.symm
  have hh_notPstar : h ∉ Pstar G cyc H w := by
    intro hm
    obtain ⟨a, _, _, hEq⟩ := (mem_Pstar).mp hm
    exact hnotHcycle (cSucc (cSucc a)) hEq.symm
  have hh_not : h ∉ (USucc G cyc H \ Ustar G cyc H w) ∪ Pstar G cyc H w := by
    intro hm
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hh_notU (Finset.mem_sdiff.mp hm).1
    · exact hh_notPstar hm
  have hwj_not : w ∉ (USucc G cyc H \ Ustar G cyc H w) ∪ Pstar G cyc H w := by
    intro hm
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hw_notU (Finset.mem_sdiff.mp hm).1
    · exact hw_notP hm
  have hw_notH : w ∉ H := by
    rw [mem_WPred] at hwW
    obtain ⟨b, _, rfl⟩ := hwW
    intro hm
    exact hdisj _ hm (cPred b) rfl
  have hne_hw : h ≠ w := fun heq => hw_notH (heq ▸ hhH)
  have hU_rem_ind : G.IsIndepSet
      (((USucc G cyc H \ Ustar G cyc H w : Finset V)) : Set V) := by
    intro a ha b hb hne hadj
    exact comp_U_indep hmax hconn hdisj
      (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hne hadj
  have hh_no_U_rem : ∀ u ∈ USucc G cyc H \ Ustar G cyc H w, ¬ G.Adj h u := by
    intro u hu
    exact H_no_adj_USucc hmax hconn hdisj hhH (Finset.mem_sdiff.mp hu).1
  have hh_no_wj : ¬ G.Adj h w :=
    H_no_adj_WPred hmax hconn hdisj hhH hwW
  have hwj_no_U_rem : ∀ u ∈ USucc G cyc H \ Ustar G cyc H w, ¬ G.Adj w u := by
    intro u hu hadj
    have huU : u ∈ USucc G cyc H := (Finset.mem_sdiff.mp hu).1
    have huNot : u ∉ Ustar G cyc H w := (Finset.mem_sdiff.mp hu).2
    exact huNot ((mem_Ustar_iff).mpr ⟨huU, hadj⟩)
  exact bj_final_dichotomy_non_excep (G := G) (U := USucc G cyc H)
    (U_star := Ustar G cyc H w) (P_star := Pstar G cyc H w)
    (h := h) (wj := w) hU_sub hP_card hdisj_UP hh_not hwj_not hne_hw
    halpha' hU_rem_ind hh_no_U_rem hnoP hh_no_wj hwj_no_U_rem hw_noP


/-- If `w = cyc (cPred b0)` with `b0` the next attachment after `a0`, and `w`
is non-adjacent to `u_{a0}`, then a non-exceptional `w` is non-adjacent to
every vertex of `P^*`. -/
lemma not_adj_Pstar_of_not_isExcVertex {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    (hnot : ¬ IsExcVertex G cyc H (cyc (cPred b0)))
    (hw_notUa0 : ¬ G.Adj (cyc (cPred b0)) (cyc (cSucc a0)))
    {p : V} (hp : p ∈ Pstar G cyc H (cyc (cPred b0))) :
    ¬ G.Adj (cyc (cPred b0)) p := by
  intro hadj
  obtain ⟨a, ha, hwua, rfl⟩ := (mem_Pstar).mp hp
  have hne : a0 ≠ a := by
    intro hEq
    subst a
    exact hw_notUa0 hwua
  obtain ⟨b, hnexta⟩ := hnextAll a ha
  have hexcpath : IsExcPath G cyc H a0 b0 a b :=
    ⟨hnext0, hnexta, hne, hwua⟩
  exact hnot ⟨a0, b0, a, b, hexcpath, Or.inr ⟨rfl, hadj⟩⟩

/-- Non-exceptional `w ∈ W` version of the component-level final dichotomy. -/
theorem comp_final_dichotomy_of_not_exc {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a0 b0 : Fin L} (hnext0 : IsNextAtt G cyc H a0 b0)
    (hnextAll : ∀ a : Fin L, AttIdx G cyc H a →
      ∃ b : Fin L, IsNextAtt G cyc H a b)
    {h : V} (hhH : h ∈ H)
    (hnoP : ∀ p ∈ Pstar G cyc H (cyc (cPred b0)), ¬ G.Adj h p)
    (hw_notU : cyc (cPred b0) ∉ USucc G cyc H)
    (hw_notP : cyc (cPred b0) ∉ Pstar G cyc H (cyc (cPred b0)))
    (hw_notUa0 : ¬ G.Adj (cyc (cPred b0)) (cyc (cSucc a0)))
    (hnotExc : ¬ IsExcVertex G cyc H (cyc (cPred b0))) :
    (∃ p ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ u ∈ USucc G cyc H \ Ustar G cyc H (cyc (cPred b0)), G.Adj p u) ∨
      (∃ p1 ∈ Pstar G cyc H (cyc (cPred b0)),
        ∃ p2 ∈ Pstar G cyc H (cyc (cPred b0)), p1 ≠ p2 ∧ G.Adj p1 p2) := by
  have hwW : cyc (cPred b0) ∈ WPred G cyc H := by
    rw [mem_WPred]
    exact ⟨b0, hnext0.att_b, rfl⟩
  exact comp_final_dichotomy hmax hconn hdisj halpha hhH hwW hnoP
    hw_notU hw_notP
    (fun p hp => not_adj_Pstar_of_not_isExcVertex hnext0 hnextAll hnotExc
      hw_notUa0 hp)

end ProofGen.Conjecture199.BJCompFinalDichotomy
