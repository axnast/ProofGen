import ProofGen.Conjecture199.Conjecture199BJCompArcIndep

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Component-Wide Unique `U`/`W` Neighbors (Module #216)

Lifts **Module #200** (`off_cycle_has_unique_U_nbr`, `off_cycle_has_unique_W_nbr`,
`no_arc_between_succs_of_component`, `no_arc_between_preds_of_component`) from
single off-cycle vertices to **ENTIRE connected components** of `G - (C ∪ H)`
(for **ALL `r ≥ 1`**, **ALL `L ≥ 3`**, under `AlphaLe G (|AttSet| + 1)`):

1. **`adj_off_same_U_nbr`**:
   If `y1, y2 ∉ C ∪ H` are adjacent (`G.Adj y1 y2`), they share the **exact same**
   unique neighbor in `USucc G cyc H`!
2. **`adj_off_same_W_nbr`**:
   Exact mirror: if `y1, y2 ∉ C ∪ H` are adjacent, they share the **exact same**
   unique neighbor in `WPred G cyc H`!
3. **`walk_off_same_U_nbr`**:
   By induction on any walk avoiding `C ∪ H`, **every vertex of a connected
   component `K` of `G - (C ∪ H)` is adjacent to the SAME unique `u_K ∈ USucc`**!
4. **`walk_off_same_W_nbr`**:
   Exact mirror: **every vertex of `K` is adjacent to the SAME unique `w_K ∈ WPred`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompArcCompUW

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private def arc_len3_of_off {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {u v : Fin L}
    (huv : u ≠ v) (hcyc : Function.Injective cyc)
    {y1 y2 : V} (hy12 : y1 ≠ y2)
    (hy1C : ¬ Cmem cyc y1) (hy1H : y1 ∉ H)
    (hy2C : ¬ Cmem cyc y2) (hy2H : y2 ∉ H)
    (hu1 : G.Adj (cyc u) y1) (h12 : G.Adj y1 y2) (h2v : G.Adj y2 (cyc v)) :
    Arc G cyc H (cyc u) (cyc v) :=
  { p := Walk.cons hu1 (Walk.cons h12 (Walk.cons h2v Walk.nil))
    isPath := by
      rw [Walk.isPath_def]
      change ([cyc u, y1, y2, cyc v] : List V).Nodup
      simp [show cyc u ≠ y1 from fun h => hy1C ⟨u, h⟩,
            show cyc u ≠ y2 from fun h => hy2C ⟨u, h⟩,
            show y1 ≠ cyc v from fun h => hy1C ⟨v, h.symm⟩,
            show y2 ≠ cyc v from fun h => hy2C ⟨v, h.symm⟩,
            hcyc.ne huv, hy12]
    interior := fun z hz hzu hzv => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact ⟨hy1C, hy1H⟩
      · exact ⟨hy2C, hy2H⟩
      · exact absurd rfl hzv }

/-- **Adjacent off-cycle vertices share the exact same `U`-neighbor (Module #216).** -/
theorem adj_off_same_U_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {y1 y2 u1 u2 : V}
    (hy1C : ¬ Cmem cyc y1) (hy1H : y1 ∉ H)
    (hy2C : ¬ Cmem cyc y2) (hy2H : y2 ∉ H)
    (h12 : G.Adj y1 y2)
    (hu1U : u1 ∈ USucc G cyc H) (hu2U : u2 ∈ USucc G cyc H)
    (hy1u : G.Adj y1 u1) (hy2u : G.Adj y2 u2) :
    u1 = u2 := by
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := mem_USucc.mp hu1U
  obtain ⟨j, hj, rfl⟩ := mem_USucc.mp hu2U
  have hij : i ≠ j := fun he => hne (by subst he; rfl)
  have hB := arc_len3_of_off (fun he => hij (cSucc_injective he)) hmax.1.2.1
    (G.ne_of_adj h12) hy1C hy1H hy2C hy2H hy1u.symm h12 hy2u
  exact (no_arc_between_succs_of_component hmax hconn hdisj hij hi hj).false hB

/-- **Adjacent off-cycle vertices share the exact same `W`-neighbor (Module #216).** -/
theorem adj_off_same_W_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {y1 y2 w1 w2 : V}
    (hy1C : ¬ Cmem cyc y1) (hy1H : y1 ∉ H)
    (hy2C : ¬ Cmem cyc y2) (hy2H : y2 ∉ H)
    (h12 : G.Adj y1 y2)
    (hw1W : w1 ∈ WPred G cyc H) (hw2W : w2 ∈ WPred G cyc H)
    (hy1w : G.Adj y1 w1) (hy2w : G.Adj y2 w2) :
    w1 = w2 := by
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := mem_WPred.mp hw1W
  obtain ⟨j, hj, rfl⟩ := mem_WPred.mp hw2W
  have hij : i ≠ j := fun he => hne (by subst he; rfl)
  have hB := arc_len3_of_off (fun he => hij (BJCompLemma4.cPred_injective' he)) hmax.1.2.1
    (G.ne_of_adj h12) hy1C hy1H hy2C hy2H hy1w.symm h12 hy2w
  exact (no_arc_between_preds_of_component hmax hconn hdisj hij hi hj).false hB

/-- **Walk-wide unique `U`-neighbor (Module #216):**
Along any walk avoiding `C ∪ H`, the endpoints share the exact same unique
neighbor in `USucc G cyc H`! -/
theorem walk_off_same_U_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    {u1 u2 : V}
    (hu1U : u1 ∈ USucc G cyc H) (hu2U : u2 ∈ USucc G cyc H)
    (hy1u : G.Adj y1 u1) (hy2u : G.Adj y2 u2) :
    u1 = u2 := by
  induction p generalizing u1 with
  | nil =>
    obtain ⟨u, _, huniq⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha
      (hoff _ (Walk.start_mem_support _)).1 (hoff _ (Walk.start_mem_support _)).2
    exact (huniq u1 ⟨hu1U, hy1u⟩).trans (huniq u2 ⟨hu2U, hy2u⟩).symm
  | @cons a b c hab r ih =>
    have ha := hoff a (by simp [Walk.support_cons])
    have hb := hoff b (by simp [Walk.support_cons, Walk.start_mem_support])
    obtain ⟨ub, ⟨hubU, hbu⟩, _⟩ := off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hb.1 hb.2
    have h1 : u1 = ub := adj_off_same_U_nbr hmax hconn hdisj ha.1 ha.2 hb.1 hb.2 hab hu1U hubU hy1u hbu
    have h2 : ub = u2 := ih (fun z hz => hoff z (by simp [Walk.support_cons, hz])) hubU hbu hy2u
    exact h1.trans h2

/-- **Walk-wide unique `W`-neighbor (Module #216):**
Along any walk avoiding `C ∪ H`, the endpoints share the exact same unique
neighbor in `WPred G cyc H`! -/
theorem walk_off_same_W_nbr {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    {w1 w2 : V}
    (hw1W : w1 ∈ WPred G cyc H) (hw2W : w2 ∈ WPred G cyc H)
    (hy1w : G.Adj y1 w1) (hy2w : G.Adj y2 w2) :
    w1 = w2 := by
  induction p generalizing w1 with
  | nil =>
    obtain ⟨w, _, huniq⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha
      (hoff _ (Walk.start_mem_support _)).1 (hoff _ (Walk.start_mem_support _)).2
    exact (huniq w1 ⟨hw1W, hy1w⟩).trans (huniq w2 ⟨hw2W, hy2w⟩).symm
  | @cons a b c hab r ih =>
    have ha := hoff a (by simp [Walk.support_cons])
    have hb := hoff b (by simp [Walk.support_cons, Walk.start_mem_support])
    obtain ⟨wb, ⟨hwbW, hbw⟩, _⟩ := off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hb.1 hb.2
    have h1 : w1 = wb := adj_off_same_W_nbr hmax hconn hdisj ha.1 ha.2 hb.1 hb.2 hab hw1W hwbW hy1w hbw
    have h2 : wb = w2 := ih (fun z hz => hoff z (by simp [Walk.support_cons, hz])) hwbW hbw hy2w
    exact h1.trans h2

end ProofGen.Conjecture199.BJCompArcCompUW
