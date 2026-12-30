import ProofGen.Conjecture199.Conjecture199ConeTraceableFourWay
import ProofGen.Conjecture199.Conjecture199BJCompCyclePartition

/-!
# WOWII Conjecture 199 — Zero-`hsingle` Branch 3 (`IsIsolatedCliqueSegment`) in `Cone G` (Module #233)

Directly bridges **Branch 3** of `ConeTraceableFourWay.lemmaV_unconditional_exact_split`
(Module #109) back down to `Cone G` and the original graph `G`:

1. **`cone_isolatedClique_inInner_cycle_nbrs`**:
   For ANY `IsIsolatedCliqueSegment (Cone G) cyc H a0 b0` and ANY `x` with
   `InInner a0 b0 x`, every cycle neighbor `cyc k` of `cyc x` lies in
   `{cyc (cSucc a0), cyc (cPred b0)}`, `inInner a0 b0`, or `Vatt (Cone G) cyc H`!
2. **`cone_isolatedClique_drop_none_cycle_nbrs`**:
   Pulls down to `G = Cone G - {none}`: for every `x` with `InInner a0 b0 x`
   (so `cyc x = some v` since `i0 ∈ AttSet` and `cyc i0 = none`), **every**
   cycle neighbor `some w` of `v` in `G` lies in `Vatt \ {none}`,
   `{cyc (cSucc a0), cyc (cPred b0)}`, or `inInner a0 b0`!
3. **`cone_isolatedClique_inInner_no_off_H`**:
   No vertex `x` with `InInner a0 b0 x` is adjacent to any `h ∈ H` or any
   `u ∈ USucc \ {cyc (cSucc a0)}` or any `w ∈ WPred \ {cyc (cPred b0)}`.
4. **`cone_isolatedClique_inInner_adj_all_three`**:
   Every `x` with `InInner a0 b0 x` is adjacent in `Cone G` to ALL THREE of
   `cyc i0 = none`, `cyc (cSucc a0)`, and `cyc (cPred b0)` (and `InInner a0 b0`
   forms a clique).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeBranch3

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJCompCyclePartition
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch 3 cycle-boundary in `Cone G` (Module #233):**
Every cycle neighbor `cyc k` of `cyc x` (`InInner a0 b0 x`) is either in `Vatt`,
an endpoint of the segment (`cSucc a0`, `cPred b0`), or inside `InInner a0 b0`. -/
theorem cone_isolatedClique_inInner_cycle_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hcard_ne_one : (AttSet (Cone G) cyc H).card ≠ 1)
    (hAtt : (AttSet (Cone G) cyc H).Nonempty)
    {a0 b0 x k : Fin L}
    (hiso : IsIsolatedCliqueSegment (Cone G) cyc H a0 b0)
    (hx : InInner a0 b0 x)
    (hadj : (Cone G).Adj (cyc x) (cyc k)) :
    k = cSucc a0 ∨ k = cPred b0 ∨ InInner a0 b0 k ∨ cyc k ∈ Vatt (Cone G) cyc H := by
  by_cases hkin : cyc k ∈ inInnerFinset cyc a0 b0
  · rw [mem_inInnerFinset] at hkin
    obtain ⟨t, ht, heq⟩ := hkin
    exact Or.inr (Or.inr (Or.inl ((hmax.1.2.1 heq.symm) ▸ ht)))
  · have h := isolatedClique_cycle_boundary hmax hcard_ne_one hAtt hiso hx hadj hkin
    simp only [Finset.mem_insert] at h
    rcases h with h1 | h2 | hV
    · exact Or.inl (hmax.1.2.1 h1)
    · exact Or.inr (Or.inl (hmax.1.2.1 h2))
    · exact Or.inr (Or.inr (Or.inr hV))

/-- **Original-graph `G` pullback of Branch 3 cycle-boundary (Module #233):**
Since `cyc i0 = none` and `i0 ∈ AttSet`, every `x` with `InInner a0 b0 x` maps
to `some v`, and every cycle neighbor `some w` of `v` in `G` has `k ≠ i0`. -/
theorem cone_isolatedClique_drop_none_cycle_nbrs {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hcard_ne_one : (AttSet (Cone G) cyc H).card ≠ 1)
    (hAtt : (AttSet (Cone G) cyc H).Nonempty)
    {i0 a0 b0 x k : Fin L}
    (hi0 : cyc i0 = none)
    (hiso : IsIsolatedCliqueSegment (Cone G) cyc H a0 b0)
    (hx : InInner a0 b0 x)
    {v w : V} (hv : cyc x = some v) (hw : cyc k = some w)
    (hadj : G.Adj v w) :
    k ≠ i0 ∧
    (k = cSucc a0 ∨ k = cPred b0 ∨ InInner a0 b0 k ∨
      (AttIdx (Cone G) cyc H k ∧ k ≠ i0)) := by
  have hki0 : k ≠ i0 := fun he => by rw [he, hi0] at hw; cases hw
  have hadj_cone : (Cone G).Adj (cyc x) (cyc k) := by
    rw [hv, hw]; exact hadj
  rcases cone_isolatedClique_inInner_cycle_nbrs hmax hcard_ne_one hAtt hiso hx hadj_cone with
    h1 | h2 | h3 | hV
  · exact ⟨hki0, Or.inl h1⟩
  · exact ⟨hki0, Or.inr (Or.inl h2)⟩
  · exact ⟨hki0, Or.inr (Or.inr (Or.inl h3))⟩
  · obtain ⟨m, hm, heq⟩ := mem_Vatt.mp hV
    have hkm : k = m := hmax.1.2.1 heq.symm
    exact ⟨hki0, Or.inr (Or.inr (Or.inr ⟨hkm ▸ hm, hki0⟩))⟩

/-- **Branch 3 `H`/`U`/`W` isolation in `Cone G` (Module #233).** -/
theorem cone_isolatedClique_inInner_no_off_H {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    {a0 b0 x : Fin L}
    (hiso : IsIsolatedCliqueSegment (Cone G) cyc H a0 b0)
    (hx : InInner a0 b0 x) :
    (∀ h ∈ H, ¬ (Cone G).Adj (cyc x) h) ∧
    (∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a0) → ¬ (Cone G).Adj (cyc x) u) ∧
    (∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b0) → ¬ (Cone G).Adj (cyc x) w) := by
  have h := hiso.2.2.2.2 x hx
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Branch 3 universal + endpoint adjacency + clique property in `Cone G` (Module #233).** -/
theorem cone_isolatedClique_inInner_adj_all_three {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    {i0 a0 b0 x : Fin L}
    (huniv : ∀ k : Fin L, k ≠ i0 → (Cone G).Adj (cyc i0) (cyc k))
    (hi0_att : AttIdx (Cone G) cyc H i0)
    (hiso : IsIsolatedCliqueSegment (Cone G) cyc H a0 b0)
    (hx : InInner a0 b0 x) :
    (Cone G).Adj (cyc i0) (cyc x) ∧
    (Cone G).Adj (cyc x) (cyc (cSucc a0)) ∧
    (Cone G).Adj (cyc x) (cyc (cPred b0)) ∧
    (∀ y : Fin L, InInner a0 b0 y → x ≠ y → (Cone G).Adj (cyc x) (cyc y)) := by
  have hxi0 : x ≠ i0 := by
    intro he; subst x
    have h1 : 1 < pos a0 i0 := by have := hx.2.1; change 2 ≤ pos a0 i0 at this; omega
    have h2 : pos a0 i0 < fdist a0 b0 := by have := hx.2.2; change pos a0 i0 + 2 ≤ fdist a0 b0 at this; omega
    have hm := hiso.1.min hi0_att (fun he => by rw [he, pos_self] at h1; omega)
    change fdist a0 b0 ≤ pos a0 i0 at hm; omega
  have hend := hiso.2.2.1 x hx
  exact ⟨huniv x hxi0, hend.2, hend.1, fun y hy hxy => hiso.2.2.2.1 x y hx hy hxy⟩

end ProofGen.Conjecture199.BJLemmaVConeBranch3
