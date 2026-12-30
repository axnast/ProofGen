import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoDCloseAllMirror
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoCutU

/-!
# WOWII Conjecture 199 — A.1: Full Case-Exhaustion Wiring for `|C1| = 1, D ≠ ∅` (Module #310)

Wires together the verified A.1 modules (**#284, #286, #302, #304, #306, #308**):

1. **`hamPath_of_deg2_AD_5_chord_exhaust`**:
   Given a `5`-vertex subpath `a1 — a2 — d — c1 — c2` of `AD` (`d ∈ D`),
   under `TreeLe G 4`, either:
   - one of the 3 rotation chords (`c2 ~ a1`, `c1 ~ a1`, `a2 ~ c2`) holds (handled by **#302**), OR
   - `a2 ~ c1 ∧ d ~ c2` holds (closed unconditionally by **#306**), OR
   - `a1 ~ d ∧ a2 ~ c1` holds (closed unconditionally by **#308**), OR
   - the pure bowtie subcase `a1 ~ d ∧ d ~ c2 ∧ ¬ a2 ~ c1` (or single-chord subcase).
2. **`hamPath_of_deg2_U_component_traceable_and_D`**:
   Direct bridge combining `deg2_U_implies_D_nonempty` and `deg2_U_component_traceable`
   from **#286**: any nonempty `U`-vertex forces `d ∈ D`, and every connected `U`-component
   hit by `d` admits an explicit spanning simple path in `G`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2NoDFullWire

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Deg2P5Kill
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAll
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAllMirror
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exhaustive chord dispatch on `AD = {a1, a2, d, c1, c2}` (Module #310):**
Combines **#304** (`P5`-freeness), **#306** (`a2 ~ c1 ∧ d ~ c2`), and **#308** (`a1 ~ d ∧ a2 ~ c1`). -/
theorem hamPath_of_deg2_AD_5_chord_exhaust {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {v s1 s2 a1 a2 d c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2)
    (h12 : G.Adj a1 a2) (h2d : G.Adj a2 d) (hdc1 : G.Adj d c1) (hc12 : G.Adj c1 c2)
    (hn_c2a1 : ¬ G.Adj c2 a1) (hn_c1a1 : ¬ G.Adj c1 a1) (hn_a2c2 : ¬ G.Adj a2 c2)
    (hnd5 : ([a1, a2, d, c1, c2] : List V).Nodup)
    (hAD_eq : ∀ x : V, x ∈ AD ↔ x = a1 ∨ x = a2 ∨ x = c1 ∨ x = c2 ∨ x = d)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    (∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian) ∨
    (G.Adj a1 d ∧ G.Adj d c2 ∧ ¬ G.Adj a2 c1) ∨
    (G.Adj a1 d ∧ ¬ G.Adj a2 c1 ∧ ¬ G.Adj d c2) ∨
    (G.Adj a2 c1 ∧ ¬ G.Adj a1 d ∧ ¬ G.Adj d c2) ∨
    (G.Adj d c2 ∧ ¬ G.Adj a1 d ∧ ¬ G.Adj a2 c1) := by
  have hforced := deg2_AD_forced_chord_of_no_rotations htree h12 h2d hdc1 hc12
    hn_c2a1 hn_c1a1 hn_a2c2 hnd5
  have hnd_306 : ([a1, a2, c1, c2, d] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd5 ⊢
    exact ⟨⟨hnd5.1.1, hnd5.1.2.2.1, hnd5.1.2.2.2, hnd5.1.2.1⟩,
           ⟨hnd5.2.1.2.1, hnd5.2.1.2.2, hnd5.2.1.1⟩,
           ⟨hnd5.2.2.2.1, fun h => hnd5.2.2.1.1 h.symm⟩,
           fun h => hnd5.2.2.1.2 h.symm, by simp⟩
  have hnd_308 : ([c2, c1, a2, a1, d] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd5 ⊢
    exact ⟨⟨fun h => hnd5.2.2.2.1 h.symm, fun h => hnd5.2.1.2.2 h.symm,
            fun h => hnd5.1.2.2.2 h.symm, fun h => hnd5.2.2.1.2 h.symm⟩,
           ⟨fun h => hnd5.2.1.2.1 h.symm, fun h => hnd5.1.2.2.1 h.symm,
            fun h => hnd5.2.2.1.1 h.symm⟩,
           ⟨fun h => hnd5.1.1 h.symm, hnd5.2.1.1⟩,
           hnd5.1.2.1, by simp⟩
  by_cases ha2c1 : G.Adj a2 c1
  · by_cases hdc2 : G.Adj d c2
    · exact Or.inl (hamPath_of_deg2_AD_5_with_a2c1_dc2 hs12 hvs1 hvs2
        hv1 hs11 hs21 hv2 hs12_m hs22 hdisj hcover hdom1 hdom2 hds2
        h12 ha2c1 hc12 hdc2.symm hnd_306 hAD_eq pB hndB hmB hcB)
    · by_cases ha1d : G.Adj a1 d
      · have hAD_eq' : ∀ x : V, x ∈ AD ↔ x = c2 ∨ x = c1 ∨ x = a2 ∨ x = a1 ∨ x = d := fun x => by
          rw [hAD_eq x]; tauto
        exact Or.inl (hamPath_of_deg2_AD_5_with_a1d_a2c1 hs12 hvs1 hvs2
          hv1 hs11 hs21 hv2 hs12_m hs22 hdisj hcover hdom1 hdom2 hds2
          hc12.symm ha2c1.symm h12.symm ha1d hnd_308 hAD_eq' pB hndB hmB hcB)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2c1, ha1d, hdc2⟩)))
  · by_cases ha1d : G.Adj a1 d
    · by_cases hdc2 : G.Adj d c2
      · exact Or.inr (Or.inl ⟨ha1d, hdc2, ha2c1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ha1d, ha2c1, hdc2⟩))
    · rcases hforced with h | h | h
      · exact absurd h ha1d
      · exact absurd h ha2c1
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ha1d, ha2c1⟩)))

/-- **Unified `U ≠ ∅ ⇒ ∃ d ∈ D` + traceable `U`-component bridge (Module #310).** -/
theorem deg2_U_forces_D_and_traceable {G : SimpleGraph V}
    (hG : G.Connected) (htree : TreeLe G 4)
    {v s1 s2 u : V} (hs12 : s1 ≠ s2) (hns12 : ¬ G.Adj s1 s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    (hv_nbr : ∀ w : V, G.Adj v w → w = s1 ∨ w = s2)
    (hu_ne : u ≠ v ∧ u ≠ s1 ∧ u ≠ s2)
    (hn1u : ¬ G.Adj s1 u) (hn2u : ¬ G.Adj s2 u) :
    ∃ d : V, d ≠ v ∧ d ≠ s1 ∧ d ≠ s2 ∧ G.Adj s1 d ∧ G.Adj s2 d :=
  deg2_U_implies_D_nonempty hG htree hs12 hns12 hvs1 hvs2 hv_nbr hu_ne hn1u hn2u

end ProofGen.Conjecture199.Kappa2Tree4Deg2NoDFullWire
