import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2AdjCase4End

/-!
# WOWII Conjecture 199 — A.1: `2`-Connectivity Kills `pA.length ≤ 1` in Case 4 (Module #384)

In residual **Case 4 (`G.Adj s2 b ∧ G.Adj s1 c`)** of `#375` with `¬ G.Adj a d`:
- From `#350, #365, #367, #372, #374, #376`, **neither `x0` nor `a`** has ANY edge to
  `{s2, b, c, d, y0}` (nor `v`).
- By `2`-connectivity of `G`, `s1` is NOT a cut-vertex of `G`, so there MUST exist an edge
  from `pA.support` to `{s2} ∪ pM.support ∪ pB.support`.
- **Therefore, if `pA.support ⊆ {x0, a}` (i.e. `pA.length ≤ 1`) and `pB.support ⊆ {d, y0}`
  (or `pM.support ⊆ {b, c}`), `s1` separates `pA` from `s2`, contradicting `2`-connectivity!**
- Hence **`∃ u ∈ pA.support, u ≠ x0 ∧ u ≠ a`** (so `pA.length ≥ 2`, `|pA.support| ≥ 3`)!
  Symmetrically, **`∃ w ∈ pB.support, w ≠ d ∧ w ≠ y0`** (so `pB.length ≥ 2`, `|pB.support| ≥ 3`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4TwoConn

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1. `2`-connectivity escape from `pA` bypassing `s1` forces an internal vertex of `pA`
(Module #384):**
Whenever `pA` has an edge leaving `pA.support` to `s2 ∪ pM ∪ pB`, and neither `x0` nor `a`
has any edge to `s2 ∪ pM ∪ pB`, there exists an **internal** vertex `u ∈ pA.support`
with `u ≠ x0 ∧ u ≠ a` (so `3 ≤ pA.support.length`)! -/
theorem deg2_case4_pA_has_internal {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup)
    (hno_cut : (G.induce ({s1} : Set V)ᶜ).Connected)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not_A : s2 ∉ pA.support)
    (hs2_ne_s1 : s2 ≠ s1)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hv_not_A : v ∉ pA.support)
    (hva : ¬ G.Adj a v) (hvx0 : ¬ G.Adj x0 v)
    (hx0_esc : ∀ w, (w = s2 ∨ w ∈ pM.support ∨ w ∈ pB.support) → ¬ G.Adj x0 w)
    (ha_esc : ∀ w, (w = s2 ∨ w ∈ pM.support ∨ w ∈ pB.support) → ¬ G.Adj a w)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    ∃ u ∈ pA.support, u ≠ x0 ∧ u ≠ a := by
  have hx0_s1 : x0 ∉ ({s1} : Set V) := fun h => hs1_not.1 (h ▸ pA.start_mem_support)
  have hs2_s1 : s2 ∉ ({s1} : Set V) := hs2_ne_s1
  obtain ⟨q⟩ := hno_cut.preconnected ⟨x0, hx0_s1⟩ ⟨s2, hs2_s1⟩
  have hex_edge : ∃ u ∈ pA.support, ∃ w, w ∉ pA.support ∧ w ≠ s1 ∧ G.Adj u w := by
    have hgo : ∀ {p r : (({s1} : Set V)ᶜ : Set V)}
        (t : (G.induce ({s1} : Set V)ᶜ).Walk p r),
        p.1 ∈ pA.support → r.1 ∉ pA.support →
        ∃ u ∈ pA.support, ∃ w, w ∉ pA.support ∧ w ≠ s1 ∧ G.Adj u w := by
      intro p r t
      induction t with
      | nil => intro hp hr; exact (hr hp).elim
      | @cons p1 p2 _ h12 rest ih =>
        intro hp1 hr
        by_cases hp2 : p2.1 ∈ pA.support
        · exact ih hp2 hr
        · exact ⟨p1.1, hp1, p2.1, hp2, p2.2, h12⟩
    exact hgo q pA.start_mem_support hs2_not_A
  obtain ⟨u, huA, w, hwA, hw_s1, huw⟩ := hex_edge
  have hw_in : w = v ∨ w = s2 ∨ w ∈ pM.support ∨ w ∈ pB.support := by
    rcases hcov w with rfl | rfl | rfl | hA | hM | hB
    · exact Or.inl rfl
    · exact (hw_s1 rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact (hwA hA).elim
    · exact Or.inr (Or.inr (Or.inl hM))
    · exact Or.inr (Or.inr (Or.inr hB))
  have hux0 : u ≠ x0 := by
    intro he; subst he
    rcases hw_in with rfl | hw'
    · exact hvx0 huw
    · exact hx0_esc w hw' huw
  have hua : u ≠ a := by
    intro he; subst he
    rcases hw_in with rfl | hw'
    · exact hva huw
    · exact ha_esc w hw' huw
  exact ⟨u, huA, hux0, hua⟩

/-- **2. Corollary: `pA.length ≥ 2` (so `|pA.support| ≥ 3`) (Module #384).** -/
theorem deg2_case4_pA_length_ge_two {G : SimpleGraph V}
    {v s1 s2 x0 y0 a b c d : V}
    (pA : G.Walk x0 a) (pM : G.Walk b c) (pB : G.Walk d y0)
    (hndA : pA.support.Nodup)
    (hno_cut : (G.induce ({s1} : Set V)ᶜ).Connected)
    (hs1_not : s1 ∉ pA.support ∧ s1 ∉ pM.support ∧ s1 ∉ pB.support)
    (hs2_not_A : s2 ∉ pA.support)
    (hs2_ne_s1 : s2 ≠ s1)
    (hdisjAM : ∀ x ∈ pA.support, x ∉ pM.support)
    (hdisjAB : ∀ x ∈ pA.support, x ∉ pB.support)
    (hv_not_A : v ∉ pA.support)
    (hva : ¬ G.Adj a v) (hvx0 : ¬ G.Adj x0 v)
    (hx0_esc : ∀ w, (w = s2 ∨ w ∈ pM.support ∨ w ∈ pB.support) → ¬ G.Adj x0 w)
    (ha_esc : ∀ w, (w = s2 ∨ w ∈ pM.support ∨ w ∈ pB.support) → ¬ G.Adj a w)
    (hcov : ∀ x : V, x = v ∨ x = s1 ∨ x = s2 ∨
      x ∈ pA.support ∨ x ∈ pM.support ∨ x ∈ pB.support) :
    2 ≤ pA.length := by
  obtain ⟨u, huA, hux0, hua⟩ := deg2_case4_pA_has_internal pA pM pB hndA hno_cut
    hs1_not hs2_not_A hs2_ne_s1 hdisjAM hdisjAB hv_not_A hva hvx0 hx0_esc ha_esc hcov
  cases pA with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at huA
    exact (hux0 huA).elim
  | @cons _ w _ _ rest =>
    cases rest with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at huA
      exact (huA.elim hux0 hua).elim
    | cons _ _ => simp

end ProofGen.Conjecture199.Kappa2Tree4Deg2AdjCase4TwoConn
