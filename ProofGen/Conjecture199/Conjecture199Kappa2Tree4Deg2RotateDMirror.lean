import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2RotateD

/-!
# WOWII Conjecture 199 — A.1: Mirror Rotation & Dichotomy for `d ∈ D` (Module #302)

Completes the rotation toolkit from **Module #301** for `|C1| = 1, s1 ≁ s2, D ≠ ∅, U = ∅`:

1. **`hamPath_of_deg2_AD_chord_endL_endR`**:
   If `G[A ∪ D]` splits as `pL — d — pR` with **`G.Adj (end pL) (end pR)`**, then
   **`start(pL) — pL — end(pL) — end(pR) — pR.rev — d`** puts `d` at the **end**,
   closing ALL of `G` unconditionally via **#284**!
2. **`hamPath_of_deg2_AD_rotations_or_no_chords`**:
   Single clean dichotomy combining **#301** and **#302**: either `G` has an
   explicit Hamiltonian path immediately, OR all 3 rotation chords
   (`end(pR) ~ start(pL)`, `start(pR) ~ start(pL)`, `end(pR) ~ end(pL)`) fail!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2RotateDMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2RotateD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Mirror chord rotation closing `d ∈ D` when `end(pL) ~ end(pR)` (Module #302):**
`pL — pR.rev — d` puts `d` at the end, yielding **`v — s1 — pL — pR.rev — d — s2 — pB`**. -/
theorem hamPath_of_deg2_AD_chord_endL_endR {G : SimpleGraph V}
    {v s1 s2 d a1 a2 c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2) (hdc1 : G.Adj c1 d) (ha2c2 : G.Adj a2 c2)
    (pL : G.Walk a1 a2) (pR : G.Walk c1 c2) (pB : G.Walk b1 b2)
    (hndL : pL.support.Nodup) (hndR : pR.support.Nodup) (hndB : pB.support.Nodup)
    (hdisjLR : ∀ x ∈ pL.support, x ∉ pR.support)
    (hdL : d ∉ pL.support) (hdR : d ∉ pR.support)
    (hmL : ∀ x ∈ pL.support, x ∈ AD) (hmR : ∀ x ∈ pR.support, x ∈ AD) (hdAD : d ∈ AD)
    (hmB : ∀ x ∈ pB.support, x ∈ B)
    (hcAD : ∀ x ∈ AD, x = d ∨ x ∈ pL.support ∨ x ∈ pR.support)
    (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian :=
  hamPath_of_deg2_AD_cycle_rotate_d hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
    hdisj hcover hdom1 hdom2 hds2 hdc1 ha2c2
    pR.reverse pL pB (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndR) hndL hndB
    (fun x hxR hxL => hdisjLR x hxL (by rw [Walk.support_reverse, List.mem_reverse] at hxR; exact hxR))
    (by rw [Walk.support_reverse, List.mem_reverse]; exact hdR) hdL
    (fun x hx => hmR x (by rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx)) hmL hdAD
    hmB
    (fun x hx => by
      rcases hcAD x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by rw [Walk.support_reverse, List.mem_reverse]; exact h)))
    hcB

/-- **Rotation dichotomy for `d ∈ D` on a spanning path `pL — d — pR` of `G[A ∪ D]` (Module #302):**
Either `G` has an explicit Hamiltonian path immediately, OR all 3 rotation chords fail. -/
theorem hamPath_of_deg2_AD_rotations_or_no_chords {G : SimpleGraph V}
    {v s1 s2 d a1 a2 c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2) (ha2d : G.Adj a2 d) (hdc1 : G.Adj c1 d)
    (pL : G.Walk a1 a2) (pR : G.Walk c1 c2) (pB : G.Walk b1 b2)
    (hndL : pL.support.Nodup) (hndR : pR.support.Nodup) (hndB : pB.support.Nodup)
    (hdisjLR : ∀ x ∈ pL.support, x ∉ pR.support)
    (hdL : d ∉ pL.support) (hdR : d ∉ pR.support)
    (hmL : ∀ x ∈ pL.support, x ∈ AD) (hmR : ∀ x ∈ pR.support, x ∈ AD) (hdAD : d ∈ AD)
    (hmB : ∀ x ∈ pB.support, x ∈ B)
    (hcAD : ∀ x ∈ AD, x = d ∨ x ∈ pL.support ∨ x ∈ pR.support)
    (hcB : ∀ x ∈ B, x ∈ pB.support) :
    (∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian) ∨
    (¬ G.Adj c2 a1 ∧ ¬ G.Adj c1 a1 ∧ ¬ G.Adj a2 c2) := by
  by_cases h1 : G.Adj c2 a1
  · exact Or.inl (hamPath_of_deg2_AD_cycle_rotate_d hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
      hdisj hcover hdom1 hdom2 hds2 ha2d h1 pL pR pB hndL hndR hndB hdisjLR hdL hdR hmL hmR hdAD hmB hcAD hcB)
  · by_cases h2 : G.Adj c1 a1
    · exact Or.inl (hamPath_of_deg2_AD_chord_startL_startR hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
        hdisj hcover hdom1 hdom2 hds2 ha2d h2 pL pR pB hndL hndR hndB hdisjLR hdL hdR hmL hmR hdAD hmB hcAD hcB)
    · by_cases h3 : G.Adj a2 c2
      · exact Or.inl (hamPath_of_deg2_AD_chord_endL_endR hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
          hdisj hcover hdom1 hdom2 hds2 hdc1 h3 pL pR pB hndL hndR hndB hdisjLR hdL hdR hmL hmR hdAD hmB hcAD hcB)
      · exact Or.inr ⟨h1, h2, h3⟩

end ProofGen.Conjecture199.Kappa2Tree4Deg2RotateDMirror
