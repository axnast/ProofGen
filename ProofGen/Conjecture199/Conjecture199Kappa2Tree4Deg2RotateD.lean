import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDClose

/-!
# WOWII Conjecture 199 — A.1: Rotating `d ∈ D` to the Endpoint of `G[A ∪ D]` (Module #301)

Unconditionally closes **every** `|C1| = 1, s1 ≁ s2, D ≠ ∅, U = ∅` configuration
where `G[A ∪ D]` is Hamiltonian (or has a rotation chord placing `d ∈ D` at the
end of a spanning path):

1. **`hamPath_of_deg2_AD_cycle_rotate_d`**:
   If `G[A ∪ D]` splits as `pL — d — pR` with **`G.Adj (end pR) (start pL)`**
   (i.e. `d` lies on a spanning cycle of `G[A ∪ D]`), then rotating the cycle
   to **`start(pR) — pR — end(pR) — start(pL) — pL — d`** puts `d` at the **end**,
   and **`v — s1 — (rotated pAD ending at d) — s2 — pB`** is an **explicit
   unconditional Hamiltonian path of ALL of `G`!!**
2. **`hamPath_of_deg2_AD_chord_startL_startR`**:
   If `G[A ∪ D]` splits as `pL — d — pR` with **`G.Adj (start pL) (start pR)`**,
   reversing `pR` gives **`end(pR) — pR.rev — start(pL) — pL — d`**, again putting
   `d` at the **end** and closing **ALL of `G`** unconditionally via **#284**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2RotateD

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hd_all {X Y : List V} (h : ∀ x ∈ X, x ∉ Y) (hX : X.Nodup) (hY : Y.Nodup) :
    (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun x hx y hy he => h x hx (he ▸ hy)⟩

/-- **Cycle rotation closing `d ∈ D` on any spanning cycle of `G[A ∪ D]` (Module #301):**
`pR — pL — d` puts `d` at the end, yielding **`v — s1 — pR — pL — d — s2 — pB`**. -/
theorem hamPath_of_deg2_AD_cycle_rotate_d {G : SimpleGraph V}
    {v s1 s2 d a1 a2 c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2) (ha2d : G.Adj a2 d) (hc2a1 : G.Adj c2 a1)
    (pL : G.Walk a1 a2) (pR : G.Walk c1 c2) (pB : G.Walk b1 b2)
    (hndL : pL.support.Nodup) (hndR : pR.support.Nodup) (hndB : pB.support.Nodup)
    (hdisjLR : ∀ x ∈ pL.support, x ∉ pR.support)
    (hdL : d ∉ pL.support) (hdR : d ∉ pR.support)
    (hmL : ∀ x ∈ pL.support, x ∈ AD) (hmR : ∀ x ∈ pR.support, x ∈ AD) (hdAD : d ∈ AD)
    (hmB : ∀ x ∈ pB.support, x ∈ B)
    (hcAD : ∀ x ∈ AD, x = d ∨ x ∈ pL.support ∨ x ∈ pR.support)
    (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let pAD : G.Walk c1 d := pR.append (Walk.cons hc2a1 (pL.append (Walk.cons ha2d Walk.nil)))
  have hsup : pAD.support = pR.support ++ pL.support ++ [d] := by
    simp only [pAD, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.append_assoc]
  have hndAD : pAD.support.Nodup := by
    rw [hsup]
    have h1 := hd_all (fun x hx h => by
      have hxd : x = d := List.mem_singleton.mp h; subst hxd; exact hdL hx)
      hndL (List.nodup_singleton d)
    have h2 := hd_all (fun x hx h => by
      rcases List.mem_append.mp h with hL | hd'
      · exact hdisjLR x hL hx
      · have hxd : x = d := List.mem_singleton.mp hd'; subst hxd; exact hdR hx) hndR h1
    simpa only [List.append_assoc] using h2
  have hmAD : ∀ x ∈ pAD.support, x ∈ AD := fun x hx => by
    rw [hsup] at hx
    rcases List.mem_append.mp hx with h | hd'
    · rcases List.mem_append.mp h with hR | hL
      · exact hmR x hR
      · exact hmL x hL
    · exact (List.mem_singleton.mp hd') ▸ hdAD
  have hcovAD : ∀ x ∈ AD, x ∈ pAD.support := fun x hx => by
    rw [hsup]
    rcases hcAD x hx with rfl | hL | hR
    · simp
    · simp [hL]
    · simp [hR]
  exact hamPath_of_deg2_D_endpoint_AD_B hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
    hdisj hcover hdom1 hdom2 hds2 pAD pB hndAD hndB hmAD hmB hcovAD hcB

/-- **Chord rotation closing `d ∈ D` when `start(pL) ~ start(pR)` (Module #301):**
`pR.rev — pL — d` puts `d` at the end, yielding **`v — s1 — pR.rev — pL — d — s2 — pB`**. -/
theorem hamPath_of_deg2_AD_chord_startL_startR {G : SimpleGraph V}
    {v s1 s2 d a1 a2 c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2) (ha2d : G.Adj a2 d) (hc1a1 : G.Adj c1 a1)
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
    hdisj hcover hdom1 hdom2 hds2 ha2d hc1a1
    pL pR.reverse pB hndL (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndR) hndB
    (fun x hx hR => hdisjLR x hx (by rw [Walk.support_reverse, List.mem_reverse] at hR; exact hR))
    hdL (by rw [Walk.support_reverse, List.mem_reverse]; exact hdR)
    hmL (fun x hx => hmR x (by rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx)) hdAD
    hmB
    (fun x hx => by
      rcases hcAD x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [Walk.support_reverse, List.mem_reverse]; exact h)))
    hcB

end ProofGen.Conjecture199.Kappa2Tree4Deg2RotateD
