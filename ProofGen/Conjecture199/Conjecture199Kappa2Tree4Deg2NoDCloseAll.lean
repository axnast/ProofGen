import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2P5Kill

/-!
# WOWII Conjecture 199 — A.1: Closing `#304` Forced Chord `a2 ~ c1 ∧ d ~ c2` (Module #306)

When `AD = {a1, a2, d, c1, c2}` follows **Module #304** with the forced chords
**`G.Adj a2 c1 ∧ G.Adj d c2`**, the rerouted spanning path
  **`a1 — a2 — c1 — c2 — d`**
places **`d ∈ D`** at the **END**, and **Module #284** closes ALL of `G`
unconditionally via
  **`v — s1 — a1 — a2 — c1 — c2 — d — s2 — pB`**!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAll

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional rerouting of `a1 — a2 — d — c1 — c2` via `a2 ~ c1 ∧ d ~ c2` (Module #306):**
Produces the explicit Hamiltonian path **`v — s1 — a1 — a2 — c1 — c2 — d — s2 — pB`**. -/
theorem hamPath_of_deg2_AD_5_with_a2c1_dc2 {G : SimpleGraph V}
    {v s1 s2 a1 a2 d c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2)
    (h12 : G.Adj a1 a2) (h2c1 : G.Adj a2 c1) (hc12 : G.Adj c1 c2) (hc2d : G.Adj c2 d)
    (hnd5 : ([a1, a2, c1, c2, d] : List V).Nodup)
    (hAD_eq : ∀ x : V, x ∈ AD ↔ x = a1 ∨ x = a2 ∨ x = c1 ∨ x = c2 ∨ x = d)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let pAD : G.Walk a1 d :=
    Walk.cons h12 (Walk.cons h2c1 (Walk.cons hc12 (Walk.cons hc2d Walk.nil)))
  have hsup : pAD.support = [a1, a2, c1, c2, d] := rfl
  have hmAD : ∀ x ∈ pAD.support, x ∈ AD := fun x hx => by
    rw [hsup] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact (hAD_eq x).mpr hx
  have hcovAD : ∀ x ∈ AD, x ∈ pAD.support := fun x hx => by
    rw [hsup]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (hAD_eq x).mp hx
  exact hamPath_of_deg2_D_endpoint_AD_B hs12 hvs1 hvs2 hv1 hs11 hs21 hv2 hs12_m hs22
    hdisj hcover hdom1 hdom2 hds2 pAD pB (by rw [hsup]; exact hnd5) hndB hmAD hmB hcovAD hcB

end ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAll
