import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoDCloseAll

/-!
# WOWII Conjecture 199 — A.1: Closing `#304` Mirror Chord `a1 ~ d ∧ a2 ~ c1` (Module #308)

Mirror of **Module #306**: when `AD = {a1, a2, d, c1, c2}` follows **Module #304**
with **`G.Adj a1 d ∧ G.Adj a2 c1`**, the rerouted spanning path
  **`c2 — c1 — a2 — a1 — d`**
places **`d ∈ D`** at the **END**, and **Module #284** closes ALL of `G`
unconditionally via
  **`v — s1 — c2 — c1 — a2 — a1 — d — s2 — pB`**!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAllMirror

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Mirror rerouting of `a1 — a2 — d — c1 — c2` via `a1 ~ d ∧ a2 ~ c1` (Module #308):**
Produces the explicit Hamiltonian path **`v — s1 — c2 — c1 — a2 — a1 — d — s2 — pB`**. -/
theorem hamPath_of_deg2_AD_5_with_a1d_a2c1 {G : SimpleGraph V}
    {v s1 s2 a1 a2 d c1 c2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {AD B : Finset V}
    (hv1 : v ∉ AD) (hs11 : s1 ∉ AD) (hs21 : s2 ∉ AD)
    (hv2 : v ∉ B) (hs12_m : s1 ∉ B) (hs22 : s2 ∉ B)
    (hdisj : Disjoint AD B)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ AD ∨ x ∈ B)
    (hdom1 : ∀ x ∈ AD, G.Adj s1 x) (hdom2 : ∀ x ∈ B, G.Adj s2 x)
    (hds2 : G.Adj d s2)
    (hc21 : G.Adj c2 c1) (hc1a2 : G.Adj c1 a2) (ha21 : G.Adj a2 a1) (ha1d : G.Adj a1 d)
    (hnd5 : ([c2, c1, a2, a1, d] : List V).Nodup)
    (hAD_eq : ∀ x : V, x ∈ AD ↔ x = c2 ∨ x = c1 ∨ x = a2 ∨ x = a1 ∨ x = d)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let pAD : G.Walk c2 d :=
    Walk.cons hc21 (Walk.cons hc1a2 (Walk.cons ha21 (Walk.cons ha1d Walk.nil)))
  have hsup : pAD.support = [c2, c1, a2, a1, d] := rfl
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

end ProofGen.Conjecture199.Kappa2Tree4Deg2NoDCloseAllMirror
