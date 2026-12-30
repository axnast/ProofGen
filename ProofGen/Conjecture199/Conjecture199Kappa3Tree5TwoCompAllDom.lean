import ProofGen.Conjecture199.Conjecture199Kappa3Tree5TwoComp
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2Close

/-!
# WOWII Conjecture 199 — A.2: Unconditional Closure of `α ≤ 2` `(3, 2)`-Cuts (Module #309)

Combines **Module #294** (`hamPath_of_three_cut_two_comps_s1_s2_s3`) and
**Module #276** (`traceable_of_indep_le_two_connected`) to close **every**
`(3, 2)`-cut `{s1, s2, s3}` with `s1 ~ s2 ~ s3`, `s1` dominating `C1`,
`s3` dominating `C2`, and `α(C1) ≤ 2, α(C2) ≤ 2` via
  **`p1 — s1 — s2 — s3 — p2`**!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa3Tree5TwoCompAllDom

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa3Tree5TwoComp
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional closure of `α(C1) ≤ 2, α(C2) ≤ 2` `(3, 2)`-cuts with `s1 ~ s2 ~ s3` (Module #309).** -/
theorem hamPath_of_three_cut_two_comps_s1_s2_s3_alpha2 {G : SimpleGraph V}
    {s1 s2 s3 : V} (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs23 : s2 ≠ s3)
    (he12 : G.Adj s1 s2) (he23 : G.Adj s2 s3)
    {C1 C2 : Finset V}
    (h1ne : C1.Nonempty) (h2ne : C2.Nonempty)
    (h1conn : (G.induce (C1 : Set V)).Connected)
    (h2conn : (G.induce (C2 : Set V)).Connected)
    (hd12 : Disjoint C1 C2)
    (hsn1 : s1 ∉ C1 ∧ s2 ∉ C1 ∧ s3 ∉ C1)
    (hsn2 : s1 ∉ C2 ∧ s2 ∉ C2 ∧ s3 ∉ C2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = s3 ∨ x ∈ C1 ∨ x ∈ C2)
    (hdom1 : ∀ x ∈ C1, G.Adj s1 x)
    (hdom2 : ∀ x ∈ C2, G.Adj s3 x)
    (hno3_1 : ∀ a ∈ C1, ∀ b ∈ C1, ∀ c ∈ C1,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False)
    (hno3_2 : ∀ a ∈ C2, ∀ b ∈ C2, ∀ c ∈ C2,
      a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨a1, a2, p1, hnd1, hm1, hc1⟩ := traceable_of_indep_le_two_connected h1ne h1conn hno3_1
  obtain ⟨b1, b2, p2, hnd2, hm2, hc2⟩ := traceable_of_indep_le_two_connected h2ne h2conn hno3_2
  exact hamPath_of_three_cut_two_comps_s1_s2_s3 hs12 hs13 hs23 he12 he23
    hd12 hsn1 hsn2 hcover p1 p2 hnd1 hnd2 hm1 hm2 hc1 hc2
    (hdom1 a2 (hm1 a2 p1.end_mem_support)).symm
    (hdom2 b1 (hm2 b1 p2.start_mem_support))

end ProofGen.Conjecture199.Kappa3Tree5TwoCompAllDom
