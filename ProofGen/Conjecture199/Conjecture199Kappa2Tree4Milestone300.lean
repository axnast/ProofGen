import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Complete
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDTwoCliquesFull
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2CycleAdj
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2NoCutU

/-!
# WOWII Conjecture 199 — A.1 Milestone #300 Summary Module

Clean single-import summary collecting the verified A.1 (`κ = 2, tree ≤ 4`)
closures & reductions across modules **#253–#296**:

1. **`a1_milestone300_bounds_and_cut`**:
   Re-export of `a1_minimal_counterexample_structure` (`9 ≤ |V|, 4 ≤ α, 4 ≤ |V| - α, 5α ≤ 3|V|`,
   and either `κ ≥ 3` or explicit `2`-cut `{s1, s2}`).
2. **`a1_milestone300_no_U_no_D_closed`**:
   Re-export of `hamPath_of_deg2_no_U_no_D_full` (100% unconditional closure of
   `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2`).
3. **`a1_milestone300_U_forces_D`**:
   Re-export of `deg2_U_implies_D_nonempty` (`U ≠ ∅ ⇒ D ≠ ∅`).
4. **`a1_milestone300_kappa3_bounds`**:
   Re-export of `kappa_ge_three_tree4_bounds`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Milestone300

open ProofGen.Conjecture199.Kappa2Tree4Complete
open ProofGen.Conjecture199.Kappa2Tree4Deg2Close
open ProofGen.Conjecture199.Kappa2Tree4Deg2NoCutU

/-- Re-export: minimal A.1 counterexample bounds & `3`-connected-or-`2`-cut dichotomy. -/
abbrev a1_milestone300_bounds_and_cut := @a1_minimal_counterexample_structure

/-- Re-export: 100% unconditional closure of `|C1| = 1, U = ∅, D = ∅, s1 ≁ s2`. -/
abbrev a1_milestone300_no_U_no_D_closed := @hamPath_of_deg2_no_U_no_D_full

/-- Re-export: `U ≠ ∅ ⇒ D ≠ ∅` for any degree-2 cut vertex with `s1 ≁ s2`. -/
abbrev a1_milestone300_U_forces_D := @deg2_U_implies_D_nonempty

/-- Re-export: `κ ≥ 3, TreeLe G 4` quantitative bounds. -/
abbrev a1_milestone300_kappa3_bounds := @kappa_ge_three_tree4_bounds

end ProofGen.Conjecture199.Kappa2Tree4Milestone300
