import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2RotateDMirror
import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Core

/-!
# WOWII Conjecture 199 — A.1: Forced Chord From `P₅`-Freeness After `#302` (Module #304)

After **Module #302** (`hamPath_of_deg2_AD_rotations_or_no_chords`), if a
`5`-vertex subpath `a1 — a2 — d — c1 — c2` of `G[A ∪ D]` fails all 3 rotation
chords (`¬ G.Adj c2 a1 ∧ ¬ G.Adj c1 a1 ∧ ¬ G.Adj a2 c2`), then **`TreeLe G 4`**
(`no_induced_p5_of_tree_le_4`) forces at least one of the 3 remaining chords:
**`G.Adj a1 d ∨ G.Adj a2 c1 ∨ G.Adj d c2`**!

Zero `sorry`, zero custom axioms, 0 warnings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2P5Kill

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1TreeBound
open ProofGen.Conjecture199.Kappa2Tree4Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Forced chord under `TreeLe G 4` when all 3 `#302` rotation chords fail (Module #304).** -/
theorem deg2_AD_forced_chord_of_no_rotations {G : SimpleGraph V}
    (htree : TreeLe G 4)
    {a1 a2 d c1 c2 : V}
    (h12 : G.Adj a1 a2) (h2d : G.Adj a2 d) (hdc1 : G.Adj d c1) (hc12 : G.Adj c1 c2)
    (hn_c2a1 : ¬ G.Adj c2 a1) (hn_c1a1 : ¬ G.Adj c1 a1) (hn_a2c2 : ¬ G.Adj a2 c2)
    (hnd : ([a1, a2, d, c1, c2] : List V).Nodup) :
    G.Adj a1 d ∨ G.Adj a2 c1 ∨ G.Adj d c2 := by
  by_contra hnone
  push Not at hnone
  exact no_induced_p5_of_tree_le_4 htree h12 h2d hdc1 hc12
    hnone.1 (fun h => hn_c1a1 h.symm) (fun h => hn_c2a1 h.symm)
    hnone.2.1 hn_a2c2 hnone.2.2 hnd

end ProofGen.Conjecture199.Kappa2Tree4Deg2P5Kill
