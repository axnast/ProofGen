import ProofGen.Conjecture199.Conjecture199BJLemmaVConeR3ShortMulti
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2FourWay
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeShortOffFinal

/-!
# WOWII Conjecture 199 — Zero-`hsingle` `Cone G` Short-Segment Master Reduction (`r ≥ 4, L ≥ 10`) (Module #231)

Combines **Module #230** (`cone_r3_short_impossible_multi`), **Module #170**
(`short_len_range_2r2_to_3r_multi`), **Module #229**
(`cone_L2r2_elim_shared_i0_three_way`), and **Module #222**
(`cone_short_off_walk_dichotomy_uncond`) into a single self-contained
zero-`hsingle` master reduction for the entire `Cone G` short-segment regime:

- **`cone_short_forces_r_ge_4_L_ge_10_multi`**:
  Every `Cone G` short-segment configuration with `κ = 3` (or `r = 3 ⇒ κ = 3`),
  `3 ≤ r`, `AlphaLe G (r + 1)`, `NotInK G`, and universal `i0` **must satisfy**:
  1. **`4 ≤ (AttSet G cyc H).card`**,
  2. **`10 ≤ L`**,
  3. **`2 * (AttSet G cyc H).card + 2 ≤ L ∧ L ≤ 3 * (AttSet G cyc H).card`**, AND
  4. **Either** `2 * r + 2 < L`, **or** `L = 2 * r + 2` and one of the 3 surviving
     cases of #229 holds (`seg0` only, `segLast` only, or Case 4)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeShortRGe4

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompLemma13RangeMulti
open ProofGen.Conjecture199.BJLemmaVConeR3ShortMulti
open ProofGen.Conjecture199.BJLemmaVConeL2r2FourWay
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hsingle` `Cone G` short-segment reduction (Module #231):**
Eliminates `r = 3` unconditionally via #230, forcing `r ≥ 4`, `10 ≤ L`,
`2r + 2 ≤ L ≤ 3r`, and reducing `L = 2r + 2` to the 3 surviving cases of #229! -/
theorem cone_short_forces_r_ge_4_L_ge_10_multi {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hG : G.Connected)
    (hκ : 3 ≤ vertexConnectivity G)
    (hκ_eq : (AttSet G cyc H).card = 3 → vertexConnectivity G = 3)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ a b : Fin L, IsNextAtt G cyc H a b → fdist a b ≤ 3)
    (htough : NotInK G)
    {i0 a1 alast : Fin L}
    (hi0A : i0 ∈ AttSet G cyc H)
    (huniv0 : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hunivH : ∀ h ∈ H, G.Adj (cyc i0) h)
    (hi0_next : IsNextAtt G cyc H i0 a1)
    (hlast_next : IsNextAtt G cyc H alast i0)
    (hdeg2 : ∀ i : Fin L, i ≠ i0 →
      ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, y ≠ cyc i0 ∧ G.Adj (cyc i) y)
    (hconn_m : ∀ i : Fin L, i ≠ i0 →
      (G.induce (({cyc i0, cyc i} : Finset V) : Set V)ᶜ).Connected) :
    4 ≤ (AttSet G cyc H).card ∧
    10 ≤ L ∧
    2 * (AttSet G cyc H).card + 2 ≤ L ∧
    L ≤ 3 * (AttSet G cyc H).card ∧
    (2 * (AttSet G cyc H).card + 2 < L ∨
      (L = 2 * (AttSet G cyc H).card + 2 ∧
        ((fdist alast i0 = 2 ∧ fdist i0 a1 = 3) ∨
         (fdist alast i0 = 3 ∧ fdist i0 a1 = 2) ∨
         (fdist alast i0 = 2 ∧ fdist i0 a1 = 2)))) := by
  have hr4 : 4 ≤ (AttSet G cyc H).card := by
    by_contra hlt
    have hr_eq : (AttSet G cyc H).card = 3 := by omega
    exact cone_r3_short_impossible_multi hmax hconn hdisj hHno hG (hκ_eq hr_eq) hHne
      hr_eq halpha hshort htough hi0A huniv0 hunivH hdeg2 hconn_m
  have hrange := short_len_range_2r2_to_3r_multi hmax hconn hdisj hHno hHne
    (by omega) hshort htough
  refine ⟨hr4, by omega, hrange.1, hrange.2, ?_⟩
  by_cases hgt : 2 * (AttSet G cyc H).card + 2 < L
  · exact Or.inl hgt
  · have hL2r2 : L = 2 * (AttSet G cyc H).card + 2 := by omega
    rcases cone_L2r2_elim_shared_i0_three_way hG hκ hmax hconn hdisj hHno hHne
      hr3 halpha hshort hL2r2 htough huniv0 hi0_next hlast_next with h1 | h2 | ⟨hl, hr, _, _⟩
    · exact Or.inr ⟨hL2r2, Or.inl h1⟩
    · exact Or.inr ⟨hL2r2, Or.inr (Or.inl h2)⟩
    · exact Or.inr ⟨hL2r2, Or.inr (Or.inr ⟨hl, hr⟩)⟩

end ProofGen.Conjecture199.BJLemmaVConeShortRGe4
