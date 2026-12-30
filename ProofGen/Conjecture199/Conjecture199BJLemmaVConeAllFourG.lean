import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBranch3
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBranches12
import ProofGen.Conjecture199.Conjecture199BJLemmaVConeBranch4

/-!
# WOWII Conjecture 199 — Zero-`hmax`, Zero-`hsingle` Master Pullback of ALL 4 Lemma V Branches (Module #237)

Wires **Module #109** (`ConeTraceableFourWay.lemmaV_unconditional_exact_split`),
**Module #233** (`BJLemmaVConeBranch3`), **Module #234** (`BJLemmaVConeBranches12`),
and **Module #236** (`BJLemmaVConeBranch4`) into a **single zero-`hmax`, zero-`hsingle`
master theorem `lemmaV_unconditional_all_four_G_pullback`**:

For ANY connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 2`:
- **Either** `G` is **unconditionally traceable**,
- **Or** in `Cone G = G + K₁` with longest cycle `cyc : Fin L → Option V`,
  universal `i0` (`cyc i0 = none`), connected component `H`, `|AttSet| = κ(G) + 1 ≥ 3`,
  `AlphaLe (Cone G) (|AttSet| + 1)`, `NotInK (Cone G)`, and `¬ IsPetersen (Cone G)`:
  - **Branch 1 (`fdist a b = 2`)** pulled down to `v : V` (`cyc (cSucc a) = some v`),
  - **Branch 2 (`fdist a b = 3`)** pulled down to `v, w : V` (`G.Adj v w`),
  - **Branch 3 (`IsIsolatedCliqueSegment`)** pulled down to `G = Cone G - {none}`, OR
  - **Branch 4 (`¬ IsExcVertex (some vx)` with `(µ)/(φ)` dichotomy)** pulled down
    to `G = Cone G - {none}` (`none ∉ USucc`, `none ∉ WPred`)!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeAllFourG

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJPetersen
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompRev
open ProofGen.Conjecture199.BJCompExc
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompFinalDichotomy
open ProofGen.Conjecture199.BJCompFinalStep4
open ProofGen.Conjecture199.BJCompLemma9V
open ProofGen.Conjecture199.ConeTraceableFourWay
open ProofGen.Conjecture199.BJLemmaVConeBranch3
open ProofGen.Conjecture199.BJLemmaVConeBranches12
open ProofGen.Conjecture199.BJLemmaVConeBranch4
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master zero-`hmax`, zero-`hsingle` Lemma V theorem with `G`-pullback on ALL 4 branches (Module #237).** -/
theorem lemmaV_unconditional_all_four_G_pullback {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 2) :
    (∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩))) ∨
    (∃ (L : ℕ) (cyc : Fin L → Option V) (i0 : Fin L) (H : Finset (Option V)),
      IsLongestCycle (Cone G) L cyc ∧
      L < Fintype.card (Option V) ∧
      (Cone G).Connected ∧
      ¬ IsPetersen (Cone G) ∧
      NotInK (Cone G) ∧
      vertexConnectivity (Cone G) = vertexConnectivity G + 1 ∧
      3 ≤ vertexConnectivity (Cone G) ∧
      G.indepNum = vertexConnectivity G + 2 ∧
      (Cone G).indepNum = vertexConnectivity G + 2 ∧
      cyc i0 = none ∧
      H.Nonempty ∧
      (none : Option V) ∉ H ∧
      ((Cone G).induce (H : Set (Option V))).Connected ∧
      (AttSet (Cone G) cyc H).card = vertexConnectivity G + 1 ∧
      AlphaLe (Cone G) ((AttSet (Cone G) cyc H).card + 1) ∧
      3 ≤ (AttSet (Cone G) cyc H).card ∧
      AttIdx (Cone G) cyc H i0 ∧
      (∀ k : Fin L, k ≠ i0 → (Cone G).Adj (cyc i0) (cyc k)) ∧
      ((∃ (a b : Fin L) (v : V),
          IsNextAtt (Cone G) cyc H a b ∧ fdist a b = 2 ∧
          cSucc a ≠ i0 ∧ cyc (cSucc a) = some v ∧
          cSucc a ∈ (AttSet (Cone G) cyc H).image (@cSucc L) ∩
                    (AttSet (Cone G) cyc H).image (@cPred L) ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (some v) h) ∧
          (∀ u ∈ USucc (Cone G) cyc H, u ≠ some v → ¬ (Cone G).Adj (some v) u) ∧
          (∀ w ∈ WPred (Cone G) cyc H, w ≠ some v → ¬ (Cone G).Adj (some v) w)) ∨
       (∃ (a b : Fin L) (v w : V),
          IsNextAtt (Cone G) cyc H a b ∧ fdist a b = 3 ∧
          cSucc a ≠ i0 ∧ cPred b ≠ i0 ∧
          cyc (cSucc a) = some v ∧ cyc (cPred b) = some w ∧
          G.Adj v w ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (some v) h) ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (some w) h) ∧
          (∀ u ∈ USucc (Cone G) cyc H, u ≠ some v → ¬ (Cone G).Adj (some v) u) ∧
          (∀ z ∈ WPred (Cone G) cyc H, z ≠ some w → ¬ (Cone G).Adj (some w) z)) ∨
       (∃ a0 b0 : Fin L,
          IsIsolatedCliqueSegment (Cone G) cyc H a0 b0 ∧
          (∀ x : Fin L, InInner a0 b0 x →
            (Cone G).Adj (cyc i0) (cyc x) ∧
            (Cone G).Adj (cyc x) (cyc (cSucc a0)) ∧
            (Cone G).Adj (cyc x) (cyc (cPred b0)) ∧
            (∀ h ∈ H, ¬ (Cone G).Adj (cyc x) h) ∧
            (∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a0) → ¬ (Cone G).Adj (cyc x) u) ∧
            (∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b0) → ¬ (Cone G).Adj (cyc x) w) ∧
            (∀ k : Fin L, ∀ v w : V, cyc x = some v → cyc k = some w → G.Adj v w →
              k ≠ i0 ∧ (k = cSucc a0 ∨ k = cPred b0 ∨ InInner a0 b0 k ∨
                (AttIdx (Cone G) cyc H k ∧ k ≠ i0))))) ∨
       (∃ vx : V,
          ¬ IsExcVertex (Cone G) cyc H (some vx) ∧
          ((some vx ∈ WPred (Cone G) cyc H ∧
            ((∃ p ∈ Pstar (Cone G) cyc H (some vx),
                ∃ vu : V, some vu ∈ USucc (Cone G) cyc H \ Ustar (Cone G) cyc H (some vx) ∧
                  (Cone G).Adj p (some vu) ∧
                  (p = none ∨ ∃ vp : V, p = some vp ∧ G.Adj vp vu)) ∨
             (∃ p1 ∈ Pstar (Cone G) cyc H (some vx),
                ∃ p2 ∈ Pstar (Cone G) cyc H (some vx),
                  p1 ≠ p2 ∧ (Cone G).Adj p1 p2 ∧
                  (p1 = none ∨ p2 = none ∨
                    ∃ v1 v2 : V, p1 = some v1 ∧ p2 = some v2 ∧ G.Adj v1 v2)))) ∨
           (some vx ∈ USucc (Cone G) cyc H ∧
            ((∃ q ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
                ∃ vw : V, some vw ∈ WPred (Cone G) cyc H \ Ustar (Cone G) (revCyc cyc) H (some vx) ∧
                  (Cone G).Adj q (some vw) ∧
                  (q = none ∨ ∃ vq : V, q = some vq ∧ G.Adj vq vw)) ∨
             (∃ q1 ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
                ∃ q2 ∈ Pstar (Cone G) (revCyc cyc) H (some vx),
                  q1 ≠ q2 ∧ (Cone G).Adj q1 q2 ∧
                  (q1 = none ∨ q2 = none ∨
                    ∃ v1 v2 : V, q1 = some v1 ∧ q2 = some v2 ∧ G.Adj v1 v2)))))))) := by
  rcases lemmaV_unconditional_exact_split hG hκ2 hcard3 hex hα with htr | hrest
  · exact Or.inl htr
  · right
    obtain ⟨L, cyc, i0, H, hmax, hlt, hcc, hnp, hnk, hκeq, hκ3, hαG, hαC, hi0,
      hHne, hnone_notH, hHconn, _, _, hAttEq, hAlpha, h3, hi0_att, _, hnone_U, hnone_W, huniv, hfour⟩ := hrest
    have hAttNe : (AttSet (Cone G) cyc H).Nonempty := Finset.card_pos.mp (by omega)
    have hne1 : (AttSet (Cone G) cyc H).card ≠ 1 := by omega
    refine ⟨L, cyc, i0, H, hmax, hlt, hcc, hnp, hnk, hκeq, hκ3, hαG, hαC, hi0,
      hHne, hnone_notH, hHconn, hAttEq, hAlpha, h3, hi0_att, huniv, ?_⟩
    rcases hfour with ⟨a, b, hnext, hf2, heq, hnoH, hnoU, hnoW⟩ |
        ⟨a, b, hnext, hf3, _, hadj, hnoHu, hnoHw, hnoU, hnoW⟩ |
        ⟨a0, b0, hiso⟩ | ⟨x, hxUW, hnotExc, hdich⟩
    · obtain ⟨v, hv⟩ := cone_branch1_drop_none hmax hi0 hi0_att hnext hf2 heq hnoH hnoU hnoW
      exact Or.inl ⟨a, b, v, hnext, hf2, hv⟩
    · obtain ⟨v, w, hvw⟩ := cone_branch2_drop_none hmax hi0 hi0_att hnext hf3 hadj hnoHu hnoHw hnoU hnoW
      exact Or.inr (Or.inl ⟨a, b, v, w, hnext, hf3, hvw⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a0, b0, hiso, fun x hx => ?_⟩))
      have h3a := cone_isolatedClique_inInner_adj_all_three huniv hi0_att hiso hx
      have hno := cone_isolatedClique_inInner_no_off_H hiso hx
      exact ⟨h3a.1, h3a.2.1, h3a.2.2.1, hno.1, hno.2.1, hno.2.2,
        fun k v w hv hw hadj =>
          cone_isolatedClique_drop_none_cycle_nbrs hmax hne1 hAttNe hi0 hiso hx hv hw hadj⟩
    · obtain ⟨vx, _, hnotExc', hdich'⟩ := cone_branch4_drop_none hnone_U hnone_W hxUW hnotExc hdich
      exact Or.inr (Or.inr (Or.inr ⟨vx, hnotExc', hdich'⟩))

end ProofGen.Conjecture199.BJLemmaVConeAllFourG
