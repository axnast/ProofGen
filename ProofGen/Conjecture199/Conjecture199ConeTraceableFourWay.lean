import ProofGen.Conjecture199.Conjecture199ConeChvatalErdos

/-!
# WOWII Conjecture 199 — Unconditional Zero-`hmax` Lemma V Master Theorem (Module #109)

Eliminates the `(hmax : IsLongestCycle (Cone G) L cyc)` hypothesis from
`BJLemmaVFinal.lemmaV_traceable_or_four_way` (Module #104),
`BJLemmaVConeAtt` (Module #105), and `BJLemmaVExact` (Module #107) using
`ChvatalErdos.exists_longest_cycle_cone` (Module #108).

**Theorem `lemmaV_unconditional_exact_split`:**
For ANY connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 2`:
- **Either** `G` is **unconditionally traceable** (explicit injective spanning path
  `Fin |V| → V`),
- **Or** ALL of the following hold simultaneously for some non-Hamiltonian longest
  cycle `cyc : Fin L → Option V` of `Cone G = G + K₁`, universal index `i0`, and
  connected off-cycle component `H`:
  - `κ(Cone G) = κ(G) + 1 ≥ 3`,
  - `G.indepNum = κ(G) + 2`,
  - `(Cone G).indepNum = κ(G) + 2`,
  - `¬ IsPetersen (Cone G)` and `NotInK (Cone G)`,
  - `cyc i0 = none`, `none ∉ H`, `i0 ∈ AttSet`, `none ∈ Vatt`, `none ∉ USucc`, `none ∉ WPred`,
  - `|AttSet| = κ(G) + 1 ≥ 3`, and
  - one of the 4 exact Bigalke–Jung structural regimes holds (length-1 / length-2 /
    isolated clique segment / fully discharged `(µ)/(φ)` dichotomy).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.ConeTraceableFourWay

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
open ProofGen.Conjecture199.BJLemmaVFinal
open ProofGen.Conjecture199.BJLemmaVConeAtt
open ProofGen.Conjecture199.BJLemmaVConeIndep
open ProofGen.Conjecture199.BJLemmaVExact
open ProofGen.Conjecture199.BJLemmaVKappa
open ProofGen.Conjecture199.ChvatalErdos
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional Zero-`hmax` Lemma V Master Theorem (Module #109):**
Every connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 2` is either traceable or satisfies the exact equality slice and
4-way Bigalke–Jung decomposition in `Cone G = G + K₁`. -/
theorem lemmaV_unconditional_exact_split {G : SimpleGraph V}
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
      (∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) ∧
      (∀ x ∈ H, ∀ y, y ∉ H → (Cone G).Adj x y → ∃ i : Fin L, cyc i = y) ∧
      (AttSet (Cone G) cyc H).card = vertexConnectivity G + 1 ∧
      AlphaLe (Cone G) ((AttSet (Cone G) cyc H).card + 1) ∧
      3 ≤ (AttSet (Cone G) cyc H).card ∧
      AttIdx (Cone G) cyc H i0 ∧
      (none : Option V) ∈ Vatt (Cone G) cyc H ∧
      (none : Option V) ∉ USucc (Cone G) cyc H ∧
      (none : Option V) ∉ WPred (Cone G) cyc H ∧
      (∀ k : Fin L, k ≠ i0 → (Cone G).Adj (cyc i0) (cyc k)) ∧
      ((∃ a b : Fin L, IsNextAtt (Cone G) cyc H a b ∧ fdist a b = 2 ∧
          cSucc a = cPred b ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (cyc (cSucc a)) h) ∧
          (∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a) →
            ¬ (Cone G).Adj (cyc (cSucc a)) u) ∧
          (∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b) →
            ¬ (Cone G).Adj (cyc (cSucc a)) w)) ∨
       (∃ a b : Fin L, IsNextAtt (Cone G) cyc H a b ∧ fdist a b = 3 ∧
          cSucc (cSucc a) = cPred b ∧
          (Cone G).Adj (cyc (cSucc a)) (cyc (cPred b)) ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (cyc (cSucc a)) h) ∧
          (∀ h ∈ H, ¬ (Cone G).Adj (cyc (cPred b)) h) ∧
          (∀ u ∈ USucc (Cone G) cyc H, u ≠ cyc (cSucc a) →
            ¬ (Cone G).Adj (cyc (cSucc a)) u) ∧
          (∀ w ∈ WPred (Cone G) cyc H, w ≠ cyc (cPred b) →
            ¬ (Cone G).Adj (cyc (cPred b)) w)) ∨
       (∃ a0 b0 : Fin L, IsIsolatedCliqueSegment (Cone G) cyc H a0 b0) ∨
       (∃ x : Option V,
          x ∈ USucc (Cone G) cyc H ∪ WPred (Cone G) cyc H ∧
          ¬ IsExcVertex (Cone G) cyc H x ∧
          ((x ∈ WPred (Cone G) cyc H ∧
              ((∃ p ∈ Pstar (Cone G) cyc H x,
                  ∃ u ∈ USucc (Cone G) cyc H \ Ustar (Cone G) cyc H x,
                    (Cone G).Adj p u) ∨
               (∃ p1 ∈ Pstar (Cone G) cyc H x,
                  ∃ p2 ∈ Pstar (Cone G) cyc H x,
                    p1 ≠ p2 ∧ (Cone G).Adj p1 p2))) ∨
           (x ∈ USucc (Cone G) cyc H ∧
              ((∃ q ∈ Pstar (Cone G) (revCyc cyc) H x,
                  ∃ w ∈ WPred (Cone G) cyc H \ Ustar (Cone G) (revCyc cyc) H x,
                    (Cone G).Adj q w) ∨
               (∃ q1 ∈ Pstar (Cone G) (revCyc cyc) H x,
                  ∃ q2 ∈ Pstar (Cone G) (revCyc cyc) H x,
                    q1 ≠ q2 ∧ (Cone G).Adj q1 q2))))))) := by
  obtain ⟨L, cyc, hmax⟩ := exists_longest_cycle_cone hG (by omega)
  rcases lemmaV_traceable_or_four_way hG hκ2 hcard3 hex hα hmax with htr | hrest
  · exact Or.inl htr
  · right
    obtain ⟨hlt, hcc, hnp, hnk, hκ3, hαc, ⟨i0, hi0⟩,
      H, hHne, hnone_notH, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, hfour⟩ := hrest
    obtain ⟨h, hhH⟩ := hHne
    obtain ⟨T, hTcard, hTind⟩ :=
      cone_S1_pullback_G hmax hHconn hHdisj hi0 hhH hnone_notH
    have hα_ge : (AttSet (Cone G) cyc H).card + 1 ≤ G.indepNum := by
      have := hTind.card_le_indepNum
      omega
    have hκ_succ : vertexConnectivity G + 1 ≤ vertexConnectivity (Cone G) :=
      cone_vertexConnectivity_ge_succ hG (le_refl _) (vertexConnectivity_lt_card hG (by omega))
    have hcone_indep_ge : G.indepNum ≤ (Cone G).indepNum := by
      obtain ⟨S, hS⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
      let S' : Finset (Option V) := S.image some
      have hS'card : S'.card = S.card :=
        Finset.card_image_of_injective _ (Option.some_injective V)
      have hS'ind : (Cone G).IsIndepSet (S' : Set (Option V)) := by
        intro x hx y hy hxy hadj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have huv : u ≠ v := fun h => hxy (congrArg some h)
        exact hS.isIndepSet hu hv huv hadj
      have hle := hS'ind.card_le_indepNum
      rw [hS'card, hS.card_eq] at hle
      exact hle
    have hatt : AttIdx (Cone G) cyc H i0 :=
      universal_attIdx hi0 ⟨h, hhH⟩ hnone_notH
    exact ⟨L, cyc, i0, H, hmax, hlt, hcc, hnp, hnk, by omega, hκ3, by omega, by omega,
      hi0, ⟨h, hhH⟩, hnone_notH, hHconn, hHdisj, hHno, by omega, hAlpha, h3,
      hatt, mem_Vatt.mpr ⟨i0, hatt, hi0⟩,
      universal_not_mem_USucc hmax hHconn hHdisj hi0 ⟨h, hhH⟩ hnone_notH,
      universal_not_mem_WPred hmax hHconn hHdisj hi0 ⟨h, hhH⟩ hnone_notH,
      fun k hk => universal_adj_all_cycle_ne hmax.1.2.1 hi0 hk, hfour⟩

end ProofGen.Conjecture199.ConeTraceableFourWay
