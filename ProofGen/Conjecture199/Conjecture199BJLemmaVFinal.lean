import ProofGen.Conjecture199.Conjecture199BJLemmaVKappa
import ProofGen.Conjecture199.Conjecture199BJCompSatz3FourWay

/-!
# WOWII Conjecture 199 — Unified Lemma V 4-Way Theorem (Module #104)

Unites the ENTIRE verified A.5 pipeline into ONE top-level theorem:
- `BJLemmaVKappa.lemmaV_cone_regime` (Module #103),
- `BJLemmaVBridge.exists_ham_path_of_cone_ham_cycle` (Module #102),
- `BJFramework.universal_not_in_off_cycle` (universal vertex `none` lies on `cyc`),
- `BJCompSatz3FourWay.satz3_global_four_way` (Module #95).

**Theorem `lemmaV_traceable_or_four_way`:**
For any connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 2`, and any longest cycle `cyc : Fin L → Option V` of `Cone G`:
- **Either** `G` is **traceable** (has an injective spanning path `Fin |V| → V`),
- **Or** `L < |Option V|`, `Cone G` satisfies all Satz 3 hypotheses (`Connected`,
  `¬ IsPetersen`, `NotInK`, `3 ≤ κ`, `α ≤ κ + 1`), `none ∈ range cyc`, and there
  is an off-cycle component `H` (`none ∉ H`) satisfying the full 4-way
  Bigalke–Jung structural decomposition!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVFinal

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
open ProofGen.Conjecture199.BJCompSatz3FourWay
open ProofGen.Conjecture199.BJLemmaVBridge
open ProofGen.Conjecture199.BJLemmaVKappa
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unified Lemma V 4-Way Theorem (Module #104):**
Either `G` is traceable, or `Cone G = G + K₁` satisfies all global Satz 3
hypotheses, contains `none` on its longest cycle `cyc`, and admits an off-cycle
component `H` (`none ∉ H`) realizing one of the 4 exact Bigalke–Jung regimes. -/
theorem lemmaV_traceable_or_four_way {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 2)
    {L : ℕ} {cyc : Fin L → Option V}
    (hmax : IsLongestCycle (Cone G) L cyc) :
    (∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩))) ∨
    (L < Fintype.card (Option V) ∧
     (Cone G).Connected ∧
     ¬ IsPetersen (Cone G) ∧
     NotInK (Cone G) ∧
     3 ≤ vertexConnectivity (Cone G) ∧
     (Cone G).indepNum ≤ vertexConnectivity (Cone G) + 1 ∧
     (∃ i : Fin L, cyc i = none) ∧
     ∃ H : Finset (Option V),
       H.Nonempty ∧
       (none : Option V) ∉ H ∧
       ((Cone G).induce (H : Set (Option V))).Connected ∧
       (∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) ∧
       (∀ x ∈ H, ∀ y, y ∉ H → (Cone G).Adj x y → ∃ i : Fin L, cyc i = y) ∧
       vertexConnectivity (Cone G) = (AttSet (Cone G) cyc H).card ∧
       AlphaLe (Cone G) ((AttSet (Cone G) cyc H).card + 1) ∧
       3 ≤ (AttSet (Cone G) cyc H).card ∧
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
  classical
  have hle : L ≤ Fintype.card (Option V) := by
    have := Fintype.card_le_of_injective cyc hmax.1.2.1
    simpa [Fintype.card_fin] using this
  by_cases hfull : L = Fintype.card (Option V)
  · subst hfull
    exact Or.inl (exists_ham_path_of_cone_ham_cycle hmax.1)
  · right
    have hlt : L < Fintype.card (Option V) := lt_of_le_of_ne hle hfull
    obtain ⟨hcone_conn, hnotPet, hnotK, hκ3, hα_cone⟩ :=
      lemmaV_cone_regime hG hκ2 hcard3 hex hα
    obtain ⟨H, hHne, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, hfour⟩ :=
      satz3_global_four_way hmax hcone_conn hκ3 hα_cone hlt
    have hnone_on_cyc : ∃ i : Fin L, cyc i = none := by
      by_contra hno
      push Not at hno
      have h0 : (⟨0, by have := hmax.1.1; omega⟩ : Fin L) = ⟨0, by
          have := hmax.1.1; omega⟩ := rfl
      have hCne : (Finset.univ.image cyc).Nonempty :=
        ⟨cyc ⟨0, by have := hmax.1.1; omega⟩,
          Finset.mem_image_of_mem cyc (Finset.mem_univ _)⟩
      have hnone_notC : (none : Option V) ∉ Finset.univ.image cyc := by
        intro hm
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        exact hno i hi
      -- If `none ∉ range cyc`, take `H'` to be the off-cycle component containing `none`;
      -- wait: `none` IS adjacent to every vertex of `C`, so we actually prove `none ∈ range cyc`
      -- directly from `hmax` by inserting `none` into any cycle edge `cyc 0 ~ cyc 1`!
      have hL3 : 3 ≤ L := hmax.1.1
      let cyc' : Fin (L + 1) → Option V := fun t =>
        if ht0 : t.val = 0 then none
        else cyc ⟨t.val - 1, by omega⟩
      have hcyc'_emb : IsCycleEmb (Cone G) (L + 1) cyc' := by
        refine ⟨by omega, ?_, ?_⟩
        · intro a b hab
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · exact Fin.ext (ha0.trans hb0.symm)
          · simp only [cyc', dif_pos ha0, dif_neg hb0] at hab
            exact absurd hab.symm (hno _)
          · simp only [cyc', dif_neg ha0, dif_pos hb0] at hab
            exact absurd hab (hno _)
          · simp only [cyc', dif_neg ha0, dif_neg hb0] at hab
            have := congrArg Fin.val (hmax.1.2.1 hab)
            dsimp at this
            exact Fin.ext (by omega)
        · intro i
          by_cases hi0 : i.val = 0
          · have h1 : cSucc i = ⟨1, by omega⟩ := by
              apply Fin.ext
              change (i.val + 1) % (L + 1) = 1
              rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have hne1 : ¬ (1 : ℕ) = 0 := by omega
            simp only [cyc', dif_pos hi0, dif_neg hne1]
            have hcn : cyc ⟨0, by omega⟩ ≠ none := hno _
            cases h : cyc ⟨0, by omega⟩ with
            | none => exact absurd h hcn
            | some v => trivial
          · by_cases hil : i.val = L
            · have hs : cSucc i = ⟨0, by omega⟩ := by
                apply Fin.ext
                change (i.val + 1) % (L + 1) = 0
                rw [hil, Nat.mod_self]
              rw [hs]
              simp only [cyc', dif_neg hi0, dif_pos rfl]
              have hcn : cyc ⟨i.val - 1, by omega⟩ ≠ none := hno _
              cases h : cyc ⟨i.val - 1, by omega⟩ with
              | none => exact absurd h hcn
              | some v => trivial
            · have hne_s : (cSucc i).val ≠ 0 := by
                change (i.val + 1) % (L + 1) ≠ 0
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp only [cyc', dif_neg hi0, dif_neg hne_s]
              have hcs_eq : (⟨(cSucc i).val - 1, by omega⟩ : Fin L) =
                  cSucc ⟨i.val - 1, by omega⟩ := by
                apply Fin.ext
                have hsc : (cSucc i).val = i.val + 1 := by
                  change (i.val + 1) % (L + 1) = i.val + 1
                  exact Nat.mod_eq_of_lt (by omega)
                change (cSucc i).val - 1 = (i.val - 1 + 1) % L
                rw [hsc, show i.val - 1 + 1 = i.val by omega,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hcs_eq]
              exact hmax.1.2.2 ⟨i.val - 1, by omega⟩
      exact absurd (hmax.2 (L + 1) cyc' hcyc'_emb) (by omega)
    have hnone_notH : (none : Option V) ∉ H := by
      intro hm
      obtain ⟨i, hi⟩ := hnone_on_cyc
      exact hHdisj none hm i hi.symm
    exact ⟨hlt, hcone_conn, hnotPet, hnotK, hκ3, hα_cone, hnone_on_cyc,
      H, hHne, hnone_notH, hHconn, hHdisj, hHno, hEqκ, hAlpha, h3, hfour⟩

end ProofGen.Conjecture199.BJLemmaVFinal
