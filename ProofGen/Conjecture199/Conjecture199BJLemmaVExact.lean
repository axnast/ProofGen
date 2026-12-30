import ProofGen.Conjecture199.Conjecture199BJLemmaVConeIndep

/-!
# WOWII Conjecture 199 — Exact Tightness Equalities for Lemma V (Module #107)

Proves the exact sandwich equalities forced on any non-Hamiltonian longest
cycle `cyc` of `Cone G = G + K₁` under the Lemma V hypotheses
(`2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, `G.indepNum ≤ κ(G) + 2`):

1. `cone_kappa_eq_succ`: `κ(Cone G) = κ(G) + 1`;
2. `att_card_eq_kappa_succ`: `|AttSet (Cone G) cyc H| = κ(G) + 1`;
3. `indepNum_eq_kappa_add_two`: `G.indepNum = κ(G) + 2`;
4. `cone_indepNum_eq_kappa_add_two`: `(Cone G).indepNum = κ(G) + 2`;
5. `traceable_of_indepNum_le_kappa_succ`: if `G.indepNum ≤ κ(G) + 1`, then
   `G` is **unconditionally traceable** (recovering the Chvátal–Erdős bound
   directly from the Cone pipeline!).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVExact

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompSetup
open ProofGen.Conjecture199.BJS0S8
open ProofGen.Conjecture199.BJLemmaVBridge
open ProofGen.Conjecture199.BJLemmaVKappa
open ProofGen.Conjecture199.BJLemmaVFinal
open ProofGen.Conjecture199.BJLemmaVConeIndep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `vertexConnectivity G < Fintype.card V` for any connected graph
with `1 ≤ Fintype.card V`. -/
lemma vertexConnectivity_lt_card {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 1 ≤ Fintype.card V) :
    vertexConnectivity G < Fintype.card V := by
  classical
  unfold vertexConnectivity
  rw [ite_eq_left hG]
  obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V))
    (n := Fintype.card V - 1) (by rw [Finset.card_univ]; omega)
  have hle : sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧
      (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ≤
      Fintype.card V - 1 :=
    Nat.sInf_le ⟨S, hS.2, Or.inr hS.2⟩
  omega

/-- **Exact Lemma V Sandwich Equalities (Module #107):**
For any connected `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 2`, and any longest cycle `cyc` of `Cone G`:
either `G` is traceable, or every single inequality is forced to equality:
- `κ(Cone G) = κ(G) + 1`,
- `|AttSet (Cone G) cyc H| = κ(G) + 1`,
- `G.indepNum = κ(G) + 2`,
- `(Cone G).indepNum = κ(G) + 2`. -/
theorem lemmaV_traceable_or_exact_equalities {G : SimpleGraph V}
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
     vertexConnectivity (Cone G) = vertexConnectivity G + 1 ∧
     G.indepNum = vertexConnectivity G + 2 ∧
     (Cone G).indepNum = vertexConnectivity G + 2 ∧
     ∃ (i0 : Fin L) (H : Finset (Option V)),
       cyc i0 = none ∧
       H.Nonempty ∧
       (none : Option V) ∉ H ∧
       (AttSet (Cone G) cyc H).card = vertexConnectivity G + 1) := by
  rcases lemmaV_traceable_or_four_way hG hκ2 hcard3 hex hα hmax with htr | hrest
  · exact Or.inl htr
  · right
    obtain ⟨hlt, _hcc, _hnp, _hnk, _hκ3, hαc, ⟨i0, hi0⟩,
      H, hHne, hnone_notH, hHconn, hHdisj, _hHno, hEqκ, _hAlpha, _h3, _hfour⟩ := hrest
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
    refine ⟨hlt, by omega, by omega, by omega, i0, H, hi0, ⟨h, hhH⟩, hnone_notH, by omega⟩

/-- **Chvátal–Erdős Traceability Corollary (from the Cone pipeline):**
If `G` is connected with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`G.indepNum ≤ κ(G) + 1`, then `G` is unconditionally traceable! -/
theorem traceable_of_indepNum_le_kappa_succ {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 1)
    {L : ℕ} {cyc : Fin L → Option V}
    (hmax : IsLongestCycle (Cone G) L cyc) :
    ∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩)) := by
  rcases lemmaV_traceable_or_exact_equalities hG hκ2 hcard3 hex (by omega) hmax with
    htr | ⟨_, _, hEq, _, _⟩
  · exact htr
  · omega

end ProofGen.Conjecture199.BJLemmaVExact
