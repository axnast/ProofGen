import ProofGen.Conjecture199.Conjecture199BJFramework
import ProofGen.Conjecture199.Conjecture199BJPetersen
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJCompGlobal

/-!
# WOWII Conjecture 199 — Lemma U + Petersen Exclusion → Lemma V Bridge (Module #102)

Glues `BJFramework` (the cone `Cone G = G + K₁`), `BJPetersen` (Petersen has no
universal vertex), `BJLemma1.IsCycleEmb` (Hamiltonian cycle embedding), and
`BJCompGlobal.NotInK` (1-toughness) into the exact **Satz 3 ⇒ Lemma V** bridge:

1. `cone_connected`: `Cone G` is always connected.
2. `cone_not_isPetersen`: `Cone G` is never isomorphic to the Petersen graph.
3. `cone_indepNum_le`: for `1 ≤ n`, `G.indepNum ≤ n → (Cone G).indepNum ≤ n`.
4. `cone_notInK_of_excess_le_one`: `ExcessLe G 1 → NotInK (Cone G)`.
5. `exists_ham_path_of_cone_ham_cycle`: any Hamiltonian cycle embedding of `Cone G`
   yields an injective spanning path `p : Fin (Fintype.card V) → V` of `G`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVBridge

open SimpleGraph
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJPetersen
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompGlobal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Cone G = G + K₁` is always connected (every vertex is adjacent to `none`). -/
theorem cone_connected (G : SimpleGraph V) : (Cone G).Connected := by
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨fun x y => ?_⟩
  cases x with
  | none =>
    cases y with
    | none => exact SimpleGraph.Reachable.refl none
    | some v => exact (show (Cone G).Adj none (some v) from trivial).reachable
  | some u =>
    cases y with
    | none => exact (show (Cone G).Adj (some u) none from trivial).reachable
    | some v =>
      exact (show (Cone G).Adj (some u) none from trivial).reachable.trans
        (show (Cone G).Adj none (some v) from trivial).reachable

/-- `Cone G = G + K₁` is never isomorphic to the Petersen graph. -/
theorem cone_not_isPetersen (G : SimpleGraph V) : ¬ IsPetersen (Cone G) := by
  apply not_isPetersen_of_universal (x := none)
  intro y hy
  cases y with
  | none => exact absurd rfl hy
  | some _ => trivial

/-- For `1 ≤ n`, `G.indepNum ≤ n → (Cone G).indepNum ≤ n` (Lemma U(3)). -/
theorem cone_indepNum_le {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    (hα : G.indepNum ≤ n) : (Cone G).indepNum ≤ n := by
  classical
  obtain ⟨S, hS⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := Cone G)
  rw [← hS.card_eq]
  by_cases h2 : 2 ≤ S.card
  · have hnone : (none : Option V) ∉ S :=
      universal_not_mem_indep_ge_two hS.isIndepSet h2
    let T : Finset V := Finset.univ.filter (fun v => some v ∈ S)
    have hcard : T.card = S.card := by
      have heq : S = T.image some := by
        ext x
        cases x with
        | none => simp [hnone]
        | some v => simp [T]
      rw [heq, Finset.card_image_of_injective _ (Option.some_injective V)]
    have hT_ind : G.IsIndepSet (T : Set V) := by
      intro u hu v hv hne hadj
      have huS : some u ∈ S := (Finset.mem_filter.mp hu).2
      have hvS : some v ∈ S := (Finset.mem_filter.mp hv).2
      exact hS.isIndepSet huS hvS (fun h => hne (Option.some_injective V h)) hadj
    have hle := hT_ind.card_le_indepNum
    omega
  · omega

/-- `ExcessLe G 1 → NotInK (Cone G)` (Lemma U(1)). -/
theorem cone_notInK_of_excess_le_one {G : SimpleGraph V}
    (hex : ExcessLe G 1) : NotInK (Cone G) :=
  (cone_one_tough_nonempty_iff_excess_le_one (G := G)).mpr hex

/-- Any Hamiltonian cycle embedding of `Cone G` yields an injective spanning
path `p : Fin (Fintype.card V) → V` of `G` (`G` is traceable). -/
theorem exists_ham_path_of_cone_ham_cycle {G : SimpleGraph V}
    {cyc : Fin (Fintype.card (Option V)) → Option V}
    (hcyc : IsCycleEmb (Cone G) (Fintype.card (Option V)) cyc) :
    ∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩)) := by
  classical
  have hL : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hsurj : Function.Surjective cyc :=
    ((Fintype.bijective_iff_injective_and_card cyc).mpr
      ⟨hcyc.2.1, Fintype.card_fin _⟩).2
  obtain ⟨i0, hi0⟩ := hsurj none
  let cyc0 : Fin (Fintype.card (Option V)) → Option V := fun t =>
    cyc ⟨(t.val + i0.val) % Fintype.card (Option V), Nat.mod_lt _ (by omega)⟩
  have hc0 : IsCycleEmb (Cone G) (Fintype.card (Option V)) cyc0 := shiftCycle hcyc i0
  have hzero : cyc0 ⟨0, by omega⟩ = none := by
    change cyc ⟨(0 + i0.val) % Fintype.card (Option V), _⟩ = none
    have hidx : (⟨(0 + i0.val) % Fintype.card (Option V), by
        exact Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card (Option V))) = i0 := by
      apply Fin.ext
      exact by simpa [Nat.zero_add] using Nat.mod_eq_of_lt i0.isLt
    rw [hidx]
    exact hi0
  have hne_none : ∀ k : Fin (Fintype.card V),
      cyc0 ⟨k.val + 1, by omega⟩ ≠ none := by
    intro k hk
    have hEq := hc0.2.1 (hk.trans hzero.symm)
    have hval := congrArg Fin.val hEq
    simp at hval
  let p : Fin (Fintype.card V) → V := fun k =>
    (cyc0 ⟨k.val + 1, by omega⟩).get (Option.isSome_iff_ne_none.mpr (hne_none k))
  have hsome_p : ∀ k : Fin (Fintype.card V),
      some (p k) = cyc0 ⟨k.val + 1, by omega⟩ := fun k => Option.some_get _
  refine ⟨p, ?_, ?_⟩
  · intro a b hab
    have hEq : cyc0 ⟨a.val + 1, by omega⟩ = cyc0 ⟨b.val + 1, by omega⟩ := by
      rw [← hsome_p a, ← hsome_p b, hab]
    have hidx := hc0.2.1 hEq
    apply Fin.ext
    have := congrArg Fin.val hidx
    dsimp at this
    omega
  · intro i hi
    have hadj := hc0.2.2 ⟨i.val + 1, by omega⟩
    have hsucc_eq : cSucc (⟨i.val + 1, by omega⟩ : Fin (Fintype.card (Option V))) =
        ⟨i.val + 2, by omega⟩ := by
      apply Fin.ext
      change (i.val + 1 + 1) % Fintype.card (Option V) = i.val + 2
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsucc_eq, ← hsome_p i, ← hsome_p ⟨i.val + 1, hi⟩] at hadj
    exact hadj

end ProofGen.Conjecture199.BJLemmaVBridge
