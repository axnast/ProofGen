import ProofGen.Conjecture199.Conjecture199BJLemmaVBridge

/-!
# WOWII Conjecture 199 — Cone Connectivity & Lemma V 4-Way Bridge (Module #103)

Completes the exact connectivity bridge `k ≤ vertexConnectivity G → k + 1 ≤
vertexConnectivity (Cone G)` (in particular `2 ≤ κ(G) → 3 ≤ κ(Cone G)`):
1. `cone_vertexConnectivity_ge_succ`: for any connected graph `G` with
   `k ≤ vertexConnectivity G` and `k < Fintype.card V`,
   `k + 1 ≤ vertexConnectivity (Cone G)`.
2. `cone_vertexConnectivity_ge_three`: specialization to `k = 2`.
3. `lemmaV_cone_regime`: for any connected graph `G` with `2 ≤ κ(G)`,
   `3 ≤ |V|`, `ExcessLe G 1`, and `G.indepNum ≤ κ(G) + 2`:
   `Cone G` is connected, not Petersen, `1`-tough (`NotInK`), has
   `3 ≤ vertexConnectivity (Cone G)`, and has
   `(Cone G).indepNum ≤ vertexConnectivity (Cone G) + 1`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVKappa

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJPetersen
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `none ∉ S`, then `(Cone G) - S` is connected (every vertex is adjacent
to `none`). -/
lemma cone_del_connected_of_none_notMem {G : SimpleGraph V}
    {S : Finset (Option V)} (hnone : (none : Option V) ∉ S) :
    ((Cone G).induce ((S : Set (Option V))ᶜ)).Connected := by
  let w : {y : Option V // y ∈ (S : Set (Option V))ᶜ} := ⟨none, hnone⟩
  have : Nonempty {y : Option V // y ∈ (S : Set (Option V))ᶜ} := ⟨w⟩
  refine ⟨fun a b => ?_⟩
  have hto : ∀ z : {y : Option V // y ∈ (S : Set (Option V))ᶜ},
      ((Cone G).induce ((S : Set (Option V))ᶜ)).Reachable z w := by
    rintro ⟨y, hy⟩
    cases y with
    | none => exact SimpleGraph.Reachable.refl w
    | some v => exact (show ((Cone G).induce ((S : Set (Option V))ᶜ)).Adj ⟨some v, hy⟩ w
        from trivial).reachable
  exact (hto a).trans (hto b).symm

/-- If `none ∈ S`, then `(Cone G) - S` is connected whenever `G - R` is
connected, where `R = {v | some v ∈ S}`. -/
lemma cone_del_connected_of_none_mem {G : SimpleGraph V}
    {S : Finset (Option V)} (hnone : (none : Option V) ∈ S)
    (hG : (G.induce (({v : V | some v ∈ S} : Set V)ᶜ)).Connected) :
    ((Cone G).induce ((S : Set (Option V))ᶜ)).Connected := by
  let R : Set V := {v : V | some v ∈ S}
  let ι : {x : V // x ∈ Rᶜ} → {y : Option V // y ∈ (S : Set (Option V))ᶜ} :=
    fun ⟨x, hx⟩ => ⟨some x, fun hm => hx hm⟩
  have hsurj : Function.Surjective ι := by
    rintro ⟨y, hy⟩
    cases y with
    | none => exact absurd hnone hy
    | some v => exact ⟨⟨v, fun hm => hy hm⟩, rfl⟩
  have : Nonempty {y : Option V // y ∈ (S : Set (Option V))ᶜ} := by
    obtain ⟨x⟩ := hG.nonempty
    exact ⟨ι x⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  obtain ⟨w⟩ := hG.preconnected a' b'
  exact ⟨w.map ⟨ι, fun {u v} huv => huv⟩⟩

/-- **Cone connectivity jump:** if `G` is connected, `k ≤ vertexConnectivity G`,
and `k < Fintype.card V`, then `k + 1 ≤ vertexConnectivity (Cone G)`. -/
theorem cone_vertexConnectivity_ge_succ {G : SimpleGraph V} {k : ℕ}
    (hG : G.Connected) (hκ : k ≤ vertexConnectivity G)
    (hcard : k < Fintype.card V) :
    k + 1 ≤ vertexConnectivity (Cone G) := by
  classical
  have hcone_conn : (Cone G).Connected := cone_connected G
  have hopt_card : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  unfold vertexConnectivity
  rw [ite_eq_left hcone_conn]
  have hne : ({m : ℕ | ∃ S : Finset (Option V), S.card = m ∧
      (¬ ((Cone G).induce ((S : Set (Option V))ᶜ)).Connected ∨
        S.card = Fintype.card (Option V) - 1)}).Nonempty := by
    refine ⟨Fintype.card (Option V) - 1, ?_⟩
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Option V)))
      (n := Fintype.card (Option V) - 1) (by rw [Finset.card_univ]; omega)
    exact ⟨S, hS.2, Or.inr hS.2⟩
  apply le_csInf hne
  rintro m ⟨S, rfl, hdisj⟩
  rcases hdisj with hnotconn | hfull
  · by_cases hnone : (none : Option V) ∈ S
    · let R : Finset V := Finset.univ.filter (fun v => some v ∈ S)
      have hS_card : S.card = R.card + 1 := by
        have heq : S = insert none (R.map ⟨some, Option.some_injective V⟩) := by
          ext x
          cases x with
          | none => simp [hnone]
          | some v => simp [R]
        rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      by_contra hlt
      have hRk : R.card < k := by omega
      have hGdel : (G.induce ((R : Set V)ᶜ)).Connected :=
        sepGe_of_vertexConnectivity hG rfl R (lt_of_lt_of_le hRk hκ)
      have hRset : (R : Set V) = {v : V | some v ∈ S} := by
        ext v; simp [R]
      rw [hRset] at hGdel
      exact hnotconn (cone_del_connected_of_none_mem hnone hGdel)
    · exact absurd (cone_del_connected_of_none_notMem hnone) hnotconn
  · omega

/-- Specialization of `cone_vertexConnectivity_ge_succ` to `k = 2`. -/
theorem cone_vertexConnectivity_ge_three {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V) :
    3 ≤ vertexConnectivity (Cone G) :=
  cone_vertexConnectivity_ge_succ hG hκ2 (by omega)

/-- **Full Lemma V → Satz 3 Regime Package (Module #103):**
For any connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`G.indepNum ≤ κ(G) + 2`, the cone `Cone G = G + K₁` satisfies ALL global
hypotheses of Bigalke–Jung (1979) Satz 3! -/
theorem lemmaV_cone_regime {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 2) :
    (Cone G).Connected ∧
    ¬ IsPetersen (Cone G) ∧
    NotInK (Cone G) ∧
    3 ≤ vertexConnectivity (Cone G) ∧
    (Cone G).indepNum ≤ vertexConnectivity (Cone G) + 1 := by
  have hκ3 : 3 ≤ vertexConnectivity (Cone G) :=
    cone_vertexConnectivity_ge_three hG hκ2 hcard3
  have hα_cone : (Cone G).indepNum ≤ vertexConnectivity (Cone G) + 1 := by
    have hsucc : vertexConnectivity G + 1 ≤ vertexConnectivity (Cone G) :=
      cone_vertexConnectivity_ge_succ hG (le_refl _) (by
        have hlt : vertexConnectivity G < Fintype.card V := by
          unfold vertexConnectivity
          rw [ite_eq_left hG]
          have hne : ({m : ℕ | ∃ S : Finset V, S.card = m ∧
              (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}).Nonempty := by
            obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
              (s := (Finset.univ : Finset V))
              (n := Fintype.card V - 1) (by rw [Finset.card_univ]; omega)
            exact ⟨Fintype.card V - 1, S, hS.2, Or.inr hS.2⟩
          have hle : sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧
              (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ≤
              Fintype.card V - 1 := by
            obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq
              (s := (Finset.univ : Finset V))
              (n := Fintype.card V - 1) (by rw [Finset.card_univ]; omega)
            exact Nat.sInf_le ⟨S, hS.2, Or.inr hS.2⟩
          omega
        exact hlt)
    exact cone_indepNum_le (by omega) (by omega)
  exact ⟨cone_connected G, cone_not_isPetersen G,
    cone_notInK_of_excess_le_one hex, hκ3, hα_cone⟩

end ProofGen.Conjecture199.BJLemmaVKappa
