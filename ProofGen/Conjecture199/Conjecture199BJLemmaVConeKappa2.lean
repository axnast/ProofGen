import ProofGen.Conjecture199.Conjecture199BJLemmaVConeR3Short
import ProofGen.Conjecture199.Conjecture199BJLemmaVKappa

/-!
# WOWII Conjecture 199 — Direct `Cone G` `κ(G) ≥ 2` Bridge (Module #132)

Eliminates the auxiliary `hdeg2_minus_i0`, `hconn_m2`, and `huniv_H` hypotheses
from Module #122 (`cone_r3_short_impossible`) for **`Cone G = G + K₁`**:

1. **`deg_ge_two_of_kappa_ge_two`**:
   Every vertex of a `2`-connected graph on `≥ 3` vertices has at least `2` neighbors.
2. **`cone_deg2_minus_i0_of_kappa2`**:
   In `Cone G` with `cyc i0 = none`, every `cyc i` (`i ≠ i0`) has at least `2`
   neighbors other than `cyc i0`.
3. **`cone_conn_m2_of_kappa2`**:
   In `Cone G` with `cyc i0 = none`, `Cone G - {cyc i0, cyc i}` is connected for
   every `i ≠ i0`.
4. **`cone_G_r3_short_impossible`**:
   Closes the entire `r = 3` (`κ(G) = 2`) short-segment single-component slice
   of `Cone G` directly from `G.Connected`, `2 ≤ κ(G)`, `3 ≤ |V|`, and `cyc i0 = none`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeKappa2

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJLemmaVBridge
open ProofGen.Conjecture199.BJLemmaVKappa
open ProofGen.Conjecture199.BJLemmaVConeR3Short
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex of a `2`-connected graph on `≥ 3` vertices has at least `2` neighbors. -/
theorem deg_ge_two_of_kappa_ge_two {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V) (v : V) :
    ∃ S : Finset V, 2 ≤ S.card ∧ ∀ y ∈ S, G.Adj v y := by
  classical
  let N : Finset V := G.neighborFinset v
  refine ⟨N, ?_, fun y hy => (SimpleGraph.mem_neighborFinset G v y).mp hy⟩
  by_contra hlt
  have hN_le : N.card ≤ 1 := by omega
  have hconn_del : (G.induce ((N : Set V)ᶜ)).Connected :=
    sepGe_of_vertexConnectivity hG rfl N (by omega)
  have hcard_ins : (insert v N).card < (Finset.univ : Finset V).card := by
    have := Finset.card_insert_le v N
    rw [Finset.card_univ]; omega
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ins
  have hw_ne : w ≠ v := fun h => hw_not (by simp [h])
  have hw_notN : w ∉ N := fun h => hw_not (Finset.mem_insert_of_mem h)
  have hv_notN : v ∉ N := fun h =>
    G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)
  obtain ⟨p⟩ := hconn_del.preconnected ⟨v, hv_notN⟩ ⟨w, hw_notN⟩
  cases p with
  | nil => exact hw_ne rfl
  | @cons _ u _ hadj _ =>
    exact u.property ((SimpleGraph.mem_neighborFinset G v u.val).mpr hadj)

/-- In `Cone G` with `cyc i0 = none`, every `cyc i` (`i ≠ i0`) has at least `2`
neighbors distinct from `cyc i0`. -/
theorem cone_deg2_minus_i0_of_kappa2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hinj : Function.Injective cyc)
    {i0 : Fin L} (hi0 : cyc i0 = none) :
    ∀ i : Fin L, i ≠ i0 →
      ∃ S : Finset (Option V), 2 ≤ S.card ∧
        ∀ y ∈ S, y ≠ cyc i0 ∧ (Cone G).Adj (cyc i) y := by
  intro i hi
  have hne : cyc i ≠ none := fun h => hi (hinj (h.trans hi0.symm))
  cases hci : cyc i with
  | none => exact absurd hci hne
  | some v =>
    obtain ⟨S, hScard, hS⟩ := deg_ge_two_of_kappa_ge_two hG hκ2 hcard3 v
    refine ⟨S.image some, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (Option.some_injective V)]; exact hScard
    · intro y hy
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨by rw [hi0]; exact Option.some_ne_none u, hS u huS⟩

/-- In `Cone G` with `cyc i0 = none`, `Cone G - {cyc i0, cyc i}` is connected
for every `i ≠ i0`. -/
theorem cone_conn_m2_of_kappa2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hinj : Function.Injective cyc)
    {i0 : Fin L} (hi0 : cyc i0 = none) :
    ∀ i : Fin L, i ≠ i0 →
      ((Cone G).induce (({cyc i0, cyc i} : Finset (Option V)) : Set (Option V))ᶜ).Connected := by
  intro i hi
  have hne : cyc i ≠ none := fun h => hi (hinj (h.trans hi0.symm))
  cases hci : cyc i with
  | none => exact absurd hci hne
  | some v =>
    have hnone_mem : (none : Option V) ∈ ({cyc i0, some v} : Finset (Option V)) := by
      simp [hi0]
    have hset : ({x : V | some x ∈ ({cyc i0, some v} : Finset (Option V))} : Set V) =
        (({v} : Finset V) : Set V) := by
      ext x; simp [hi0]
    have hGv : (G.induce ((({v} : Finset V) : Set V)ᶜ)).Connected :=
      sepGe_of_vertexConnectivity hG rfl {v} (by rw [Finset.card_singleton]; omega)
    apply cone_del_connected_of_none_mem hnone_mem
    rwa [hset]

/-- **Direct `Cone G` closure of the `r = 3` (`κ(G) = 2`) short-segment slice (Module #132):**
Eliminates `hdeg2_minus_i0`, `hconn_m2`, and `huniv_H` from Module #122 directly
using `G.Connected`, `2 ≤ κ(G)`, `3 ≤ |V|`, and `cyc i0 = none`. -/
theorem cone_G_r3_short_impossible {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → Option V} {H : Finset (Option V)}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hmax : IsLongestCycle (Cone G) L cyc)
    (hconn : ((Cone G).induce (H : Set (Option V))).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHne : H.Nonempty)
    (hr : (AttSet (Cone G) cyc H).card = 3)
    (hshort : ∀ a b : Fin L, IsNextAtt (Cone G) cyc H a b → fdist a b ≤ 3)
    (hsingle : ∀ y : Option V, y ∉ H → ∃ t : Fin L, cyc t = y)
    (htough : NotInK (Cone G))
    {i0 : Fin L} (hi0 : cyc i0 = none)
    (hi0A : i0 ∈ AttSet (Cone G) cyc H)
    (hnone_notH : (none : Option V) ∉ H) :
    False := by
  have huniv_cyc : ∀ i : Fin L, i ≠ i0 → (Cone G).Adj (cyc i0) (cyc i) := by
    intro i hi
    have hne : cyc i ≠ none := fun h => hi (hmax.1.2.1 (h.trans hi0.symm))
    rw [hi0]
    cases hci : cyc i with
    | none => exact absurd hci hne
    | some v => trivial
  have huniv_H : ∀ h ∈ H, (Cone G).Adj (cyc i0) h := by
    intro h hh
    have hne : h ≠ none := fun he => hnone_notH (he ▸ hh)
    rw [hi0]
    cases h with
    | none => exact absurd rfl hne
    | some v => trivial
  exact cone_r3_short_impossible hmax hconn hdisj hHne hr hshort hsingle htough hi0A
    huniv_cyc huniv_H
    (cone_deg2_minus_i0_of_kappa2 hG hκ2 hcard3 hmax.1.2.1 hi0)
    (cone_conn_m2_of_kappa2 hG hκ2 hmax.1.2.1 hi0)

end ProofGen.Conjecture199.BJLemmaVConeKappa2
