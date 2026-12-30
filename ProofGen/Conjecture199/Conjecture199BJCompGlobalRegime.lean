import ProofGen.Conjecture199.Conjecture199BJCompIndep
import ProofGen.Conjecture199.Conjecture199BJS0S8
import ProofGen.Conjecture199.Conjecture199BJCompGlobal

/-!
# WOWII Conjecture 199 - Bigalke-Jung global-to-component regime (Module #55)

Bridges the global Satz 3 hypotheses (`G.Connected`, `3 <= vertexConnectivity G`,
`G.indepNum <= vertexConnectivity G + 1`) to the component-level standing
hypotheses of the Bigalke-Jung chain:

* `vertexConnectivity G = (AttSet G cyc H).card` (`r = z(G)`),
* `AlphaLe G ((AttSet G cyc H).card + 1)` (`u(G) <= r + 1`),
* `3 <= (AttSet G cyc H).card` (`r >= 3`).

Here `H` is a connected component of `G - C` (nonempty, connected, disjoint from
`C`, and every edge leaving `H` ends on `C`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompGlobalRegime

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma4
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `AlphaLe G n` is the upper bound `indepNum G <= n`. -/
lemma alphaLe_of_indepNum_le {G : SimpleGraph V} {n : ℕ} (h : G.indepNum ≤ n) :
    AlphaLe G n := by
  intro S hS
  exact le_trans hS.card_le_indepNum h

lemma indepNum_le_of_alphaLe {G : SimpleGraph V} {n : ℕ} (h : AlphaLe G n) :
    G.indepNum ≤ n := by
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have h1 : s.card ≤ n := h s hs.isIndepSet
  have h2 : s.card = G.indepNum := hs.card_eq
  omega

/-- A walk from a vertex in `H` to a vertex outside `H` has an edge leaving `H`. -/
lemma exists_exit_of_walk {G : SimpleGraph V} {H : Finset V} :
    ∀ {a b : V} (_w : G.Walk a b), a ∈ H → b ∉ H →
      ∃ x ∈ H, ∃ y ∉ H, G.Adj x y
  | a, _, Walk.nil, ha, hb => absurd ha hb
  | x, _, Walk.cons hadj rest, ha, hb => by
      rename_i z
      by_cases hz : z ∈ H
      · exact exists_exit_of_walk rest hz hb
      · exact ⟨x, ha, z, hz, hadj⟩

/-- Any edge leaving `H` ends on the cycle and hence yields an attachment index. -/
lemma exists_attIdx_of_mem_H {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hHno : ∀ x ∈ H, ∀ y, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    {x : V} (hx : x ∈ H) {y : V} (hy : y ∉ H) (hxy : G.Adj x y) :
    ∃ i : Fin L, AttIdx G cyc H i := by
  obtain ⟨i, hi⟩ := hHno x hx y hy hxy
  exact ⟨i, x, hx, by rw [hi]; exact hxy.symm⟩

/-- **Global-to-component regime.**  For a longest cycle `cyc` and a connected
component `H` of `G - C`, the global Satz 3 bounds `z(G) >= 3` and
`u(G) <= z(G) + 1` force `r = |AttSet| = z(G)`, `u(G) <= r + 1` and `r >= 3`. -/
theorem global_regime {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected)
    (hκ3 : 3 ≤ vertexConnectivity G)
    (hακ : G.indepNum ≤ vertexConnectivity G + 1)
    (hHne : H.Nonempty)
    (hHconn : (G.induce (H : Set V)).Connected)
    (hHdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y) :
    vertexConnectivity G = (AttSet G cyc H).card ∧
      AlphaLe G ((AttSet G cyc H).card + 1) ∧
      3 ≤ (AttSet G cyc H).card := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  have hL : 3 ≤ L := hmax.1.1
  set A := AttSet G cyc H with hAdef
  -- Existence of an attachment index.
  have hAttNe : A.Nonempty := by
    obtain ⟨h0, hh0⟩ := hHne
    obtain ⟨w⟩ := hG.preconnected h0 (cyc ⟨0, by omega⟩)
    have hb : cyc ⟨0, by omega⟩ ∉ H := by
      intro hm
      exact hHdisj (cyc ⟨0, by omega⟩) hm ⟨0, by omega⟩ rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_exit_of_walk w hh0 hb
    obtain ⟨i, hi⟩ := exists_attIdx_of_mem_H hHno hx hy hxy
    exact ⟨i, mem_AttSet.mpr hi⟩
  -- The attachment vertex set `V = cyc '' AttSet`.
  set Vset : Finset V := A.image cyc with hVset
  have hVcard : Vset.card = A.card := by
    rw [hVset, Finset.card_image_of_injective _ hcyc]
  -- `G - Vset` is disconnected: `H` has no edges to the remaining vertices.
  have hnotconn : ¬ (G.induce ((Vset : Set V)ᶜ)).Connected := by
    obtain ⟨a0, ha0⟩ := hAttNe
    have hsucc_notV : cyc (cSucc a0) ∉ Vset := by
      intro hm
      rw [hVset, Finset.mem_image] at hm
      obtain ⟨b, hb, hEq⟩ := hm
      have hb_eq : b = cSucc a0 := hcyc hEq
      have hbatt : AttIdx G cyc H (cSucc a0) := by
        rw [← hb_eq]
        exact mem_AttSet.mp hb
      exact false_of_att_consec hmax hHconn hHdisj (mem_AttSet.mp ha0) hbatt
    have hsucc_notH : cyc (cSucc a0) ∉ H := by
      intro hm
      exact hHdisj (cyc (cSucc a0)) hm (cSucc a0) rfl
    let B : Finset V := Finset.univ \ (Vset ∪ H)
    have hBne : B.Nonempty := by
      refine ⟨cyc (cSucc a0), ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Finset.mem_univ _, fun h => by
        rcases h with h | h
        · exact hsucc_notV h
        · exact hsucc_notH h⟩
    refine not_connected_compl_of_split (S := Vset) (A := H) (B := B) ?_ hHne hBne ?_ ?_ ?_ ?_
    · intro x hx hxB
      rw [Finset.mem_sdiff, Finset.mem_union] at hxB
      exact hxB.2 (Or.inr hx)
    · intro x hx hxV
      rw [hVset, Finset.mem_image] at hxV
      obtain ⟨i, hi, hEq⟩ := hxV
      exact hHdisj x hx i hEq.symm
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      exact fun hxV => hx.2 (Or.inl hxV)
    · intro x hx y hy hxy
      rw [Finset.mem_sdiff, Finset.mem_union] at hy
      have hyH : y ∉ H := fun h => hy.2 (Or.inr h)
      have hyV : y ∉ Vset := fun h => hy.2 (Or.inl h)
      obtain ⟨i, hi⟩ := hHno x hx y hyH hxy
      have hatt : AttIdx G cyc H i := ⟨x, hx, by rw [hi]; exact hxy.symm⟩
      exact hyV (by rw [hVset]; exact Finset.mem_image.mpr ⟨i, mem_AttSet.mpr hatt, hi⟩)
    · intro x hxV
      by_cases hxH : x ∈ H
      · exact Or.inl hxH
      · exact Or.inr (by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun h => ?_⟩
          rw [Finset.mem_union] at h
          rcases h with h | h
          · exact hxV h
          · exact hxH h)
  -- Upper bound `z(G) <= |AttSet|`.
  have hκ_le : vertexConnectivity G ≤ A.card := by
    have hmem : Vset.card ∈ {k : ℕ | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} :=
      ⟨Vset, rfl, Or.inl hnotconn⟩
    unfold vertexConnectivity
    rw [ite_eq_left hG]
    have hle := Nat.sInf_le hmem
    simpa [hVcard] using hle
  -- Lower bound `|AttSet| + 1 <= u(G)` from `{h} ∪ U`.
  obtain ⟨h0, hh0⟩ := hHne
  have hS_ind : G.IsIndepSet (((insert h0 (USucc G cyc H) : Finset V) : Finset V) : Set V) :=
    comp_S1_indep hmax hHconn hHdisj hh0
  have hS_card : (insert h0 (USucc G cyc H) : Finset V).card = A.card + 1 := by
    have hh_not : h0 ∉ USucc G cyc H := by
      intro hm
      rw [mem_USucc] at hm
      obtain ⟨i, _, hEq⟩ := hm
      exact hHdisj h0 hh0 (cSucc i) hEq.symm
    rw [Finset.card_insert_of_notMem hh_not, card_USucc_eq_AttSet hcyc]
  have hα_lower : A.card + 1 ≤ G.indepNum := by
    have := hS_ind.card_le_indepNum
    omega
  have hEqκ : vertexConnectivity G = A.card := by omega
  have hα_eq : G.indepNum ≤ A.card + 1 := by omega
  refine ⟨hEqκ, alphaLe_of_indepNum_le hα_eq, ?_⟩
  omega

end ProofGen.Conjecture199.BJCompGlobalRegime