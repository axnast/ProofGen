import ProofGen.Conjecture199.Conjecture199BJCompGlobal
import ProofGen.Conjecture199.Conjecture199BJCompGlobalRegime

/-!
# WOWII Conjecture 199 - Bigalke-Jung off-cycle component setup (Module #56)

Given a longest cycle `cyc : Fin L -> V` in a finite graph `G` that is not
Hamiltonian (`L < Fintype.card V`), this module constructs a nonempty connected
component `H` of `G - C` and proves the standing hypotheses of the
Bigalke-Jung Satz 3 chain:

* `H` is nonempty and `G.induce H` is connected;
* `H` is disjoint from the cycle `cyc`;
* every edge leaving `H` ends on the cycle (`exists i, cyc i = y`).

The construction takes `H` to be the vertex set of the connected component of
`G.induce (C^c)` containing a fixed vertex `v0` outside the cycle.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompSetup

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompGlobalRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex set of the connected component `c` of the induced graph
`G.induce S`. -/
noncomputable def compVert {G : SimpleGraph V} (S : Set V)
    (c : (G.induce S).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ hv : v ∈ S,
    (G.induce S).connectedComponentMk ⟨v, hv⟩ = c)

lemma mem_compVert {G : SimpleGraph V} {S : Set V}
    {c : (G.induce S).ConnectedComponent} {v : V} :
    v ∈ compVert S c ↔
      ∃ hv : v ∈ S, (G.induce S).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [compVert]

lemma compVert_subset {G : SimpleGraph V} {S : Set V}
    {c : (G.induce S).ConnectedComponent} {v : V}
    (hv : v ∈ compVert S c) : v ∈ S := by
  obtain ⟨hvS, _⟩ := (mem_compVert).mp hv
  exact hvS

lemma compVert_nonempty {G : SimpleGraph V} {S : Set V}
    (c : (G.induce S).ConnectedComponent) :
    (compVert S c).Nonempty := by
  classical
  induction c using ConnectedComponent.ind with
  | h v => exact ⟨v.val, (mem_compVert).mpr ⟨v.property, rfl⟩⟩

/-- Lift a walk whose support lies in `s` to the induced subgraph on `s`. -/
lemma walk_induce_of_support {G : SimpleGraph V} {s : Set V} :
    ∀ {u v : V} (hu : u ∈ s) (hv : v ∈ s) (w : G.Walk u v),
      (∀ z ∈ w.support, z ∈ s) →
      Nonempty ((G.induce s).Walk ⟨u, hu⟩ ⟨v, hv⟩)
  | u, _, hu, hv, Walk.nil, _ => ⟨Walk.nil⟩
  | u, v, hu, hv, Walk.cons hadj rest, hw => by
      rename_i z
      have hz : z ∈ s := hw z (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem u rest.start_mem_support)
      have hrest : ∀ t ∈ rest.support, t ∈ s := by
        intro t ht
        exact hw t (by rw [Walk.support_cons]; exact List.mem_cons_of_mem u ht)
      obtain ⟨w'⟩ := walk_induce_of_support hz hv rest hrest
      exact ⟨Walk.cons
        (show (G.induce s).Adj ⟨u, hu⟩ ⟨z, hz⟩ from hadj) w'⟩

/-- Every vertex on a walk in an induced graph lies in the connected component
of the walk's start vertex. -/
lemma mk_eq_mk_start_of_mem_support {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : s} (w : (G.induce s).Walk a b) {q : s}, q ∈ w.support →
      (G.induce s).connectedComponentMk q =
        (G.induce s).connectedComponentMk a
  | a, _, Walk.nil, q, hq => by
      simp at hq
      subst hq
      rfl
  | a, _, Walk.cons hadj rest, q, hq => by
      rename_i z
      rw [Walk.support_cons] at hq
      rcases List.mem_cons.mp hq with rfl | hqrest
      · rfl
      · exact (mk_eq_mk_start_of_mem_support rest hqrest).trans
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm

/-- The vertex set of each connected component of an induced graph induces a
connected subgraph. -/
lemma connected_compVert {G : SimpleGraph V} (S : Set V)
    (c : (G.induce S).ConnectedComponent) :
    (G.induce ((compVert S c : Finset V) : Set V)).Connected := by
  classical
  let G' : SimpleGraph S := G.induce S
  let H : Finset V := compVert S c
  have hne : Nonempty ((H : Finset V) : Set V) := by
    obtain ⟨v, hv⟩ := compVert_nonempty c
    exact ⟨⟨v, by simpa using hv⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun X Y => ?_) hne
  obtain ⟨hxS, hxEq⟩ := (mem_compVert).mp X.2
  obtain ⟨hyS, hyEq⟩ := (mem_compVert).mp Y.2
  have hreach : G'.Reachable ⟨X.val, hxS⟩ ⟨Y.val, hyS⟩ :=
    ConnectedComponent.exact (hxEq.trans hyEq.symm)
  obtain ⟨w'⟩ := hreach
  let f : G' →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  let w : G.Walk X.val Y.val := w'.map f
  have hwH : ∀ z ∈ w.support, z ∈ (H : Finset V) := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    refine (mem_compVert).mpr ⟨q.property, ?_⟩
    have hqeq : G'.connectedComponentMk q = G'.connectedComponentMk ⟨X.val, hxS⟩ :=
      mk_eq_mk_start_of_mem_support w' hq
    exact hqeq.trans hxEq
  obtain ⟨win⟩ := walk_induce_of_support X.2 Y.2 w hwH
  exact ⟨win⟩

/-- **Existence of an off-cycle component.**  If `cyc` is a longest cycle in
`G` of length strictly smaller than `|V|`, then there is a nonempty connected
component `H` of `G - C` (disjoint from the cycle, with no edges leaving `H`
except to cycle vertices). -/
theorem exists_off_cycle_component {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) (hcard : L < Fintype.card V) :
    ∃ H : Finset V, H.Nonempty ∧ (G.induce (H : Set V)).Connected ∧
      (∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) ∧
      (∀ x ∈ H, ∀ y, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y) := by
  classical
  have hcyc : Function.Injective cyc := hmax.1.2.1
  let Cset : Finset V := Finset.univ.image cyc
  have hCcard : Cset.card = L := by
    rw [show Cset = Finset.univ.image cyc from rfl,
      Finset.card_image_of_injective _ hcyc]
    simp
  have hnotuniq : Cset ≠ Finset.univ := by
    intro h
    have hc : Cset.card = Fintype.card V := by rw [h, Finset.card_univ]
    omega
  obtain ⟨v0, hv0⟩ : ∃ v0 : V, v0 ∉ Cset := by
    by_contra h
    push Not at h
    exact hnotuniq (Finset.eq_univ_of_forall h)
  let S : Set V := (Cset : Set V)ᶜ
  have hv0S : v0 ∈ S := by simpa [S] using hv0
  let G' : SimpleGraph S := G.induce S
  let c0 : G'.ConnectedComponent := G'.connectedComponentMk ⟨v0, hv0S⟩
  let H : Finset V := compVert S c0
  refine ⟨H, compVert_nonempty c0, connected_compVert S c0, ?_, ?_⟩
  · intro x hx i hxi
    have hxS : x ∉ Cset := by
      have := compVert_subset hx
      simpa [S] using this
    exact hxS (by
      rw [hxi]
      exact Finset.mem_image_of_mem cyc (Finset.mem_univ i))
  · intro x hx y hy hxy
    have hxS : x ∈ S := compVert_subset hx
    by_contra hno
    push Not at hno
    have hyC : y ∈ Cset := by
      by_contra hyC
      have hyS : y ∈ S := by simpa [S] using hyC
      have hxEq : G'.connectedComponentMk ⟨x, hxS⟩ = c0 := by
        obtain ⟨_, heq⟩ := (mem_compVert).mp hx
        exact heq
      have hadj' : G'.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
      have hyEq : G'.connectedComponentMk ⟨y, hyS⟩ = c0 :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj hadj').symm.trans hxEq
      have hyH : y ∈ H := (mem_compVert).mpr ⟨hyS, hyEq⟩
      exact hy hyH
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyC
    exact hno i hi


/-- **Existence of a regime component.**  If `cyc` is a longest cycle of length
`L < |V|` in a connected graph with `3 <= vertexConnectivity G` and
`G.indepNum <= vertexConnectivity G + 1`, then there is an off-cycle component
`H` satisfying both the standing component hypotheses and the Bigalke-Jung
regime conclusions `vertexConnectivity G = |AttSet|`, `AlphaLe G (|AttSet|+1)`
and `3 <= |AttSet|`. -/
theorem exists_regime_component {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    (hG : G.Connected)
    (hκ3 : 3 ≤ vertexConnectivity G)
    (hακ : G.indepNum ≤ vertexConnectivity G + 1)
    (hcard : L < Fintype.card V) :
    ∃ H : Finset V, H.Nonempty ∧ (G.induce (H : Set V)).Connected ∧
      (∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i) ∧
      (∀ x ∈ H, ∀ y, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y) ∧
      vertexConnectivity G = (AttSet G cyc H).card ∧
      AlphaLe G ((AttSet G cyc H).card + 1) ∧
      3 ≤ (AttSet G cyc H).card := by
  obtain ⟨H, hHne, hHconn, hHdisj, hHno⟩ :=
    exists_off_cycle_component hmax hcard
  obtain ⟨hEq, hAlpha, h3⟩ :=
    global_regime hmax hG hκ3 hακ hHne hHconn hHdisj hHno
  exact ⟨H, hHne, hHconn, hHdisj, hHno, hEq, hAlpha, h3⟩

end ProofGen.Conjecture199.BJCompSetup
