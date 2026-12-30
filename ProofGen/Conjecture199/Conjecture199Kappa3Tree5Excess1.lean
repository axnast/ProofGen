module

public import ProofGen.Conjecture199.Conjecture199MinTightSep

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

/-!
# `κ = 3, tree ≤ 5`: the `α = 5`, excess `1` theorems (W12/W13)

Formalized pieces of `scratch\c199_w12_k3tree5_excess1_report.md` and
`scratch\c199_w13_k3tree5_report.md`:

* `four_five_cut_components_clique_of_alpha_eq_five` (Theorem B of W12);
* `no_three_four_cut_of_alpha_ge_five_tree_le_five` (Theorem A of W12).

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

open SimpleGraph ProofGen.Conjecture84
open ProofGen.Conjecture199
open ProofGen.Conjecture199.Toughness

namespace ProofGen.Conjecture199.K3Tree5

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Inserting a vertex non-adjacent to an independent set keeps it independent. -/
theorem isIndepSet_insert {β : Type*} [DecidableEq β] {G : SimpleGraph β} {s : Finset β} {x : β}
    (hs : G.IsIndepSet (s : Set β)) (hx : ∀ y ∈ s, ¬ G.Adj x y) :
    G.IsIndepSet ((insert x s : Finset β) : Set β) := by
  intro u hu v hv huv
  rw [Finset.coe_insert, Set.mem_insert_iff] at hu hv
  rcases hu with rfl | hu
  · rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact hx v hv
  · rcases hv with rfl | hv
    · exact fun h => hx u hu h.symm
    · exact hs hu hv huv

/-- A singleton is independent. -/
theorem isIndepSet_singleton {β : Type*} [DecidableEq β] {G : SimpleGraph β} (x : β) :
    G.IsIndepSet (({x} : Finset β) : Set β) := by
  intro u hu v hv huv
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
  exact absurd (hu.trans hv.symm) huv

/-- Along a walk, the predicate `a ~ ·` changes from false to true through an edge. -/
theorem exists_crossing {β : Type*} {H : SimpleGraph β} {a : β} :
    ∀ {z x : β} (_p : H.Walk z x), ¬ H.Adj a z → H.Adj a x →
      ∃ u w : β, H.Adj u w ∧ ¬ H.Adj a u ∧ H.Adj a w := by
  intro z x p
  induction p with
  | nil => intro hz hx; exact absurd hx hz
  | @cons z m x hzm rest ih =>
      intro hz hx
      by_cases hm : H.Adj a m
      · exact ⟨z, m, hzm, hz, hm⟩
      · exact ih hm hx

/-- **Theorem B of W12.** In a graph with `α(G) = 5`, at a `(4,5)`-cut every component
of `G - A` is a clique. -/
theorem four_five_cut_components_clique_of_alpha_eq_five
    (G : SimpleGraph α) (hα : G.indepNum = 5)
    (A : Finset α) (_hA : A.card = 4)
    (hc : Fintype.card (SubComp G A) = 5) :
    ∀ C : SubComp G A, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj (x : α) (y : α) := by
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]
    exact hc
  classical
  intro C x hx y hy hxy
  by_contra hnab
  set T : Finset (SubComp G A) := Finset.univ.erase C with hT
  have hTcard : T.card = 4 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ,
      Fintype.card_eq_nat_card, hcN]
  have hTne : ∀ D ∈ T, D ≠ C := fun D hD => Finset.ne_of_mem_erase hD
  let f : SubComp G A → ↥((A : Set α)ᶜ) := fun D => Classical.choose D.nonempty_supp
  have hf_mem : ∀ D, f D ∈ D := fun D => Classical.choose_spec D.nonempty_supp
  have hf_inj : ∀ {D D'}, (f D : α) = (f D' : α) → D = D' := by
    intro D D' h
    exact ConnectedComponent.eq_of_common_vertex (hf_mem D) (Subtype.ext h ▸ hf_mem D')
  have hx_ne : ∀ D ∈ T, (x : α) ≠ (f D : α) := by
    intro D hD h
    have hxD : x = f D := Subtype.ext h
    exact (hTne D hD).symm (ConnectedComponent.eq_of_common_vertex (hxD ▸ hx) (hf_mem D))
  have hy_ne : ∀ D ∈ T, (y : α) ≠ (f D : α) := by
    intro D hD h
    have hyD : y = f D := Subtype.ext h
    exact (hTne D hD).symm (ConnectedComponent.eq_of_common_vertex (hyD ▸ hy) (hf_mem D))
  -- the two-element part plus one representative per other component
  have hFcard : (insert (x : α) (insert (y : α) (T.image (fun D => (f D : α))))).card = 6 := by
    have hx_not : (x : α) ∉ insert (y : α) (T.image (fun D => (f D : α))) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hxy (Subtype.ext h)
      · obtain ⟨D, hD, hDx⟩ := Finset.mem_image.mp h
        exact hx_ne D hD hDx.symm
    have hy_not : (y : α) ∉ T.image (fun D => (f D : α)) := by
      intro h
      obtain ⟨D, hD, hDy⟩ := Finset.mem_image.mp h
      exact hy_ne D hD hDy.symm
    have himg : (T.image (fun D => (f D : α))).card = 4 := by
      rw [Finset.card_image_of_injective _ (fun D D' h => hf_inj h), hTcard]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not, himg]
  have hFimg : G.IsIndepSet ((T.image (fun D => (f D : α))) : Set α) := by
    intro u hu v hv huv
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hv
    exact not_adj_of_mem_ne (fun h => huv (by rw [h])) (hf_mem D) (hf_mem D')
  have hY : G.IsIndepSet (((insert (y : α) (T.image (fun D => (f D : α)))) : Finset α) : Set α) := by
    apply isIndepSet_insert hFimg
    intro z hz
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
    exact not_adj_of_mem_ne (hTne D hD).symm hy (hf_mem D)
  have hind : G.IsIndepSet
      (((insert (x : α) (insert (y : α) (T.image (fun D => (f D : α))))) : Finset α) : Set α) := by
    apply isIndepSet_insert hY
    intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact hnab
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
      exact not_adj_of_mem_ne (hTne D hD).symm hx (hf_mem D)
  have hle := hind.card_le_indepNum
  omega

/-- **Theorem A of W12.** A 3-connected graph with `α(G) ≥ 5` and `tree(G) ≤ 5` has no
`(3,4)`-cut. -/
theorem no_three_four_cut_of_alpha_ge_five_tree_le_five
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : vertexConnectivity G = 3)
    (hα : 5 ≤ G.indepNum) (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 3)
    (hc : Fintype.card (SubComp G A) = 4) : False := by
  have hcN : Nat.card (SubComp G A) = 4 := by
    rw [Nat.card_eq_fintype_card]
    exact hc
  classical
  have hmin : A.card = vertexConnectivity G := by omega
  -- `G - A` is disconnected
  have hsep : ¬ (G.induce ((A : Set α)ᶜ)).Connected := by
    intro hcon
    have walk_mk_eq : ∀ {u v : ↥((A : Set α)ᶜ)}
        (p : (G.induce ((A : Set α)ᶜ)).Walk u v),
        (G.induce ((A : Set α)ᶜ)).connectedComponentMk u =
          (G.induce ((A : Set α)ᶜ)).connectedComponentMk v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => rw [ConnectedComponent.connectedComponentMk_eq_of_adj h]; exact ih
    haveI : Subsingleton (SubComp G A) := ⟨fun C C' => by
      obtain ⟨x, hx⟩ := C.nonempty_supp
      obtain ⟨y, hy⟩ := C'.nonempty_supp
      have h1 : (G.induce ((A : Set α)ᶜ)).connectedComponentMk x = C :=
        (ConnectedComponent.mem_supp_iff C x).mp hx
      have h2 : (G.induce ((A : Set α)ᶜ)).connectedComponentMk y = C' :=
        (ConnectedComponent.mem_supp_iff C' y).mp hy
      have h3 := walk_mk_eq (hcon.preconnected x y).some
      rw [← h1, ← h2]
      exact h3⟩
    have hle : Fintype.card (SubComp G A) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    rw [Fintype.card_eq_nat_card, hcN] at hle
    omega
  have hlt : A.card < Fintype.card α - 1 := minCut_card_lt G hconn A hmin hsep
  have htouch : ∀ a ∈ A, ∀ C : SubComp G A,
      ∃ x : ↥((A : Set α)ᶜ), x ∈ C ∧ G.Adj a (x : α) :=
    fun a ha C => minCut_adj_every_component G hconn A hsep hmin hlt a ha C
  -- vertices in different components are distinct
  have ne_of_mem : ∀ {C C' : SubComp G A} {x y : ↥((A : Set α)ᶜ)},
      C ≠ C' → x ∈ C → y ∈ C' → (x : α) ≠ (y : α) := by
    intro C C' x y h hx hy heq
    exact h (ConnectedComponent.eq_of_common_vertex hx (Subtype.ext heq ▸ hy))
  -- (b) every `a ∈ A` is complete to every component
  have hcomplete : ∀ a ∈ A, ∀ C : SubComp G A, ∀ z : ↥((A : Set α)ᶜ),
      z ∈ C → G.Adj a (z : α) := by
    intro a ha C z hz
    by_contra hna
    obtain ⟨x, hxC, hax⟩ := htouch a ha C
    have key : ∀ {u v : ↥((A : Set α)ᶜ)} (p : (G.induce ((A : Set α)ᶜ)).Walk u v),
        u ∈ C → ¬ G.Adj a (u : α) → G.Adj a (v : α) →
        ∃ u w : ↥((A : Set α)ᶜ), u ∈ C ∧ w ∈ C ∧ G.Adj (u : α) (w : α) ∧
          ¬ G.Adj a (u : α) ∧ G.Adj a (w : α) := by
      intro u v p
      induction p with
      | nil => intro _ hn hx; exact absurd hx hn
      | @cons u m v hum rest ih =>
          intro hu hnu hx
          have hmC : m ∈ C := C.mem_supp_of_adj_mem_supp hu hum
          by_cases hm : G.Adj a (m : α)
          · exact ⟨u, m, hu, hmC, hum, hnu, hm⟩
          · exact ih hmC hm hx
    obtain ⟨u, w, huC, hwC, huw, hnu, haw⟩ :=
      key (C.reachable_of_mem_supp hz hxC).some hz hna hax
    -- one neighbour of `a` in each of the three other components
    set T : Finset (SubComp G A) := Finset.univ.erase C with hT
    have hTcard : T.card = 3 := by
      rw [hT, Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ,
        Fintype.card_eq_nat_card, hcN]
    choose f hfC hfadj using fun D : SubComp G A => htouch a ha D
    have hf_inj : ∀ {D D'}, (f D : α) = (f D' : α) → D = D' := by
      intro D D' h
      exact ConnectedComponent.eq_of_common_vertex (hfC D) (Subtype.ext h ▸ hfC D')
    obtain ⟨D1, D2, D3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hD1 : D1 ∈ T := hTeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
    have hD2 : D2 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
    have hD3 : D3 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
    have hD1C : D1 ≠ C := Finset.ne_of_mem_erase hD1
    have hD2C : D2 ≠ C := Finset.ne_of_mem_erase hD2
    have hD3C : D3 ≠ C := Finset.ne_of_mem_erase hD3
    -- the double star with centres `a`, `w`
    set L : Finset α := {(u : α), ((f D1) : α), ((f D2) : α), ((f D3) : α)} with hL
    have hLcard : L.card = 4 := by
      rw [hL, Finset.card_eq_four]
      refine ⟨(u : α), (f D1 : α), (f D2 : α), (f D3 : α), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · exact ne_of_mem hD1C.symm huC (hfC D1)
      · exact ne_of_mem hD2C.symm huC (hfC D2)
      · exact ne_of_mem hD3C.symm huC (hfC D3)
      · exact fun h => h12 (hf_inj h)
      · exact fun h => h13 (hf_inj h)
      · exact fun h => h23 (hf_inj h)
    have hLind : G.IsIndepSet (L : Set α) := by
      rw [hL]
      apply isIndepSet_insert
      · apply isIndepSet_insert
        · apply isIndepSet_insert
          · exact isIndepSet_singleton _
          · intro y hy
            simp only [Finset.mem_singleton] at hy
            subst hy
            exact not_adj_of_mem_ne h23 (hfC D2) (hfC D3)
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact not_adj_of_mem_ne h12 (hfC D1) (hfC D2)
          · exact not_adj_of_mem_ne h13 (hfC D1) (hfC D3)
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact fun h => not_adj_of_mem_ne hD1C (hfC D1) huC h.symm
        · exact fun h => not_adj_of_mem_ne hD2C (hfC D2) huC h.symm
        · exact fun h => not_adj_of_mem_ne hD3C (hfC D3) huC h.symm
    have hne : ∀ y ∈ L, (G.Adj y a ↔ ¬ G.Adj y (w : α)) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h.symm hnu, fun h => absurd huw h⟩
      · have hDw : ¬ G.Adj ((f D1) : α) (w : α) := not_adj_of_mem_ne hD1C (hfC D1) hwC
        exact ⟨fun _ => hDw, fun _ => (hfadj D1).symm⟩
      · have hDw : ¬ G.Adj ((f D2) : α) (w : α) := not_adj_of_mem_ne hD2C (hfC D2) hwC
        exact ⟨fun _ => hDw, fun _ => (hfadj D2).symm⟩
      · have hDw : ¬ G.Adj ((f D3) : α) (w : α) := not_adj_of_mem_ne hD3C (hfC D3) hwC
        exact ⟨fun _ => hDw, fun _ => (hfadj D3).symm⟩
    have hsome : ∀ y ∈ L, G.Adj y a ∨ G.Adj y (w : α) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr huw
      · exact Or.inl (hfadj D1).symm
      · exact Or.inl (hfadj D2).symm
      · exact Or.inl (hfadj D3).symm
    have haL : a ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact u.2 (h ▸ ha)
      · exact (f D1).2 (h ▸ ha)
      · exact (f D2).2 (h ▸ ha)
      · exact (f D3).2 (h ▸ ha)
    have hwL : (w : α) ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact huw.ne h.symm
      · exact not_adj_of_mem_ne hD1C (hfC D1) huC (h ▸ huw.symm)
      · exact not_adj_of_mem_ne hD2C (hfC D2) huC (h ▸ huw.symm)
      · exact not_adj_of_mem_ne hD3C (hfC D3) huC (h ▸ huw.symm)
    have hds := double_star_le_largestInducedTreeSize G haw L haL hwL hne hsome hLind
    rw [hLcard] at hds
    omega
  -- (c) an independent 5-set forces an induced `K_{1,5}`
  obtain ⟨I, hIind, hIcard⟩ := exists_isNIndepSet_indepNum (G := G)
  have hI5 : 5 ≤ I.card := by omega
  have hIdisj : ∀ v ∈ I, v ∉ A := by
    intro v hv hvA
    have hsub : I ⊆ A := by
      intro u hu
      by_contra huA
      let C : SubComp G A := (G.induce ((A : Set α)ᶜ)).connectedComponentMk ⟨u, huA⟩
      have hmem : (⟨u, huA⟩ : ↥((A : Set α)ᶜ)) ∈ C :=
        ConnectedComponent.connectedComponentMk_mem
      exact hIind hv hu (fun h => huA (h ▸ hvA)) (hcomplete v hvA C ⟨u, huA⟩ hmem)
    have := Finset.card_le_card hsub
    omega
  -- two independent vertices in one component
  have hlt_card : Fintype.card (SubComp G A) < Fintype.card ↥I := by
    rw [Fintype.card_coe, Fintype.card_eq_nat_card, hcN]
    omega
  obtain ⟨v, w, hvw, hcomp⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : ↥I => (G.induce ((A : Set α)ᶜ)).connectedComponentMk ⟨v.1, hIdisj v.1 v.2⟩) hlt_card
  set C : SubComp G A := (G.induce ((A : Set α)ᶜ)).connectedComponentMk ⟨v.1, hIdisj v.1 v.2⟩
    with hCdef
  have hvC : (⟨v.1, hIdisj v.1 v.2⟩ : ↥((A : Set α)ᶜ)) ∈ C :=
    ConnectedComponent.connectedComponentMk_mem
  have hwC : (⟨w.1, hIdisj w.1 w.2⟩ : ↥((A : Set α)ᶜ)) ∈ C := by
    rw [hcomp]
    exact ConnectedComponent.connectedComponentMk_mem
  have hpq : ¬ G.Adj v.1 w.1 :=
    hIind v.2 w.2 (fun h => hvw (Subtype.ext h))
  -- a centre in `A` and the other three components
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  set T : Finset (SubComp G A) := Finset.univ.erase C with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ,
      Fintype.card_eq_nat_card, hcN]
  choose f hfC hfadj using fun D : SubComp G A => htouch a ha D
  have hf_inj : ∀ {D D'}, (f D : α) = (f D' : α) → D = D' := by
    intro D D' h
    exact ConnectedComponent.eq_of_common_vertex (hfC D) (Subtype.ext h ▸ hfC D')
  obtain ⟨D1, D2, D3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have hD1 : D1 ∈ T := hTeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
  have hD2 : D2 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
  have hD3 : D3 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
  have hD1C : D1 ≠ C := Finset.ne_of_mem_erase hD1
  have hD2C : D2 ≠ C := Finset.ne_of_mem_erase hD2
  have hD3C : D3 ≠ C := Finset.ne_of_mem_erase hD3
  set L : Finset α := {(v.1 : α), (w.1 : α), ((f D1) : α), ((f D2) : α), ((f D3) : α)} with hL
  have hLcard : L.card = 5 := by
    rw [hL]
    have h0 : (v.1 : α) ∉ ({(w.1 : α), ((f D1) : α), ((f D2) : α), ((f D3) : α)} : Finset α) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact hvw (Subtype.ext h)
      · exact ne_of_mem hD1C.symm hvC (hfC D1) h
      · exact ne_of_mem hD2C.symm hvC (hfC D2) h
      · exact ne_of_mem hD3C.symm hvC (hfC D3) h
    have h1 : (w.1 : α) ∉ ({((f D1) : α), ((f D2) : α), ((f D3) : α)} : Finset α) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact ne_of_mem hD1C.symm hwC (hfC D1) h
      · exact ne_of_mem hD2C.symm hwC (hfC D2) h
      · exact ne_of_mem hD3C.symm hwC (hfC D3) h
    have h2 : ((f D1) : α) ∉ ({((f D2) : α), ((f D3) : α)} : Finset α) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact h12 (hf_inj h)
      · exact h13 (hf_inj h)
    have h3 : ((f D2) : α) ∉ ({((f D3) : α)} : Finset α) := by
      rw [Finset.mem_singleton]
      exact fun h => h23 (hf_inj h)
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
      Finset.card_singleton]
  have hadj : ∀ y ∈ L, G.Adj a y := by
    intro y hy
    rw [hL] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hcomplete a ha C ⟨v.1, hIdisj v.1 v.2⟩ hvC
    · exact hcomplete a ha C ⟨w.1, hIdisj w.1 w.2⟩ hwC
    · exact hfadj D1
    · exact hfadj D2
    · exact hfadj D3
  have hLind : G.IsIndepSet (L : Set α) := by
    rw [hL]
    apply isIndepSet_insert
    · apply isIndepSet_insert
      · apply isIndepSet_insert
        · apply isIndepSet_insert
          · exact isIndepSet_singleton _
          · intro y hy
            simp only [Finset.mem_singleton] at hy
            subst hy
            exact not_adj_of_mem_ne h23 (hfC D2) (hfC D3)
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact not_adj_of_mem_ne h12 (hfC D1) (hfC D2)
          · exact not_adj_of_mem_ne h13 (hfC D1) (hfC D3)
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact fun h => not_adj_of_mem_ne hD1C (hfC D1) hwC h.symm
        · exact fun h => not_adj_of_mem_ne hD2C (hfC D2) hwC h.symm
        · exact fun h => not_adj_of_mem_ne hD3C (hfC D3) hwC h.symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hpq
      · exact fun h => not_adj_of_mem_ne hD1C (hfC D1) hvC h.symm
      · exact fun h => not_adj_of_mem_ne hD2C (hfC D2) hvC h.symm
      · exact fun h => not_adj_of_mem_ne hD3C (hfC D3) hvC h.symm
  have hcenter : a ∉ L := by
    intro h
    rw [hL] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hIdisj v.1 v.2 (h ▸ ha)
    · exact hIdisj w.1 w.2 (h ▸ ha)
    · exact (f D1).2 (h ▸ ha)
    · exact (f D2).2 (h ▸ ha)
    · exact (f D3).2 (h ▸ ha)
  have hstar := star_le_largestInducedTreeSize G L hcenter hadj hLind
  rw [hLcard] at hstar
  omega

/-- **Theorem D of W12.** A 3-connected graph with `α(G) = 6` and `tree(G) ≤ 5` has
excess at most `1`: no separator `A` satisfies `c(G - A) ≥ |A| + 2`. -/
theorem excess_le_one_of_kappa3_alpha6_tree_le_five
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : vertexConnectivity G = 3)
    (hα : G.indepNum = 6)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α)
    (hc : A.card + 2 ≤ Nat.card (SubComp G A)) : False := by
  classical
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  -- `G - A` is disconnected
  have hsep : ¬ (G.induce ((A : Set α)ᶜ)).Connected := by
    intro hcon
    have walk_mk_eq : ∀ {u v : ↥((A : Set α)ᶜ)}
        (p : (G.induce ((A : Set α)ᶜ)).Walk u v),
        (G.induce ((A : Set α)ᶜ)).connectedComponentMk u =
          (G.induce ((A : Set α)ᶜ)).connectedComponentMk v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => rw [ConnectedComponent.connectedComponentMk_eq_of_adj h]; exact ih
    haveI : Subsingleton (SubComp G A) := ⟨fun C C' => by
      obtain ⟨x, hx⟩ := C.nonempty_supp
      obtain ⟨y, hy⟩ := C'.nonempty_supp
      have h1 : (G.induce ((A : Set α)ᶜ)).connectedComponentMk x = C :=
        (ConnectedComponent.mem_supp_iff C x).mp hx
      have h2 : (G.induce ((A : Set α)ᶜ)).connectedComponentMk y = C' :=
        (ConnectedComponent.mem_supp_iff C' y).mp hy
      have h3 := walk_mk_eq (hcon.preconnected x y).some
      rw [← h1, ← h2]
      exact h3⟩
    have hle : Fintype.card (SubComp G A) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    rw [Fintype.card_eq_nat_card] at hle
    omega
  have hκA : 3 ≤ A.card := by
    have := vertexConnectivity_le_card_of_separator hconn hsep
    omega
  by_cases hA3 : A.card = 3
  · -- minimum separator: the star at any `a ∈ A` has one leaf per component
    have hmin : A.card = vertexConnectivity G := by omega
    have hlt : A.card < Fintype.card α - 1 := minCut_card_lt G hconn A hmin hsep
    have htouch : ∀ a ∈ A, ∀ C : SubComp G A,
        ∃ x : ↥((A : Set α)ᶜ), x ∈ C ∧ G.Adj a (x : α) :=
      fun a ha C => minCut_adj_every_component G hconn A hsep hmin hlt a ha C
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have huniv : attachSet G A a = Finset.univ := by
      ext D
      simp only [Finset.mem_univ, iff_true]
      exact mem_attachSet.mpr (htouch a ha D)
    have hdeg : Nat.card (SubComp G A) ≤ attachDeg G A a := by
      rw [attachDeg_eq_attachSet_card, huniv, Finset.card_univ, Fintype.card_eq_nat_card]
    have hstar := star_le_largestInducedTreeSize_of_attachDeg (G := G) ha
    omega
  · -- `|A| >= 4`: the incidence count
    have hA4 : 4 ≤ A.card := by omega
    let rep : SubComp G A → ↥((A : Set α)ᶜ) := fun D => Classical.choose D.nonempty_supp
    have hrep : ∀ D, rep D ∈ D := fun D => Classical.choose_spec D.nonempty_supp
    have hrep_inj : Function.Injective rep := by
      intro D D' h
      exact ConnectedComponent.eq_of_common_vertex (hrep D) (h ▸ hrep D')
    have hrep_ind : ∀ T : Finset (SubComp G A),
        G.IsIndepSet ((T.image (fun D => (rep D : α))) : Set α) := by
      intro T u hu v hv huv
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hv
      exact not_adj_of_mem_ne (fun h => huv (by rw [h])) (hrep D) (hrep D')
    have hrep_card : ∀ T : Finset (SubComp G A),
        (T.image (fun D => (rep D : α))).card = T.card := fun T =>
      Finset.card_image_of_injective _ (fun D D' h => hrep_inj (Subtype.ext h))
    have hc6 : Nat.card (SubComp G A) ≤ 6 := by
      by_contra h
      have h7 : 7 ≤ Nat.card (SubComp G A) := by omega
      obtain ⟨T, -, hTcard⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (SubComp G A))) (n := 7) (by
          rw [Finset.card_univ, Fintype.card_eq_nat_card]
          exact h7)
      have hI := hrep_ind T
      have hcard := hrep_card T
      have hle := hI.card_le_indepNum
      omega
    have hAeq : A.card = 4 := by omega
    have hceq : Nat.card (SubComp G A) = 6 := by omega
    have hcount := vertexConnectivity_mul_card_le_sum_attachDeg hconn hc2
    have hdeg4 : ∀ s ∈ A, attachDeg G A s ≤ 4 := by
      intro s hs
      have := star_le_largestInducedTreeSize_of_attachDeg (G := G) hs
      omega
    have hsum : ∑ s ∈ A, attachDeg G A s ≤ 16 := by
      calc ∑ s ∈ A, attachDeg G A s ≤ ∑ _s ∈ A, 4 := Finset.sum_le_sum hdeg4
        _ = A.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 16 := by rw [hAeq]
    have h18 : 18 ≤ vertexConnectivity G * Nat.card (SubComp G A) := by
      rw [hκ, hceq]
    omega

/-! ## W13 Theorem 2.1: the structure of `(4,5)`-cuts at `κ = 3`, `tree ≤ 5` -/

/-- Along a walk inside a component `C` of `G - A`, the predicate `x ~ ·` (for a fixed
vertex `x`) changes from false to true through an edge. -/
theorem exists_crossing_of_comp {G : SimpleGraph α} {A : Finset α} {x : α} {C : SubComp G A} :
    ∀ {z w : ↥((A : Set α)ᶜ)} (_p : (G.induce ((A : Set α)ᶜ)).Walk z w),
      z ∈ C → ¬ G.Adj x (z : α) → G.Adj x (w : α) →
      ∃ u v : ↥((A : Set α)ᶜ), u ∈ C ∧ v ∈ C ∧ G.Adj (u : α) (v : α) ∧
        ¬ G.Adj x (u : α) ∧ G.Adj x (v : α) := by
  intro z w p
  induction p with
  | nil => intro _ hz hw; exact absurd hw hz
  | @cons z m w hzm rest ih =>
      intro hz hz' hw
      have hmC : m ∈ C := C.mem_supp_of_adj_mem_supp hz hzm
      by_cases hm : G.Adj x (m : α)
      · exact ⟨z, m, hz, hmC, hzm, hz', hm⟩
      · exact ih hmC hm hw

/-- Two vertices lying in different components of `G - A` are distinct. -/
theorem ne_of_mem_of_mem {G : SimpleGraph α} {A : Finset α} {C C' : SubComp G A}
    (h : C ≠ C') {x y : ↥((A : Set α)ᶜ)} (hx : x ∈ C) (hy : y ∈ C') :
    (x : α) ≠ (y : α) :=
  fun heq => h (ConnectedComponent.eq_of_common_vertex hx (Subtype.ext heq ▸ hy))

/-- At a `(4,5)`-cut with `κ = 3`, `tree ≤ 5`: every `a ∈ A` has attach degree at most `4`,
the total number of missed attachments is at most `5`, and at most one `a ∈ A` has
attach degree at most `3`. -/
theorem four_five_miss_bound
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 4)
    (hc : Fintype.card (SubComp G A) = 5) :
    (∀ a ∈ A, attachDeg G A a ≤ 4) ∧
      (∑ a ∈ A, (5 - attachDeg G A a) ≤ 5) ∧
      (∀ a ∈ A, ∀ a' ∈ A, attachDeg G A a ≤ 3 → attachDeg G A a' ≤ 3 → a = a') := by
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  classical
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  have hdeg4 : ∀ a ∈ A, attachDeg G A a ≤ 4 := by
    intro a ha
    have := star_le_largestInducedTreeSize_of_attachDeg (G := G) ha
    omega
  have hmiss : ∑ a ∈ A, (5 - attachDeg G A a) ≤ 5 := by
    have hcount := vertexConnectivity_mul_card_le_sum_attachDeg (G := G) hconn hc2
    rw [hκ, hcN] at hcount
    have hpair : ∀ a ∈ A, (5 - attachDeg G A a) + attachDeg G A a = 5 := by
      intro a ha
      have := hdeg4 a ha
      omega
    have hsum : ∑ a ∈ A, ((5 - attachDeg G A a) + attachDeg G A a) = ∑ _a ∈ A, 5 :=
      Finset.sum_congr rfl hpair
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hA] at hsum
    omega
  refine ⟨hdeg4, hmiss, ?_⟩
  intro a ha a' ha' h3 h3'
  by_contra hne
  have hma : 2 ≤ 5 - attachDeg G A a := by omega
  have hma' : 2 ≤ 5 - attachDeg G A a' := by omega
  have hsum1 := Finset.add_sum_erase A (fun z => 5 - attachDeg G A z) ha
  have ha'_mem : a' ∈ A.erase a := Finset.mem_erase.mpr ⟨fun h : a' = a => hne h.symm, ha'⟩
  have hsum2 := Finset.add_sum_erase (A.erase a) (fun z => 5 - attachDeg G A z) ha'_mem
  have hrest_ge : 2 ≤ ∑ z ∈ (A.erase a).erase a', (5 - attachDeg G A z) := by
    have h1 : ∀ z ∈ (A.erase a).erase a', 1 ≤ 5 - attachDeg G A z := by
      intro z hz
      have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have := hdeg4 z hzA
      omega
    have hle := Finset.sum_le_sum h1
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hcard : ((A.erase a).erase a').card = 2 := by
      rw [Finset.card_erase_of_mem ha'_mem, Finset.card_erase_of_mem ha, hA]
    rw [hcard] at hle
    omega
  omega

/-- At a `(4,5)`-cut with `κ = 3`: a component is missed by at most one vertex of `A`. -/
theorem four_five_miss_unique
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (A : Finset α) (hA : A.card = 4)
    (hc : Fintype.card (SubComp G A) = 5) :
    ∀ (C : SubComp G A) (x y : α), x ∈ A → y ∈ A →
      x ∉ touchSet G A C → y ∉ touchSet G A C → x = y := by
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  classical
  intro C x y hx hy hxT hyT
  by_contra hne
  have hT3 : 3 ≤ (touchSet G A C).card := by
    have := vertexConnectivity_le_card_touchSet hconn hc2 C
    omega
  have hTsub : touchSet G A C ⊆ A := fun z hz => (mem_touchSet.mp hz).1
  have hxy_sub : ({x, y} : Finset α) ⊆ A \ touchSet G A C := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    · exact Finset.mem_sdiff.mpr ⟨hy, hyT⟩
  have hxy_card : ({x, y} : Finset α).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have h2 : 2 ≤ (A \ touchSet G A C).card := by
    have := Finset.card_le_card hxy_sub
    omega
  have hunion : touchSet G A C ∪ (A \ touchSet G A C) = A := by
    rw [Finset.union_sdiff_of_subset hTsub]
  have hdisj : Disjoint (touchSet G A C) (A \ touchSet G A C) :=
    Finset.disjoint_sdiff
  have hcard : (touchSet G A C).card + (A \ touchSet G A C).card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- **Theorem 2.1(i)** (W13): at a `(4,5)`-cut of a 3-connected graph with `tree ≤ 5`,
every component of `G - A` is a clique. -/
theorem four_five_cut_components_clique
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 4)
    (hc : Fintype.card (SubComp G A) = 5) :
    ∀ C : SubComp G A, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj (x : α) (y : α) := by
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  classical
  obtain ⟨hdeg4, hmiss, huniq⟩ := four_five_miss_bound G hconn hκ htree A hA hc
  have hT3 : ∀ C : SubComp G A, 3 ≤ (touchSet G A C).card := by
    intro C
    have := vertexConnectivity_le_card_touchSet hconn hc2 C
    omega
  intro C p hp q hq hpq
  by_contra hnab
  -- a vertex `x ∈ A` touching `C` with attach degree `4`
  have hTpos : (touchSet G A C).Nonempty := Finset.card_pos.mp (by have := hT3 C; omega)
  have hex : ∃ x ∈ touchSet G A C, attachDeg G A x = 4 := by
    by_contra h
    push Not at h
    have hall : ∀ x ∈ touchSet G A C, attachDeg G A x ≤ 3 := by
      intro x hx
      have hx4 := hdeg4 x (mem_touchSet.mp hx).1
      have hne := h x hx
      omega
    have hsub : (touchSet G A C).card ≤ 1 := by
      obtain ⟨x0, hx0⟩ := hTpos
      have heq : ∀ y ∈ touchSet G A C, y = x0 := fun y hy =>
        huniq y (mem_touchSet.mp hy).1 x0 (mem_touchSet.mp hx0).1 (hall y hy) (hall x0 hx0)
      have hsub' : touchSet G A C ⊆ {x0} := by
        intro y hy
        rw [heq y hy]
        exact Finset.mem_singleton_self x0
      have := Finset.card_le_card hsub'
      simpa using this
    have := hT3 C
    omega
  obtain ⟨x, hxT, hx4⟩ := hex
  have hxA : x ∈ A := (mem_touchSet.mp hxT).1
  have hC : touch G A x C := (mem_touchSet.mp hxT).2
  have hCT : C ∈ attachSet G A x := mem_attachSet.mpr hC
  obtain ⟨s0, hs0C, hxs0⟩ := hC
  -- three other components touched by `x`
  have hattach_card : (attachSet G A x).card = 4 := by
    rw [← attachDeg_eq_attachSet_card, hx4]
  set T : Finset (SubComp G A) := (attachSet G A x).erase C with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_erase_of_mem hCT, hattach_card]
  obtain ⟨D1, D2, D3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have hD1 : D1 ∈ T := hTeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
  have hD2 : D2 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
  have hD3 : D3 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
  have hD1C : D1 ≠ C := Finset.ne_of_mem_erase hD1
  have hD2C : D2 ≠ C := Finset.ne_of_mem_erase hD2
  have hD3C : D3 ≠ C := Finset.ne_of_mem_erase hD3
  obtain ⟨v1, hv1, hxv1⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD1)
  obtain ⟨v2, hv2, hxv2⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD2)
  obtain ⟨v3, hv3, hxv3⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD3)
  have hv12 : (v1 : α) ≠ (v2 : α) := by
    intro h
    exact h12 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv2))
  have hv13 : (v1 : α) ≠ (v3 : α) := by
    intro h
    exact h13 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv3))
  have hv23 : (v2 : α) ≠ (v3 : α) := by
    intro h
    exact h23 (ConnectedComponent.eq_of_common_vertex hv2 (Subtype.ext h ▸ hv3))
  by_cases hcompl : ∀ u : ↥((A : Set α)ᶜ), u ∈ C → G.Adj x (u : α)
  · -- star `K_{1,5}` with leaves `p, q, v1, v2, v3`
    set L : Finset α := {(p : α), (q : α), (v1 : α), (v2 : α), (v3 : α)} with hL
    have hLcard : L.card = 5 := by
      rw [hL]
      have h0 : (p : α) ∉ ({(q : α), (v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h
        · exact hpq (Subtype.ext h)
        · exact ne_of_mem_of_mem hD1C.symm hp hv1 h
        · exact ne_of_mem_of_mem hD2C.symm hp hv2 h
        · exact ne_of_mem_of_mem hD3C.symm hp hv3 h
      have h1 : (q : α) ∉ ({(v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ne_of_mem_of_mem hD1C.symm hq hv1 h
        · exact ne_of_mem_of_mem hD2C.symm hq hv2 h
        · exact ne_of_mem_of_mem hD3C.symm hq hv3 h
      have h2 : (v1 : α) ∉ ({(v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hv12 h
        · exact hv13 h
      have h3 : (v2 : α) ∉ ({(v3 : α)} : Finset α) := by
        rw [Finset.mem_singleton]
        exact hv23
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
        Finset.card_singleton]
    have hxL : x ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · exact p.2 (h ▸ hxA)
      · exact q.2 (h ▸ hxA)
      · exact v1.2 (h ▸ hxA)
      · exact v2.2 (h ▸ hxA)
      · exact v3.2 (h ▸ hxA)
    have hadj : ∀ y ∈ L, G.Adj x y := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hcompl p hp
      · exact hcompl q hq
      · exact hxv1
      · exact hxv2
      · exact hxv3
    have hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rw [hL] at hy hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact hnab
      · exact not_adj_of_mem_ne hD1C.symm hp hv1
      · exact not_adj_of_mem_ne hD2C.symm hp hv2
      · exact not_adj_of_mem_ne hD3C.symm hp hv3
      · exact fun h => hnab h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne hD1C.symm hq hv1
      · exact not_adj_of_mem_ne hD2C.symm hq hv2
      · exact not_adj_of_mem_ne hD3C.symm hq hv3
      · exact fun h => not_adj_of_mem_ne hD1C.symm hp hv1 h.symm
      · exact fun h => not_adj_of_mem_ne hD1C.symm hq hv1 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h12 hv1 hv2
      · exact not_adj_of_mem_ne h13 hv1 hv3
      · exact fun h => not_adj_of_mem_ne hD2C.symm hp hv2 h.symm
      · exact fun h => not_adj_of_mem_ne hD2C.symm hq hv2 h.symm
      · exact fun h => not_adj_of_mem_ne h12 hv1 hv2 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h23 hv2 hv3
      · exact fun h => not_adj_of_mem_ne hD3C.symm hp hv3 h.symm
      · exact fun h => not_adj_of_mem_ne hD3C.symm hq hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h13 hv1 hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h23 hv2 hv3 h.symm
      · exact absurd rfl hyz
    have hstar := star_le_largestInducedTreeSize G L hxL hadj hind
    rw [hLcard] at hstar
    omega
  · -- `x` has a non-neighbour `z` in `C`: a double star with centres `x`, `w`
    push Not at hcompl
    obtain ⟨zn, hznC, hxzn⟩ := hcompl
    obtain ⟨u, w, huC, hwC, huw, hxu, hxw⟩ := exists_crossing_of_comp
      (C.reachable_of_mem_supp hznC hs0C).some hznC hxzn hxs0
    set L : Finset α := {(u : α), (v1 : α), (v2 : α), (v3 : α)} with hL
    have hLcard : L.card = 4 := by
      rw [hL]
      have h0 : (u : α) ∉ ({(v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ne_of_mem_of_mem hD1C.symm huC hv1 h
        · exact ne_of_mem_of_mem hD2C.symm huC hv2 h
        · exact ne_of_mem_of_mem hD3C.symm huC hv3 h
      have h1 : (v1 : α) ∉ ({(v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hv12 h
        · exact hv13 h
      have h2 : (v2 : α) ∉ ({(v3 : α)} : Finset α) := by
        rw [Finset.mem_singleton]
        exact hv23
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hxL : x ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact u.2 (h ▸ hxA)
      · exact v1.2 (h ▸ hxA)
      · exact v2.2 (h ▸ hxA)
      · exact v3.2 (h ▸ hxA)
    have hwL : (w : α) ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact huw.ne h.symm
      · exact ne_of_mem_of_mem hD1C.symm hwC hv1 h
      · exact ne_of_mem_of_mem hD2C.symm hwC hv2 h
      · exact ne_of_mem_of_mem hD3C.symm hwC hv3 h
    have hne : ∀ y ∈ L, (G.Adj y x ↔ ¬ G.Adj y (w : α)) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h.symm hxu, fun h => absurd huw h⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD1C hv1 hwC, fun _ => hxv1.symm⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD2C hv2 hwC, fun _ => hxv2.symm⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD3C hv3 hwC, fun _ => hxv3.symm⟩
    have hsome : ∀ y ∈ L, G.Adj y x ∨ G.Adj y (w : α) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr huw
      · exact Or.inl hxv1.symm
      · exact Or.inl hxv2.symm
      · exact Or.inl hxv3.symm
    have hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rw [hL] at hy hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne hD1C.symm huC hv1
      · exact not_adj_of_mem_ne hD2C.symm huC hv2
      · exact not_adj_of_mem_ne hD3C.symm huC hv3
      · exact fun h => not_adj_of_mem_ne hD1C.symm huC hv1 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h12 hv1 hv2
      · exact not_adj_of_mem_ne h13 hv1 hv3
      · exact fun h => not_adj_of_mem_ne hD2C.symm huC hv2 h.symm
      · exact fun h => not_adj_of_mem_ne h12 hv1 hv2 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h23 hv2 hv3
      · exact fun h => not_adj_of_mem_ne hD3C.symm huC hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h13 hv1 hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h23 hv2 hv3 h.symm
      · exact absurd rfl hyz
    have hds := double_star_le_largestInducedTreeSize G hxw L hxL hwL hne hsome hind
    rw [hLcard] at hds
    omega


/-! ## W14 additions: Theorem 2.1(ii), (iii) of W13 (superseding the W13 section above) -/

-- Use a single Fintype instance for component types in the new code below, so that
-- Finset.univ and Fintype.card are always elaborated with the same instance.
attribute [-instance] SimpleGraph.instFintypeConnectedComponent
/-! ## The six-vertex `T` tree -/

/-- Adjacency of `finSuccTree 5 ![0,1,0,3,0]`: the tree with edges
`0-1, 1-2, 0-3, 3-4, 0-5` (a path `2-1-0-3-4` with a leaf `5` at `0`). -/
private lemma fin6_T_adj (hp : ∀ i : Fin 5, ((![0, 1, 0, 3, 0] : Fin 5 → Fin 6) i).val ≤ i.val)
    (i j : Fin 6) : (finSuccTree 5 ![0, 1, 0, 3, 0] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
        (i = 0 ∧ j = 5) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 0 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
        (j = 0 ∧ i = 5)) := by
  fin_cases i <;> fin_cases j <;> simp only [finSuccTree] <;> decide

/-- `largestInducedTreeSize G ≤ 5` excludes the induced six-vertex `T` tree: a vertex `x`
with neighbours `y, w, q`, where `y` has a further neighbour `z` and `w` a further
neighbour `w'`, and all other pairs are non-adjacent. -/
lemma no_induced_six_T_of_tree_le_five (G : SimpleGraph α) (ht : largestInducedTreeSize G ≤ 5)
    {x y z w w' q : α} (h6 : Function.Injective ![x, y, z, w, w', q])
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxw : G.Adj x w) (hww' : G.Adj w w')
    (hxq : G.Adj x q)
    (hnxz : ¬ G.Adj x z) (hnxw' : ¬ G.Adj x w') (hnyw : ¬ G.Adj y w)
    (hnyw' : ¬ G.Adj y w') (hnyq : ¬ G.Adj y q) (hnzw : ¬ G.Adj z w)
    (hnzw' : ¬ G.Adj z w') (hnzq : ¬ G.Adj z q) (hnwq : ¬ G.Adj w q)
    (hnw'q : ¬ G.Adj w' q) : False := by
  let p : Fin 5 → Fin 6 := ![0, 1, 0, 3, 0]
  have hp : ∀ i : Fin 5, (p i).val ≤ i.val := by decide
  have h6le : 6 ≤ largestInducedTreeSize G := by
    refine k_le_of_induced_tree_finK G (finSuccTree 5 p hp) (finSuccTree_isTree 5 p hp)
      ![x, y, z, w, w', q] h6 ?_
    intro i j
    rw [fin6_T_adj hp i j]
    have hyx : G.Adj y x := hxy.symm
    have hzy : G.Adj z y := hyz.symm
    have hwx : G.Adj w x := hxw.symm
    have hw'w : G.Adj w' w := hww'.symm
    have hqx : G.Adj q x := hxq.symm
    have hnzx : ¬ G.Adj z x := fun h => hnxz h.symm
    have hnw'x : ¬ G.Adj w' x := fun h => hnxw' h.symm
    have hnwy : ¬ G.Adj w y := fun h => hnyw h.symm
    have hnw'y : ¬ G.Adj w' y := fun h => hnyw' h.symm
    have hnqy : ¬ G.Adj q y := fun h => hnyq h.symm
    have hnwz : ¬ G.Adj w z := fun h => hnzw h.symm
    have hnw'z : ¬ G.Adj w' z := fun h => hnzw' h.symm
    have hnqz : ¬ G.Adj q z := fun h => hnzq h.symm
    have hnqw : ¬ G.Adj q w := fun h => hnwq h.symm
    have hnqw' : ¬ G.Adj q w' := fun h => hnw'q h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hxy, hyx, hyz, hzy, hxw, hwx, hww', hw'w, hxq, hqx,
        hnxz, hnzx, hnxw', hnw'x, hnyw, hnwy, hnyw', hnw'y, hnyq, hnqy,
        hnzw, hnwz, hnzw', hnw'z, hnzq, hnqz, hnwq, hnqw, hnw'q, hnqw']
  omega

/-! ## Completeness at four attached components -/

/-- `s` is complete to the component `C` of `G - A`: adjacent to every vertex of `C`. -/
def CompleteTo (G : SimpleGraph α) (A : Finset α) (s : α) (C : SubComp G A) : Prop :=
  ∀ x : ↥((A : Set α)ᶜ), x ∈ C → G.Adj s (x : α)

/-- If `s ∈ A` touches exactly four components of `G - A` and `C` is a clique component
touched by `s`, then `s` is complete to `C` (an induced double star with four leaves
would otherwise give a 6-vertex induced tree, contradicting `tree ≤ 5`). -/
theorem completeTo_of_attachDeg_four_of_clique
    (G : SimpleGraph α) (htree : largestInducedTreeSize G ≤ 5)
    {A : Finset α} {s : α} (hs : s ∈ A)
    (h4 : attachDeg G A s = 4)
    {C : SubComp G A} (hC : touch G A s C)
    (hCcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj (x : α) (y : α)) :
    CompleteTo G A s C := by
  classical
  intro z hzC
  by_contra hnsz
  obtain ⟨y, hyC, hsy⟩ := hC
  have hyz : y ≠ z := by
    intro h
    exact hnsz (h ▸ hsy)
  have hzy : G.Adj (y : α) (z : α) := hCcl y hyC z hzC hyz
  have hCmem : C ∈ attachSet G A s := mem_attachSet.mpr ⟨y, hyC, hsy⟩
  have hcard : (attachSet G A s).card = 4 := by
    rw [← attachDeg_eq_attachSet_card]
    exact h4
  set T : Finset (SubComp G A) := (attachSet G A s).erase C with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_erase_of_mem hCmem, hcard]
  obtain ⟨D1, D2, D3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have hD1 : D1 ∈ T := hTeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
  have hD2 : D2 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
  have hD3 : D3 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
  have hD1C : D1 ≠ C := Finset.ne_of_mem_erase hD1
  have hD2C : D2 ≠ C := Finset.ne_of_mem_erase hD2
  have hD3C : D3 ≠ C := Finset.ne_of_mem_erase hD3
  obtain ⟨v1, hv1, hsv1⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD1)
  obtain ⟨v2, hv2, hsv2⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD2)
  obtain ⟨v3, hv3, hsv3⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD3)
  have hv12 : (v1 : α) ≠ (v2 : α) := fun h => h12 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv2))
  have hv13 : (v1 : α) ≠ (v3 : α) := fun h => h13 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv3))
  have hv23 : (v2 : α) ≠ (v3 : α) := fun h => h23 (ConnectedComponent.eq_of_common_vertex hv2 (Subtype.ext h ▸ hv3))
  set L : Finset α := {(z : α), (v1 : α), (v2 : α), (v3 : α)} with hL
  have hLcard : L.card = 4 := by
    rw [hL]
    have h0 : (z : α) ∉ ({(v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact ne_of_mem_of_mem hD1C.symm hzC hv1 h
      · exact ne_of_mem_of_mem hD2C.symm hzC hv2 h
      · exact ne_of_mem_of_mem hD3C.symm hzC hv3 h
    have h1 : (v1 : α) ∉ ({(v2 : α), (v3 : α)} : Finset α) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hv12 h
      · exact hv13 h
    have h2 : (v2 : α) ∉ ({(v3 : α)} : Finset α) := by
      rw [Finset.mem_singleton]
      exact hv23
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hyL : (y : α) ∉ L := by
    intro h
    rw [hL] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hyz (Subtype.ext h)
    · exact ne_of_mem_of_mem hD1C.symm hyC hv1 h
    · exact ne_of_mem_of_mem hD2C.symm hyC hv2 h
    · exact ne_of_mem_of_mem hD3C.symm hyC hv3 h
  have hsL : s ∉ L := by
    intro h
    rw [hL] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact z.2 (h ▸ hs)
    · exact v1.2 (h ▸ hs)
    · exact v2.2 (h ▸ hs)
    · exact v3.2 (h ▸ hs)
  have hne : ∀ x ∈ L, (G.Adj x s ↔ ¬ G.Adj x y) := by
    intro x hx
    rw [hL] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h.symm hnsz, fun h => absurd hzy.symm h⟩
    · exact ⟨fun _ => not_adj_of_mem_ne hD1C hv1 hyC, fun _ => hsv1.symm⟩
    · exact ⟨fun _ => not_adj_of_mem_ne hD2C hv2 hyC, fun _ => hsv2.symm⟩
    · exact ⟨fun _ => not_adj_of_mem_ne hD3C hv3 hyC, fun _ => hsv3.symm⟩
  have hsome : ∀ x ∈ L, G.Adj x s ∨ G.Adj x y := by
    intro x hx
    rw [hL] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hzy.symm
    · exact Or.inl hsv1.symm
    · exact Or.inl hsv2.symm
    · exact Or.inl hsv3.symm
  have hind : ∀ x ∈ L, ∀ y' ∈ L, x ≠ y' → ¬ G.Adj x y' := by
    intro x hx y' hy' hxy
    rw [hL] at hx hy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy'
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact not_adj_of_mem_ne hD1C.symm hzC hv1
    · exact not_adj_of_mem_ne hD2C.symm hzC hv2
    · exact not_adj_of_mem_ne hD3C.symm hzC hv3
    · exact not_adj_of_mem_ne hD1C hv1 hzC
    · exact absurd rfl hxy
    · exact not_adj_of_mem_ne h12 hv1 hv2
    · exact not_adj_of_mem_ne h13 hv1 hv3
    · exact not_adj_of_mem_ne hD2C hv2 hzC
    · exact not_adj_of_mem_ne h12.symm hv2 hv1
    · exact absurd rfl hxy
    · exact not_adj_of_mem_ne h23 hv2 hv3
    · exact not_adj_of_mem_ne hD3C hv3 hzC
    · exact not_adj_of_mem_ne h13.symm hv3 hv1
    · exact not_adj_of_mem_ne h23.symm hv3 hv2
    · exact absurd rfl hxy
  have hds := double_star_le_largestInducedTreeSize G hsy L hsL hyL hne hsome hind
  rw [hLcard] at hds
  omega

/-! ## Theorem 2.1(ii): `α = 5` at a `(4,5)`-cut -/

/-- An injective 6-tuple from 15 pairwise inequalities. -/
private lemma injective_six {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The components of `G - A` not completely adjacent to `a`. -/
noncomputable def nonCompleteSet (G : SimpleGraph α) (A : Finset α) (a : α) :
    Finset (SubComp G A) := by
  classical
  letI := Fintype.ofFinite (SubComp G A)
  exact Finset.univ.filter (fun C => ¬ CompleteTo G A a C)

lemma mem_nonCompleteSet {G : SimpleGraph α} {A : Finset α} {a : α} {C : SubComp G A} :
    C ∈ nonCompleteSet G A a ↔ ¬ CompleteTo G A a C := by
  classical
  letI := Fintype.ofFinite (SubComp G A)
  simp [nonCompleteSet]

/-- A component missed by `a` is not completely adjacent to `a`. -/
lemma mem_nonCompleteSet_of_notMem_attachSet {G : SimpleGraph α} {A : Finset α} {a : α}
    {C : SubComp G A} (h : C ∉ attachSet G A a) : C ∈ nonCompleteSet G A a := by
  rw [mem_nonCompleteSet]
  intro hcomp
  obtain ⟨x, hx⟩ := C.nonempty_supp
  exact h (mem_attachSet.mpr (touch_of_adj_mem hx (hcomp x hx)))

/-- If `a` touches exactly four components of `G - A` (all cliques), then the components
not completely adjacent to `a` are exactly the missed ones, so there is exactly one. -/
lemma card_nonCompleteSet_eq_one_of_attachDeg_four
    (G : SimpleGraph α) (htree : largestInducedTreeSize G ≤ 5)
    {A : Finset α} (hA : Fintype.card (SubComp G A) = 5)
    {a : α} (ha : a ∈ A) (h4 : attachDeg G A a = 4)
    (hcl : ∀ C : SubComp G A, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj (x : α) (y : α)) :
    (nonCompleteSet G A a).card = 1 := by
  classical
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact hA
  have heq : nonCompleteSet G A a = Finset.univ \ attachSet G A a := by
    ext C
    constructor
    · intro hC
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ C, ?_⟩
      intro hAtt
      exact (mem_nonCompleteSet.mp hC)
        (completeTo_of_attachDeg_four_of_clique G htree ha h4 (mem_attachSet.mp hAtt) (hcl C))
    · intro hC
      exact mem_nonCompleteSet_of_notMem_attachSet (Finset.mem_sdiff.mp hC).2
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_eq_nat_card,
    hcN, ← attachDeg_eq_attachSet_card, h4]

/-- If a vertex `a ∈ A` is not completely adjacent to any component of a `(4,5)`-cut, then
`G` has an induced 6-vertex tree, contradicting `tree ≤ 5`. -/
theorem false_of_nonCompleteSet_eq_univ
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 4) (hc : Fintype.card (SubComp G A) = 5)
    (a : α) (ha : a ∈ A) (huniv : nonCompleteSet G A a = Finset.univ) : False := by
  classical
  have hclique := four_five_cut_components_clique G hconn hκ htree A hA hc
  obtain ⟨hdeg4, hmiss, huniq⟩ := four_five_miss_bound G hconn hκ htree A hA hc
  have h3 : attachDeg G A a = 3 := by
    have hne4 : attachDeg G A a ≠ 4 := by
      intro h4
      have h1 := card_nonCompleteSet_eq_one_of_attachDeg_four G htree hc ha h4 hclique
      rw [huniv] at h1
      have h5 : (Finset.univ : Finset (SubComp G A)).card = 5 := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, hc]
      omega
    have hle : attachDeg G A a ≤ 3 := by
      have := hdeg4 a ha
      omega
    by_contra hne3
    have hle2 : attachDeg G A a ≤ 2 := by omega
    -- the total number of misses would exceed `5`
    have hrest : 3 ≤ ∑ z ∈ A.erase a, (5 - attachDeg G A z) := by
      have h1 : ∀ z ∈ A.erase a, 1 ≤ 5 - attachDeg G A z := by
        intro z hz
        have hzA : z ∈ A := Finset.mem_of_mem_erase hz
        have := hdeg4 z hzA
        omega
      have hle' := Finset.sum_le_sum h1
      rw [Finset.sum_const, smul_eq_mul] at hle'
      have hcard : (A.erase a).card = 3 := by
        rw [Finset.card_erase_of_mem ha, hA]
      rw [hcard] at hle'
      omega
    have hsum1 : ∑ z ∈ A, (5 - attachDeg G A z)
        = (5 - attachDeg G A a) + ∑ z ∈ A.erase a, (5 - attachDeg G A z) :=
      (Finset.add_sum_erase A (fun z => 5 - attachDeg G A z) ha).symm
    have hlow : 3 ≤ 5 - attachDeg G A a := by omega
    omega
  -- three touched components, none completely adjacent
  have hAcard : (attachSet G A a).card = 3 := by
    rw [← attachDeg_eq_attachSet_card]; exact h3
  obtain ⟨D1, D2, D3, h12, h13, h23, hDeq⟩ := Finset.card_eq_three.mp hAcard
  have hD1 : D1 ∈ attachSet G A a := hDeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
  have hD2 : D2 ∈ attachSet G A a :=
    hDeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
  have hD3 : D3 ∈ attachSet G A a :=
    hDeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
  -- a non-neighbour and a neighbour in each touched component
  have hdata : ∀ D ∈ attachSet G A a, ∃ y ∈ D, ∃ z ∈ D,
      G.Adj a (y : α) ∧ ¬ G.Adj a (z : α) ∧ G.Adj (y : α) (z : α) := by
    intro D hD
    obtain ⟨y, hy, hay⟩ := mem_attachSet.mp hD
    have hnc : ¬ CompleteTo G A a D := by
      rw [← mem_nonCompleteSet, huniv]
      exact Finset.mem_univ D
    rw [CompleteTo] at hnc
    push Not at hnc
    obtain ⟨z, hz, haz⟩ := hnc
    refine ⟨y, hy, z, hz, hay, haz, ?_⟩
    exact hclique D y hy z hz (by rintro rfl; exact haz hay)
  obtain ⟨y1, hy1, z1, hz1, hay1, haz1, hyz1⟩ := hdata D1 hD1
  obtain ⟨y2, hy2, z2, hz2, hay2, haz2, hyz2⟩ := hdata D2 hD2
  obtain ⟨y3, hy3, z3, hz3, hay3, haz3, hyz3⟩ := hdata D3 hD3
  -- the induced `T` tree
  have h6 : Function.Injective ![a, (y1 : α), (z1 : α), (y2 : α), (z2 : α), (y3 : α)] := by
    apply injective_six
    · exact fun h => y1.2 (h ▸ ha)
    · exact fun h => z1.2 (h ▸ ha)
    · exact fun h => y2.2 (h ▸ ha)
    · exact fun h => z2.2 (h ▸ ha)
    · exact fun h => y3.2 (h ▸ ha)
    · exact hyz1.ne
    · exact ne_of_mem_of_mem h12 hy1 hy2
    · exact ne_of_mem_of_mem h12 hy1 hz2
    · exact ne_of_mem_of_mem h13 hy1 hy3
    · exact ne_of_mem_of_mem h12 hz1 hy2
    · exact ne_of_mem_of_mem h12 hz1 hz2
    · exact ne_of_mem_of_mem h13 hz1 hy3
    · exact hyz2.ne
    · exact ne_of_mem_of_mem h23 hy2 hy3
    · exact ne_of_mem_of_mem h23 hz2 hy3
  exact no_induced_six_T_of_tree_le_five G htree h6 hay1 hyz1 hay2 hyz2 hay3
    haz1 haz2 (not_adj_of_mem_ne h12 hy1 hy2) (not_adj_of_mem_ne h12 hy1 hz2)
    (not_adj_of_mem_ne h13 hy1 hy3) (not_adj_of_mem_ne h12 hz1 hy2)
    (not_adj_of_mem_ne h12 hz1 hz2) (not_adj_of_mem_ne h13 hz1 hy3)
    (not_adj_of_mem_ne h23 hy2 hy3) (not_adj_of_mem_ne h23 hz2 hy3)

/-- **Theorem 2.1(ii)** (W13): at a `(4,5)`-cut of a 3-connected graph with `tree ≤ 5`,
`α(G) = 5`. -/
theorem four_five_indepNum_eq_five
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 4)
    (hc : Fintype.card (SubComp G A) = 5) : G.indepNum = 5 := by
  classical
  have hcN : Nat.card (SubComp G A) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  have hclique := four_five_cut_components_clique G hconn hκ htree A hA hc
  obtain ⟨hdeg4, hmiss, huniq⟩ := four_five_miss_bound G hconn hκ htree A hA hc
  have hge5 : 5 ≤ G.indepNum := by
    let rep : SubComp G A → ↥((A : Set α)ᶜ) := fun C => Classical.choose C.nonempty_supp
    have hrep : ∀ C, rep C ∈ C := fun C => Classical.choose_spec C.nonempty_supp
    have hinj : Function.Injective rep := fun C C' h =>
      ConnectedComponent.eq_of_common_vertex (hrep C) (h ▸ hrep C')
    let R : Finset α := (Finset.univ : Finset (SubComp G A)).image (fun C => (rep C : α))
    have hRcard : R.card = 5 := by
      rw [Finset.card_image_of_injective _ (fun C C' h => hinj (Subtype.ext h)),
        Finset.card_univ, Fintype.card_eq_nat_card, hcN]
    have hRind : G.IsIndepSet (R : Set α) := by
      intro u hu v hv huv
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hv
      exact not_adj_of_mem_ne (fun h => huv (by rw [h])) (hrep C) (hrep C')
    have := hRind.card_le_indepNum
    omega
  have hle5 : G.indepNum ≤ 5 := by
    obtain ⟨I, hI⟩ := exists_isNIndepSet_indepNum (G := G)
    rw [← hI.card_eq]
    have hIind : G.IsIndepSet (I : Set α) := hI.isIndepSet
    -- split `I` into its `A`-part and the rest
    set S : Finset α := I ∩ A with hS
    have hSsub : S ⊆ A := Finset.inter_subset_right
    let g : ↥(I \ A) → SubComp G A := fun x =>
      (G.induce ((A : Set α)ᶜ)).connectedComponentMk ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
    have hg_mem : ∀ x : ↥(I \ A), (⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ : ↥((A : Set α)ᶜ)) ∈ g x :=
      fun x => ConnectedComponent.connectedComponentMk_mem
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hxI : x.1 ∈ I := (Finset.mem_sdiff.mp x.2).1
      have hyI : y.1 ∈ I := (Finset.mem_sdiff.mp y.2).1
      have hyx : (⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ : ↥((A : Set α)ᶜ)) ∈ g x := by
        rw [hxy]
        exact ConnectedComponent.connectedComponentMk_mem
      have hne : x.1 = y.1 := by
        by_contra hne
        have hadj : G.Adj (x.1 : α) (y.1 : α) :=
          hclique (g x) ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ (hg_mem x)
            ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ hyx
            (fun h => hne (congrArg (fun v : ↥((A : Set α)ᶜ) => (v : α)) h))
        exact hIind hxI hyI hne hadj
      exact Subtype.ext hne
    have hTcard : (Finset.univ.image g).card = (I \ A).card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
    have hTsub : ∀ a ∈ S, (Finset.univ.image g) ⊆ nonCompleteSet G A a := by
      intro a ha C hC
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      rw [mem_nonCompleteSet]
      intro hcomp
      have hxI : x.1 ∈ I := (Finset.mem_sdiff.mp x.2).1
      have haI : a ∈ I := (Finset.mem_inter.mp ha).1
      have haA : a ∈ A := (Finset.mem_inter.mp ha).2
      have hxa : x.1 ≠ a := fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ haA)
      exact hIind hxI haI hxa (hcomp ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ (hg_mem x)).symm
    have hIcard : I.card = S.card + (I \ A).card := by
      have h := Finset.card_sdiff_add_card_inter I A
      rw [hS]
      omega
    have hTle5 : (Finset.univ.image g).card ≤ 5 := by
      calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (SubComp G A)).card :=
            Finset.card_le_univ _
        _ = 5 := by rw [Finset.card_univ, Fintype.card_eq_nat_card, hcN]
    have hbound : I.card ≤ 5 := by
      rcases Finset.eq_empty_or_nonempty S with hSe | ⟨a, ha⟩
      · have hS0 : S.card = 0 := by rw [hSe]; rfl
        omega
      · by_cases h1 : S.card = 1
        · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
          have hab : a = b := by rw [hb] at ha; simpa using ha
          have hSa : S = {a} := by rw [hb, ← hab]
          have hnon : nonCompleteSet G A a ≠ Finset.univ := by
            intro h
            exact false_of_nonCompleteSet_eq_univ G hconn hκ htree A hA hc a
              (hSsub ha) h
          have hle4 : (nonCompleteSet G A a).card ≤ 4 := by
            have hle5' : (nonCompleteSet G A a).card ≤ 5 := by
              calc (nonCompleteSet G A a).card ≤ (Finset.univ : Finset (SubComp G A)).card :=
                    Finset.card_le_univ _
                _ = 5 := by rw [Finset.card_univ, Fintype.card_eq_nat_card, hcN]
            have hne5 : (nonCompleteSet G A a).card ≠ 5 := by
              intro h5
              apply hnon
              exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
                rw [h5, Finset.card_univ, Fintype.card_eq_nat_card, hcN])
            omega
          have hle : (Finset.univ.image g).card ≤ 4 :=
            le_trans
              (Finset.card_le_card (hTsub a (by rw [hSa]; exact Finset.mem_singleton_self a)))
              hle4
          omega
        · have h2 : 2 ≤ S.card := by
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
            omega
          -- some vertex of `S` touches four components
          have hex4 : ∃ a' ∈ S, attachDeg G A a' = 4 := by
            by_contra h
            push Not at h
            have hle3 : ∀ a' ∈ S, attachDeg G A a' ≤ 3 := by
              intro a' ha'
              have h4' := hdeg4 a' (hSsub ha')
              have hne4 := h a' ha'
              omega
            have heq : ∀ a' ∈ S, a' = a := fun a' ha' =>
              huniq a' (hSsub ha') a (hSsub ha) (hle3 a' ha') (hle3 a ha)
            have hsub : S ⊆ {a} := by
              intro a' ha'
              rw [heq a' ha']
              exact Finset.mem_singleton_self a
            have hcard1 : S.card ≤ 1 := by
              have := Finset.card_le_card hsub
              simpa using this
            omega
          obtain ⟨a', ha', h4⟩ := hex4
          have hone : (nonCompleteSet G A a').card = 1 :=
            card_nonCompleteSet_eq_one_of_attachDeg_four G htree hc (hSsub ha') h4 hclique
          have hle1 : (Finset.univ.image g).card ≤ 1 :=
            le_trans (Finset.card_le_card (hTsub a' ha')) (le_of_eq hone)
          have hS4 : S.card ≤ 4 := by
            have := Finset.card_le_card hSsub
            omega
          omega
    exact hbound
  omega

/-- **Theorem 2.1(iii)** (W13, Step 3): at a `(4,5)`-cut with `κ = 3`, `tree ≤ 5`, a
component with at least two vertices has no bad pair: two vertices of `A` cannot have the
same single neighbour `v` in it. -/
theorem four_five_no_bad_pair
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 4) (hc : Fintype.card (SubComp G A) = 5)
    (C : SubComp G A) (hC2 : 2 ≤ Nat.card C)
    (a a' : α) (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a')
    (v : ↥((A : Set α)ᶜ)) (hv : v ∈ C)
    (hbad : (∀ x : ↥((A : Set α)ᶜ), x ∈ C → (G.Adj a (x : α) ↔ x = v)) ∧
            (∀ x : ↥((A : Set α)ᶜ), x ∈ C → (G.Adj a' (x : α) ↔ x = v))) :
    False := by
  classical
  have hclique := four_five_cut_components_clique G hconn hκ htree A hA hc
  obtain ⟨hdeg4, hmiss, huniq⟩ := four_five_miss_bound G hconn hκ htree A hA hc
  have haC : touch G A a C := ⟨v, hv, (hbad.1 v hv).mpr rfl⟩
  have ha'C : touch G A a' C := ⟨v, hv, (hbad.2 v hv).mpr rfl⟩
  -- one of the two touches four components
  have hfour : attachDeg G A a = 4 ∨ attachDeg G A a' = 4 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hle1 : attachDeg G A a ≤ 3 := by have := hdeg4 a ha; omega
    have hle2 : attachDeg G A a' ≤ 3 := by have := hdeg4 a' ha'; omega
    exact hne (huniq a ha a' ha' hle1 hle2)
  -- a vertex with exactly one neighbour in `C`
  have hex : ∃ u : ↥((A : Set α)ᶜ), u ∈ C ∧ u ≠ v := by
    have h2' : 1 < Fintype.card ↥C := by
      rw [Fintype.card_eq_nat_card]
      omega
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card h2' ⟨v, hv⟩
    exact ⟨u.1, u.2, fun h => hu (Subtype.ext h)⟩
  obtain ⟨u, huC, huv⟩ := hex
  rcases hfour with h4 | h4
  · have hcomp := completeTo_of_attachDeg_four_of_clique G htree ha h4 haC (hclique C)
    exact huv (hbad.1 u huC |>.mp (hcomp u huC))
  · have hcomp := completeTo_of_attachDeg_four_of_clique G htree ha' h4 ha'C (hclique C)
    exact huv (hbad.2 u huC |>.mp (hcomp u huC))


theorem false_of_attachDeg_four_of_not_clique
    (G : SimpleGraph α) (htree : largestInducedTreeSize G ≤ 5)
    {A : Finset α} {x : α} (hxA : x ∈ A) (hx4 : attachDeg G A x = 4)
    {C : SubComp G A} (hxT : C ∈ attachSet G A x)
    (hex : ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ ¬ G.Adj (p : α) (q : α)) : False := by
  classical
  have hC : touch G A x C := mem_attachSet.mp hxT
  have hCT : C ∈ attachSet G A x := hxT
  obtain ⟨p, hp, q, hq, hpq, hnab⟩ := hex
  obtain ⟨s0, hs0C, hxs0⟩ := hC
  -- three other components touched by `x`
  have hattach_card : (attachSet G A x).card = 4 := by
    rw [← attachDeg_eq_attachSet_card, hx4]
  set T : Finset (SubComp G A) := (attachSet G A x).erase C with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_erase_of_mem hCT, hattach_card]
  obtain ⟨D1, D2, D3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have hD1 : D1 ∈ T := hTeq.symm ▸ Finset.mem_insert_self D1 {D2, D3}
  have hD2 : D2 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self D2 {D3})
  have hD3 : D3 ∈ T := hTeq.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self D3))
  have hD1C : D1 ≠ C := Finset.ne_of_mem_erase hD1
  have hD2C : D2 ≠ C := Finset.ne_of_mem_erase hD2
  have hD3C : D3 ≠ C := Finset.ne_of_mem_erase hD3
  obtain ⟨v1, hv1, hxv1⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD1)
  obtain ⟨v2, hv2, hxv2⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD2)
  obtain ⟨v3, hv3, hxv3⟩ := mem_attachSet.mp (Finset.mem_of_mem_erase hD3)
  have hv12 : (v1 : α) ≠ (v2 : α) := by
    intro h
    exact h12 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv2))
  have hv13 : (v1 : α) ≠ (v3 : α) := by
    intro h
    exact h13 (ConnectedComponent.eq_of_common_vertex hv1 (Subtype.ext h ▸ hv3))
  have hv23 : (v2 : α) ≠ (v3 : α) := by
    intro h
    exact h23 (ConnectedComponent.eq_of_common_vertex hv2 (Subtype.ext h ▸ hv3))
  by_cases hcompl : ∀ u : ↥((A : Set α)ᶜ), u ∈ C → G.Adj x (u : α)
  · -- star `K_{1,5}` with leaves `p, q, v1, v2, v3`
    set L : Finset α := {(p : α), (q : α), (v1 : α), (v2 : α), (v3 : α)} with hL
    have hLcard : L.card = 5 := by
      rw [hL]
      have h0 : (p : α) ∉ ({(q : α), (v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h
        · exact hpq (Subtype.ext h)
        · exact ne_of_mem_of_mem hD1C.symm hp hv1 h
        · exact ne_of_mem_of_mem hD2C.symm hp hv2 h
        · exact ne_of_mem_of_mem hD3C.symm hp hv3 h
      have h1 : (q : α) ∉ ({(v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ne_of_mem_of_mem hD1C.symm hq hv1 h
        · exact ne_of_mem_of_mem hD2C.symm hq hv2 h
        · exact ne_of_mem_of_mem hD3C.symm hq hv3 h
      have h2 : (v1 : α) ∉ ({(v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hv12 h
        · exact hv13 h
      have h3 : (v2 : α) ∉ ({(v3 : α)} : Finset α) := by
        rw [Finset.mem_singleton]
        exact hv23
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
        Finset.card_singleton]
    have hxL : x ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · exact p.2 (h ▸ hxA)
      · exact q.2 (h ▸ hxA)
      · exact v1.2 (h ▸ hxA)
      · exact v2.2 (h ▸ hxA)
      · exact v3.2 (h ▸ hxA)
    have hadj : ∀ y ∈ L, G.Adj x y := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hcompl p hp
      · exact hcompl q hq
      · exact hxv1
      · exact hxv2
      · exact hxv3
    have hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rw [hL] at hy hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact hnab
      · exact not_adj_of_mem_ne hD1C.symm hp hv1
      · exact not_adj_of_mem_ne hD2C.symm hp hv2
      · exact not_adj_of_mem_ne hD3C.symm hp hv3
      · exact fun h => hnab h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne hD1C.symm hq hv1
      · exact not_adj_of_mem_ne hD2C.symm hq hv2
      · exact not_adj_of_mem_ne hD3C.symm hq hv3
      · exact fun h => not_adj_of_mem_ne hD1C.symm hp hv1 h.symm
      · exact fun h => not_adj_of_mem_ne hD1C.symm hq hv1 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h12 hv1 hv2
      · exact not_adj_of_mem_ne h13 hv1 hv3
      · exact fun h => not_adj_of_mem_ne hD2C.symm hp hv2 h.symm
      · exact fun h => not_adj_of_mem_ne hD2C.symm hq hv2 h.symm
      · exact fun h => not_adj_of_mem_ne h12 hv1 hv2 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h23 hv2 hv3
      · exact fun h => not_adj_of_mem_ne hD3C.symm hp hv3 h.symm
      · exact fun h => not_adj_of_mem_ne hD3C.symm hq hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h13 hv1 hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h23 hv2 hv3 h.symm
      · exact absurd rfl hyz
    have hstar := star_le_largestInducedTreeSize G L hxL hadj hind
    rw [hLcard] at hstar
    omega
  · -- `x` has a non-neighbour `z` in `C`: a double star with centres `x`, `w`
    push Not at hcompl
    obtain ⟨zn, hznC, hxzn⟩ := hcompl
    obtain ⟨u, w, huC, hwC, huw, hxu, hxw⟩ := exists_crossing_of_comp
      (C.reachable_of_mem_supp hznC hs0C).some hznC hxzn hxs0
    set L : Finset α := {(u : α), (v1 : α), (v2 : α), (v3 : α)} with hL
    have hLcard : L.card = 4 := by
      rw [hL]
      have h0 : (u : α) ∉ ({(v1 : α), (v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ne_of_mem_of_mem hD1C.symm huC hv1 h
        · exact ne_of_mem_of_mem hD2C.symm huC hv2 h
        · exact ne_of_mem_of_mem hD3C.symm huC hv3 h
      have h1 : (v1 : α) ∉ ({(v2 : α), (v3 : α)} : Finset α) := by
        intro h
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hv12 h
        · exact hv13 h
      have h2 : (v2 : α) ∉ ({(v3 : α)} : Finset α) := by
        rw [Finset.mem_singleton]
        exact hv23
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hxL : x ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact u.2 (h ▸ hxA)
      · exact v1.2 (h ▸ hxA)
      · exact v2.2 (h ▸ hxA)
      · exact v3.2 (h ▸ hxA)
    have hwL : (w : α) ∉ L := by
      intro h
      rw [hL] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact huw.ne h.symm
      · exact ne_of_mem_of_mem hD1C.symm hwC hv1 h
      · exact ne_of_mem_of_mem hD2C.symm hwC hv2 h
      · exact ne_of_mem_of_mem hD3C.symm hwC hv3 h
    have hne : ∀ y ∈ L, (G.Adj y x ↔ ¬ G.Adj y (w : α)) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h.symm hxu, fun h => absurd huw h⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD1C hv1 hwC, fun _ => hxv1.symm⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD2C hv2 hwC, fun _ => hxv2.symm⟩
      · exact ⟨fun _ => not_adj_of_mem_ne hD3C hv3 hwC, fun _ => hxv3.symm⟩
    have hsome : ∀ y ∈ L, G.Adj y x ∨ G.Adj y (w : α) := by
      intro y hy
      rw [hL] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inr huw
      · exact Or.inl hxv1.symm
      · exact Or.inl hxv2.symm
      · exact Or.inl hxv3.symm
    have hind : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ G.Adj y z := by
      intro y hy z hz hyz
      rw [hL] at hy hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne hD1C.symm huC hv1
      · exact not_adj_of_mem_ne hD2C.symm huC hv2
      · exact not_adj_of_mem_ne hD3C.symm huC hv3
      · exact fun h => not_adj_of_mem_ne hD1C.symm huC hv1 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h12 hv1 hv2
      · exact not_adj_of_mem_ne h13 hv1 hv3
      · exact fun h => not_adj_of_mem_ne hD2C.symm huC hv2 h.symm
      · exact fun h => not_adj_of_mem_ne h12 hv1 hv2 h.symm
      · exact absurd rfl hyz
      · exact not_adj_of_mem_ne h23 hv2 hv3
      · exact fun h => not_adj_of_mem_ne hD3C.symm huC hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h13 hv1 hv3 h.symm
      · exact fun h => not_adj_of_mem_ne h23 hv2 hv3 h.symm
      · exact absurd rfl hyz
    have hds := double_star_le_largestInducedTreeSize G hxw L hxL hwL hne hsome hind
    rw [hLcard] at hds
    omega
/-- At a `(5,6)`-cut with `κ = 3`, `tree ≤ 5`: every `a ∈ A` has attach degree at most `4`,
the total number of missed attachments is between `10` and `12`, and every component is
missed by at most two vertices of `A`. -/
theorem five_six_miss_bound
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 5)
    (hc : Fintype.card (SubComp G A) = 6) :
    (∀ a ∈ A, attachDeg G A a ≤ 4) ∧
      (10 ≤ ∑ a ∈ A, (6 - attachDeg G A a)) ∧
      (∑ a ∈ A, (6 - attachDeg G A a) ≤ 12) ∧
      (∀ C : SubComp G A, (A \ touchSet G A C).card ≤ 2) := by
  have hcN : Nat.card (SubComp G A) = 6 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  classical
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  have hdeg4 : ∀ a ∈ A, attachDeg G A a ≤ 4 := by
    intro a ha
    have := star_le_largestInducedTreeSize_of_attachDeg (G := G) ha
    omega
  have hcount := vertexConnectivity_mul_card_le_sum_attachDeg (G := G) hconn hc2
  rw [hκ, hcN] at hcount
  have hpair : ∀ a ∈ A, (6 - attachDeg G A a) + attachDeg G A a = 6 := by
    intro a ha
    have := hdeg4 a ha
    omega
  have hsum : ∑ a ∈ A, ((6 - attachDeg G A a) + attachDeg G A a) = ∑ _a ∈ A, 6 :=
    Finset.sum_congr rfl hpair
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hA] at hsum
  have hsum_le : ∑ a ∈ A, attachDeg G A a ≤ 20 := by
    have h := Finset.sum_le_sum hdeg4
    rw [Finset.sum_const, smul_eq_mul, hA] at h
    omega
  refine ⟨hdeg4, by omega, by omega, ?_⟩
  intro C
  have hT3 : 3 ≤ (touchSet G A C).card := by
    have := vertexConnectivity_le_card_touchSet hconn hc2 C
    omega
  have hTsub : touchSet G A C ⊆ A := fun z hz => (mem_touchSet.mp hz).1
  rw [Finset.card_sdiff_of_subset hTsub, hA]
  omega

/-- **W14 Lemma 2.1**: at a `(5,6)`-cut of a 3-connected graph with `tree ≤ 5`, every
component of `G - A` is a clique. -/
theorem five_six_cut_components_clique
    (G : SimpleGraph α) (hconn : G.Connected) (hκ : vertexConnectivity G = 3)
    (htree : largestInducedTreeSize G ≤ 5)
    (A : Finset α) (hA : A.card = 5)
    (hc : Fintype.card (SubComp G A) = 6) :
    ∀ C : SubComp G A, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj (x : α) (y : α) := by
  classical
  obtain ⟨hdeg4, _hM10, hM12, _hmiss2⟩ := five_six_miss_bound G hconn hκ htree A hA hc
  have hcN : Nat.card (SubComp G A) = 6 := by
    rw [Nat.card_eq_fintype_card]; exact hc
  have hc2 : 2 ≤ Nat.card (SubComp G A) := by omega
  intro C p hp q hq hpq
  by_contra hnab
  have hT3 : 3 ≤ (touchSet G A C).card := by
    have := vertexConnectivity_le_card_touchSet hconn hc2 C
    omega
  -- every `A`-vertex touching `C` attaches to at most three components
  have hle3 : ∀ a ∈ touchSet G A C, attachDeg G A a ≤ 3 := by
    intro a haT
    have haA : a ∈ A := (mem_touchSet.mp haT).1
    have hle4 := hdeg4 a haA
    by_contra h
    have h4 : attachDeg G A a = 4 := by omega
    exact false_of_attachDeg_four_of_not_clique G htree haA h4
      (mem_attachSet.mpr (mem_touchSet.mp haT).2) ⟨p, hp, q, hq, hpq, hnab⟩
  have hTsub : touchSet G A C ⊆ A := fun z hz => (mem_touchSet.mp hz).1
  have hsplit := Finset.sum_sdiff hTsub (f := fun a => 6 - attachDeg G A a)
  have h1 : 3 * (touchSet G A C).card ≤ ∑ a ∈ touchSet G A C, (6 - attachDeg G A a) := by
    have h : ∀ a ∈ touchSet G A C, 3 ≤ 6 - attachDeg G A a := by
      intro a ha
      have := hle3 a ha
      omega
    have h' := Finset.sum_le_sum h
    rw [Finset.sum_const, smul_eq_mul] at h'
    omega
  have h2 : 2 * (A \ touchSet G A C).card
      ≤ ∑ a ∈ A \ touchSet G A C, (6 - attachDeg G A a) := by
    have h : ∀ a ∈ A \ touchSet G A C, 2 ≤ 6 - attachDeg G A a := by
      intro a ha
      have haA := (Finset.mem_sdiff.mp ha).1
      have := hdeg4 a haA
      omega
    have h' := Finset.sum_le_sum h
    rw [Finset.sum_const, smul_eq_mul] at h'
    omega
  have hcard : (A \ touchSet G A C).card = 5 - (touchSet G A C).card := by
    rw [Finset.card_sdiff_of_subset hTsub, hA]
  have hs5 : (touchSet G A C).card ≤ 5 := by
    have := Finset.card_le_card hTsub
    rwa [hA] at this
  omega

end ProofGen.Conjecture199.K3Tree5
