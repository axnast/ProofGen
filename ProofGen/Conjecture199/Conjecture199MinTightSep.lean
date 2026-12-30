module

public import ProofGen.Conjecture199.Conjecture199WallReductions

/-!
# Target 1: a tight minimum separator with a non-traceable component

If `S` is a minimum separator (`|S| = κ(G)`) with exactly `|S| + 1` components and some
component `C` of `G - S` is not traceable, then `κ(G) + 3 ≤ tree(G)`.

The proof follows the W13 brief:

* the counting argument of Theorem 11 (tight case) shows that every `s ∈ S` touches all
  `|S| + 1` components;
* if `s` has a neighbour and a non-neighbour on an edge of `C`, `conjecture199_of_touch_edge`
  gives `κ + 3 ≤ tree`;
* otherwise `s` is complete to `C`, and together with two non-adjacent vertices of `C` and
  one neighbour in each of the other `κ` components we get an induced star `K_{1, κ+2}`.

This file also carries over the shared `Traceable` definitions of the W13 scratch
`C199Defs` module (a complete graph on a nonempty vertex type is traceable, and a
non-traceable graph has two distinct non-adjacent vertices).

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

open SimpleGraph ProofGen.Conjecture84
open ProofGen.Conjecture199
open ProofGen.Conjecture199.Toughness

namespace ProofGen.Conjecture199

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Shared definitions (from the W13 `C199Defs` module) -/

/-- A graph is traceable when it has a Hamiltonian path. -/
def Traceable (H : SimpleGraph α) : Prop :=
  ∃ a b : α, ∃ p : H.Walk a b, p.IsHamiltonian

/-- A complete graph on a nonempty vertex type is traceable. -/
theorem traceable_of_complete {H : SimpleGraph α} [Nonempty α]
    (h : ∀ a b : α, a ≠ b → H.Adj a b) : Traceable H := by
  classical
  rcases subsingleton_or_nontrivial α with hsub | hnt
  · haveI := hsub
    obtain ⟨x⟩ := (inferInstance : Nonempty α)
    exact ⟨x, x, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
  · haveI := hnt
    have hconn : H.Connected :=
      { preconnected := fun u v => by
          by_cases huv : u = v
          · subst huv
            exact Reachable.refl u
          · exact Adj.reachable (h u v huv)
        nonempty := ‹Nonempty α› }
    obtain ⟨a, b, p, hp⟩ :=
      ProofGen.Conjecture199.hamPath_of_alpha_le_two H hconn
        (fun {a b c} hab _ _ hnab _ _ => hnab (h a b hab))
    exact ⟨a, b, p, hp⟩

/-- A non-traceable graph has two distinct non-adjacent vertices. -/
theorem exists_nonadj_of_not_traceable {H : SimpleGraph α} [Nonempty α]
    (h : ¬ Traceable H) : ∃ a b : α, a ≠ b ∧ ¬ H.Adj a b := by
  by_contra hc
  push Not at hc
  exact h (traceable_of_complete (fun a b hab => by
    have := hc a b
    tauto))

/-! ## Target 1 -/

/-- Tight counting: if `largestInducedTreeSize G ≤ κ + 2`, every vertex of a minimum
separator `S` with `|S| + 1` components touches every component. -/
theorem attachDeg_eq_of_min_tight
    (G : SimpleGraph α) [Nontrivial α] (hconn : G.Connected) (S : Finset α)
    (hS : S.card = vertexConnectivity G)
    (htight : Fintype.card (SubComp G S) = S.card + 1)
    (htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    ∀ s ∈ S, attachDeg G S s = vertexConnectivity G + 1 := by
  have hc : Nat.card (SubComp G S) = vertexConnectivity G + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact htight.trans (by rw [hS])
  classical
  set κ := vertexConnectivity G with hκ
  have hS' : S.card = κ := hS
  have hc' : Nat.card (SubComp G S) = κ + 1 := hc
  have hκpos : 0 < κ := vertexConnectivity_pos_of_connected hconn
  have hc2 : 2 ≤ Nat.card (SubComp G S) := by omega
  have hle : ∀ s ∈ S, attachDeg G S s ≤ κ + 1 := by
    intro s hs
    have := star_le_largestInducedTreeSize_of_attachDeg (G := G) hs
    omega
  have hcount := vertexConnectivity_mul_card_le_sum_attachDeg hconn hc2
  have hsum : ∑ s ∈ S, attachDeg G S s = κ * (κ + 1) := by
    apply le_antisymm
    · calc ∑ s ∈ S, attachDeg G S s ≤ ∑ _s ∈ S, (κ + 1) := Finset.sum_le_sum hle
        _ = S.card * (κ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = κ * (κ + 1) := by rw [hS']
    · calc κ * (κ + 1) = κ * Nat.card (SubComp G S) := by rw [hc']
        _ ≤ ∑ s ∈ S, attachDeg G S s := hcount
  intro s hs
  by_contra hne
  have hlt : attachDeg G S s < κ + 1 := lt_of_le_of_ne (hle s hs) hne
  have hlt_sum : ∑ t ∈ S, attachDeg G S t < ∑ _t ∈ S, (κ + 1) :=
    Finset.sum_lt_sum (fun t ht => hle t ht) ⟨s, hs, hlt⟩
  rw [hsum, Finset.sum_const, smul_eq_mul, hS'] at hlt_sum
  exact absurd hlt_sum (lt_irrefl _)

/-- Target 1, pair form: a tight minimum separator with a component containing two
non-adjacent vertices gives `κ + 3 ≤ tree`. -/
theorem conjecture199_of_min_tight_sep_nonadj
    (G : SimpleGraph α) [Nontrivial α] (hconn : G.Connected) (S : Finset α)
    (hS : S.card = vertexConnectivity G)
    (htight : Fintype.card (SubComp G S) = S.card + 1)
    (C : SubComp G S) {a b : ↥((S : Set α)ᶜ)}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) (hnab : ¬ G.Adj (a : α) (b : α)) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  have hc : Nat.card (SubComp G S) = vertexConnectivity G + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact htight.trans (by rw [hS])
  classical
  by_contra hcon
  push Not at hcon
  have htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2 := by omega
  have hatt : ∀ s ∈ S, attachDeg G S s = vertexConnectivity G + 1 :=
    attachDeg_eq_of_min_tight G hconn S hS htight htree
  have hκpos : 0 < vertexConnectivity G := vertexConnectivity_pos_of_connected hconn
  have hSpos : 0 < S.card := by rw [hS]; exact hκpos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hSpos
  have huniv : attachSet G S s = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← attachDeg_eq_attachSet_card, hatt s hs, Fintype.card_eq_nat_card, hc]
  have htouch : ∀ D : SubComp G S, touch G S s D := fun D =>
    mem_attachSet.mp (by rw [huniv]; exact Finset.mem_univ D)
  rcases em (∃ x y : ↥((S : Set α)ᶜ), x ∈ C ∧ y ∈ C ∧ G.Adj (x : α) (y : α) ∧
      G.Adj s (x : α) ∧ ¬ G.Adj s (y : α)) with ⟨x, y, hx, hy, hxy, hsx, hsy⟩ | hno
  · exact absurd (conjecture199_of_touch_edge G S hs hx hy hxy hsx hsy
      (by rw [hatt s hs])) (by omega)
  push Not at hno
  -- `s` is complete to `C`
  have hcompl : ∀ v : ↥((S : Set α)ᶜ), v ∈ C → G.Adj s (v : α) := by
    intro v hv
    obtain ⟨v0, hv0, hsv0⟩ := htouch C
    have key : ∀ {x y : ↥((S : Set α)ᶜ)} (w : (G.induce ((S : Set α)ᶜ)).Walk x y),
        x ∈ C → G.Adj s (x : α) → G.Adj s (y : α) := by
      intro x y w
      induction w with
      | nil => intro _ h; exact h
      | @cons x m y hxm rest ih =>
          intro hx hsx
          exact ih (C.mem_supp_of_adj_mem_supp hx hxm)
            (hno x m hx (C.mem_supp_of_adj_mem_supp hx hxm) hxm hsx)
    exact key (C.reachable_of_mem_supp hv0 hv).some hv0 hsv0
  -- one neighbour of `s` in every other component
  set T : Finset (SubComp G S) := Finset.univ.erase C with hT
  have hTcard : T.card = vertexConnectivity G := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ,
      Fintype.card_eq_nat_card, hc]
    omega
  have hTne : ∀ D ∈ T, D ≠ C := fun D hD => Finset.ne_of_mem_erase hD
  let f : SubComp G S → ↥((S : Set α)ᶜ) := fun D => Classical.choose (htouch D)
  have hf_mem : ∀ D, f D ∈ D := fun D => (Classical.choose_spec (htouch D)).1
  have hf_adj : ∀ D, G.Adj s (f D : α) := fun D => (Classical.choose_spec (htouch D)).2
  let g : SubComp G S → α := fun D => (f D : α)
  have hg_inj : ∀ D ∈ T, ∀ D' ∈ T, g D = g D' → D = D' := by
    intro D hD D' hD' heq
    have hfeq : f D = f D' := Subtype.ext heq
    exact ConnectedComponent.eq_of_common_vertex (hf_mem D) (hfeq ▸ hf_mem D')
  have himg_card : (T.image g).card = T.card :=
    Finset.card_image_of_injOn (fun D hD D' hD' heq => hg_inj D hD D' hD' heq)
  have ha_not : (a : α) ∉ T.image g := by
    intro h
    obtain ⟨D, hD, hDa⟩ := Finset.mem_image.mp h
    have hfeq : f D = a := Subtype.ext hDa
    exact hTne D hD (ConnectedComponent.eq_of_common_vertex (hfeq ▸ hf_mem D) ha)
  have hb_not : (b : α) ∉ T.image g := by
    intro h
    obtain ⟨D, hD, hDb⟩ := Finset.mem_image.mp h
    have hfeq : f D = b := Subtype.ext hDb
    exact hTne D hD (ConnectedComponent.eq_of_common_vertex (hfeq ▸ hf_mem D) hb)
  have ha_not' : (a : α) ∉ insert (b : α) (T.image g) := by
    rw [Finset.mem_insert]
    push Not
    exact ⟨fun h => hab (Subtype.ext h), ha_not⟩
  have hLcard : (insert (a : α) (insert (b : α) (T.image g))).card =
      vertexConnectivity G + 2 := by
    rw [Finset.card_insert_of_notMem ha_not', Finset.card_insert_of_notMem hb_not,
      himg_card, hTcard]
  have hcenter_not : s ∉ insert (a : α) (insert (b : α) (T.image g)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact (a.2) (h ▸ hs)
    rcases Finset.mem_insert.mp h with h | h
    · exact (b.2) (h ▸ hs)
    · obtain ⟨D, -, hD⟩ := Finset.mem_image.mp h
      have hD' : (f D : α) = s := hD
      exact (f D).2 (hD' ▸ hs)
  have hadj : ∀ y ∈ insert (a : α) (insert (b : α) (T.image g)), G.Adj s y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hcompl a ha
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hcompl b hb
    · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hy
      exact hf_adj D
  have hind : ∀ y ∈ insert (a : α) (insert (b : α) (T.image g)),
      ∀ z ∈ insert (a : α) (insert (b : α) (T.image g)), y ≠ z → ¬ G.Adj y z := by
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd rfl hyz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hnab
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
        exact not_adj_of_mem_ne (hTne D hD).symm ha (hf_mem D)
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact fun h => hnab h.symm
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd rfl hyz
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
        exact not_adj_of_mem_ne (hTne D hD).symm hb (hf_mem D)
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact fun h => not_adj_of_mem_ne (hTne D hD).symm ha (hf_mem D) h.symm
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact fun h => not_adj_of_mem_ne (hTne D hD).symm hb (hf_mem D) h.symm
      · obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hz
        exact not_adj_of_mem_ne (fun h => hyz (by rw [h])) (hf_mem D) (hf_mem D')
  have hstar := star_le_largestInducedTreeSize G
    (insert (a : α) (insert (b : α) (T.image g))) hcenter_not hadj hind
  rw [hLcard] at hstar
  omega

/-- **Target 1**: a tight minimum separator with a non-traceable component gives
`κ(G) + 3 ≤ tree(G)`. -/
theorem conjecture199_of_min_tight_sep_non_traceable
    (G : SimpleGraph α) [Nontrivial α] (hconn : G.Connected) (S : Finset α)
    (hS : S.card = vertexConnectivity G)
    (htight : Fintype.card (SubComp G S) = S.card + 1)
    (C : SubComp G S)
    (hC : ¬ Traceable ((G.induce ((S : Set α)ᶜ)).induce (C.supp))) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  haveI : Nonempty ↥(C.supp) := C.nonempty_supp.to_subtype
  obtain ⟨a, b, hab, hnab⟩ := exists_nonadj_of_not_traceable hC
  exact conjecture199_of_min_tight_sep_nonadj G hconn S hS htight C a.2 b.2
    (fun h => hab (Subtype.ext h)) hnab

end ProofGen.Conjecture199
