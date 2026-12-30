import ProofGen.Conjecture199.Conjecture199BJCompGlobal

/-!
# WOWII Conjecture 199 - closed-set separator criterion (Module #63)

A reusable form of the paper's repeated separator argument:

If `S` has fewer than `r` vertices, `A` is a nonempty set of vertices outside
`S` which is closed under edges whose other endpoint is outside `S`, and some
vertex outside `S` does not lie in `A`, then `G - S` is disconnected; hence
`z(G) < r`.

Equivalently (contrapositive), when `z(G) ≥ r` and `|S| < r`, every nonempty
set `A ⊆ V \ S` closed under `G`-edges avoiding `S` equals `V \ S`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.haveILetI false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompSep

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJCompGlobal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Closed-set separator criterion.**  If `G` is `r`-connected (`z(G) = r`),
`S` has fewer than `r` vertices, and `A` is a nonempty set avoiding `S`, closed
under edges whose other endpoint avoids `S`, and missing some vertex of `G - S`,
then `False`. -/
theorem false_of_closed_set_of_sep_lt {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    {S : Finset V} (hS : S.card < r) {A : Set V}
    (hAne : A.Nonempty)
    (hAnotS : ∀ x ∈ A, x ∉ S)
    (hB : ∃ b : V, b ∉ S ∧ b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∉ S → y ∈ A) : False := by
  classical
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨b, hbS, hbA⟩ := hB
  have haS : a ∉ S := hAnotS a haA
  obtain ⟨w, hw⟩ := exists_walk_avoiding_of_card_lt hG hκ hS haS hbS
  have hreach : ∀ {x y : V} (q : G.Walk x y), x ∈ A →
      (∀ z ∈ q.support, z ∉ S) → y ∈ A := by
    intro x y q
    induction q with
    | nil =>
      intro hx _
      exact hx
    | cons hadj rest ih =>
      rename_i u v w
      intro hx hqS
      have hvS : v ∉ S := fun hvS =>
        hqS v (by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ rest.start_mem_support) hvS
      refine ih (hclosed _ hx v hadj hvS) ?_
      intro z hz
      exact hqS z (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hz)
  exact hbA (hreach w haA hw)

/-- Finset-version wrapper of `false_of_closed_set_of_sep_lt`. -/
theorem false_of_closed_finset_of_sep_lt {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r)
    {S A : Finset V} (hS : S.card < r)
    (hAne : A.Nonempty)
    (hAdisj : Disjoint A S)
    (hB : ∃ b : V, b ∉ S ∧ b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∉ S → y ∈ A) : False := by
  refine false_of_closed_set_of_sep_lt hG hκ hS (A := (A : Set V)) ?_ ?_ hB ?_
  · exact hAne
  · intro x hx hxS
    exact Finset.disjoint_left.mp hAdisj hx hxS
  · intro x hx y hadj hyS
    exact hclosed x hx y hadj hyS

/-- Equivalently: if `A` is nonempty, avoids `S`, misses some vertex of `G - S`,
and is closed under edges avoiding `S`, then `z(G) < r` in the form `¬ SepGe G r`. -/
theorem not_sepGe_of_closed_set {G : SimpleGraph V} {r : ℕ}
    {S : Finset V} (hS : S.card < r) {A : Set V}
    (hAne : A.Nonempty)
    (hAnotS : ∀ x ∈ A, x ∉ S)
    (hB : ∃ b : V, b ∉ S ∧ b ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∉ S → y ∈ A) :
    ¬ SepGe G r := by
  intro hsep
  let Sc : Set V := (S : Set V)
  let Sc' : Set V := Scᶜ
  have hconn : (G.induce Sc').Connected := by
    simpa [Sc', Sc] using hsep S hS
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨b, hbS, hbA⟩ := hB
  have haS : a ∉ S := hAnotS a haA
  have haS' : a ∈ Sc' := by simp [Sc', Sc, haS]
  have hbS' : b ∈ Sc' := by simp [Sc', Sc, hbS]
  let u : Sc' := ⟨a, haS'⟩
  let v : Sc' := ⟨b, hbS'⟩
  obtain ⟨q⟩ := hconn.preconnected u v
  let f : G.induce Sc' →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  have hqS : ∀ z ∈ (q.map f).support, z ∉ S := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
    exact t.2
  have hreach : ∀ {x y : V} (p : G.Walk x y), x ∈ A →
      (∀ z ∈ p.support, z ∉ S) → y ∈ A := by
    intro x y p
    induction p with
    | nil =>
      intro hx _
      exact hx
    | cons hadj rest ih =>
      rename_i u v w
      intro hx hpS
      have hvS : v ∉ S := fun hvS =>
        hpS v (by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ rest.start_mem_support) hvS
      refine ih (hclosed _ hx v hadj hvS) ?_
      intro z hz
      exact hpS z (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hz)
  exact hbA (hreach (q.map f) haA hqS)

end ProofGen.Conjecture199.BJCompSep
