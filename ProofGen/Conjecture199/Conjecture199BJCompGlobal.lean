import ProofGen.Conjecture199.Conjecture199
import ProofGen.Conjecture199.Conjecture199GapEx1Tight

/-!
# WOWII Conjecture 199 — Bigalke–Jung global hypotheses (Module #50)

Two global hypotheses from Bigalke–Jung (1979) Satz 3, in the form used in
Lemmas 8, 9, 11, 12, 13 and the final argument:

* `NotInK G`: `G ∉ K`, i.e. every nonempty vertex set `T` leaves at most
  `|T|` connected components in `G - T` (1-toughness in the paper's sense).
* `SepGe G r`: every set of fewer than `r` vertices leaves `G - S` connected
  (the "no small separator" half of `z(G) ≥ r`).

The bridge `sepGe_of_vertexConnectivity` derives `SepGe G r` from the
Mathlib-style `vertexConnectivity G = r` defined in `Conjecture199.lean`.

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompGlobal

open SimpleGraph ProofGen.Conjecture199

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`G ∉ K`** (Bigalke–Jung's class `K`): for every nonempty vertex set `T`,
the graph `G - T` has at most `|T|` connected components.  (Equivalently,
`G` has no nonempty `T` with `G - T` having at least `|T| + 1` components.) -/
def NotInK (G : SimpleGraph V) : Prop :=
  ∀ T : Finset V, T.Nonempty →
    Nat.card (G.induce ((T : Set V)ᶜ)).ConnectedComponent ≤ T.card

/-- **`SepGe G r`**: every set of fewer than `r` vertices leaves `G - S`
connected.  This is the half of `z(G) ≥ r` used throughout the Bigalke–Jung
chain. -/
def SepGe (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ S : Finset V, S.card < r → (G.induce ((S : Set V)ᶜ)).Connected

/-- From `G.Connected` and `vertexConnectivity G = r`, every set of fewer than
`r` vertices leaves `G - S` connected. -/
lemma sepGe_of_vertexConnectivity {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r) :
    SepGe G r := by
  classical
  intro S hS
  by_contra hnot
  let A : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧
    (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have hmem : S.card ∈ A := ⟨S, rfl, Or.inl hnot⟩
  have hle : sInf A ≤ S.card := Nat.sInf_le hmem
  have hκ' : vertexConnectivity G = sInf A := by
    simp only [vertexConnectivity, ite_eq_left hG]
    rfl
  omega

/-- Contrapositive form: if a separator `S` of size `< r` disconnects `G`,
then `G` is not `r`-connected. -/
lemma not_connected_compl_of_card_lt {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r) {S : Finset V}
    (hS : S.card < r) :
    (G.induce ((S : Set V)ᶜ)).Connected :=
  sepGe_of_vertexConnectivity hG hκ S hS


/-- Any walk in `G` all of whose vertices avoid `S` and that starts in `A` and
ends in `B`, with `A`, `B` disjoint and no edge between them, is impossible. -/
lemma exists_cross_of_walk {G : SimpleGraph V} {S A B : Finset V}
    (hdisj : ∀ x ∈ A, x ∉ B)
    (hcover : ∀ x, x ∉ S → x ∈ A ∨ x ∈ B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    ∀ {a b : V} (w : G.Walk a b),
    (∀ z ∈ w.support, z ∉ S) → a ∈ A → b ∈ B → False
  | a, _, Walk.nil, _, ha, hb => hdisj a ha hb
  | x, _, Walk.cons hadj rest, hnotS, ha, hb => by
      have hx : x ∉ S := hnotS x (by rw [Walk.support_cons]; exact List.mem_cons_self ..)
      have hy : _ ∉ S :=
        hnotS _ (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x rest.start_mem_support)
      have hrest : ∀ t ∈ rest.support, t ∉ S := by
        intro t ht
        apply hnotS t
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem x ht
      rcases hcover _ hy with hyA | hyB
      · exact exists_cross_of_walk hdisj hcover hno rest hrest hyA hb
      · exact hno x ha _ hyB hadj

/-- A partition of `G - S` into two nonempty vertex sets `A`, `B` with no edge
between them disconnects `G - S`. -/
lemma not_connected_compl_of_split {G : SimpleGraph V} {S A B : Finset V}
    (hdisj : ∀ x ∈ A, x ∉ B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA_notS : ∀ x ∈ A, x ∉ S) (hB_notS : ∀ x ∈ B, x ∉ S)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hcover : ∀ x, x ∉ S → x ∈ A ∨ x ∈ B) :
    ¬ (G.induce ((S : Set V)ᶜ)).Connected := by
  intro hconn
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨b, hbB⟩ := hBne
  have haS : a ∈ ((S : Set V)ᶜ) := by simpa using hA_notS a haA
  have hbS : b ∈ ((S : Set V)ᶜ) := by simpa using hB_notS b hbB
  let u : ↥((S : Set V)ᶜ) := ⟨a, haS⟩
  let v : ↥((S : Set V)ᶜ) := ⟨b, hbS⟩
  obtain ⟨w⟩ := hconn.preconnected u v
  let f : G.induce ((S : Set V)ᶜ) →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  have hnotS : ∀ z ∈ (w.map f).support, z ∉ S := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact q.2
  exact exists_cross_of_walk hdisj hcover hno (w.map f) hnotS haA hbB

/-- **Separator contradiction:** if `G` is `r`-connected (`z(G) = r`) and a
nonempty set `A` is separated from the rest of `G - S` by a set `S` of size
`< r`, then `False`.  This is the paper's repeated "this would contradict
`z(G) = r`" step. -/
lemma false_of_separator_lt {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r) {S A : Finset V}
    (hS : S.card < r) (hAne : A.Nonempty)
    (hBne : ((Finset.univ \ S) \ A).Nonempty)
    (hA_notS : ∀ x ∈ A, x ∉ S)
    (hno : ∀ x ∈ A, ∀ y, y ∉ S → y ∉ A → ¬ G.Adj x y) : False := by
  have hconn := sepGe_of_vertexConnectivity hG hκ S hS
  let B : Finset V := (Finset.univ \ S) \ A
  have hdisj : ∀ x ∈ A, x ∉ B := by
    intro x hx hxB
    exact (Finset.mem_sdiff.mp hxB).2 hx
  have hB_notS : ∀ x ∈ B, x ∉ S := by
    intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
  have hnoB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy
    exact hno x hx y (hB_notS y hy) (Finset.mem_sdiff.mp hy).2
  have hcover : ∀ x, x ∉ S → x ∈ A ∨ x ∈ B := by
    intro x hxS
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩, hxA⟩)
  exact not_connected_compl_of_split hdisj hAne hBne hA_notS hB_notS hnoB hcover hconn

/-- Any two vertices outside a separator `S` of size `< r` are joined by a walk
entirely avoiding `S`.  This is the usable path form of `z(G) = r` in the
Bigalke–Jung separator arguments. -/
lemma exists_walk_avoiding_of_card_lt {G : SimpleGraph V} {r : ℕ}
    (hG : G.Connected) (hκ : vertexConnectivity G = r) {S : Finset V} (hS : S.card < r)
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ w : G.Walk a b, ∀ z ∈ w.support, z ∉ S := by
  have hconn := sepGe_of_vertexConnectivity hG hκ S hS
  have haS : a ∈ ((S : Set V)ᶜ) := by simpa using ha
  have hbS : b ∈ ((S : Set V)ᶜ) := by simpa using hb
  let u : ↥((S : Set V)ᶜ) := ⟨a, haS⟩
  let v : ↥((S : Set V)ᶜ) := ⟨b, hbS⟩
  obtain ⟨w⟩ := hconn.preconnected u v
  let f : G.induce ((S : Set V)ᶜ) →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  refine ⟨w.map f, ?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  exact q.2

/-- **Isolated-set counting under `G ∉ K`:** if every neighbour of `A` lies in
a nonempty set `T`, then `|A| ≤ |T|` (because `A` injects into the components
of `G - T`).  This is the paper's separation-counting step. -/
lemma card_le_of_neighbours_subset {G : SimpleGraph V} (hG : NotInK G) {T A : Finset V}
    (hT : T.Nonempty) (hdisj : Disjoint A T)
    (hiso : ∀ a ∈ A, ∀ u, G.Adj a u → u ∈ T) : A.card ≤ T.card := by
  have h1 : A.card ≤ Nat.card (G.induce ((T : Set V)ᶜ)).ConnectedComponent :=
    GapEx1Tight.card_components_ge hdisj hiso
  have h2 := hG T hT
  omega

end ProofGen.Conjecture199.BJCompGlobal