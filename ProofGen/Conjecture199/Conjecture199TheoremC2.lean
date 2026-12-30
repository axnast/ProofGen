module

public import ProofGen.Conjecture199.Conjecture199WallReductions

/-!
# Theorem C2 of the W13 R2 lemmas report

If `B` is a 2-connected `P5`-free graph, `z` a vertex of `B`, and `B - z` has exactly two
blocks `K1, K2` meeting in the cut vertex `c`, put

* `Ni = N_B(z) ∩ (Ki - c)` (the neighbours of `z` in the block `Ki` away from `c`),
* `Ei = { e ∈ Ki - c : Ki has a Hamiltonian path with ends c and e }`.

Theorem C2 says that if `E1, E2` are non-empty then `(E1 ∩ N1) ∪ (E2 ∩ N2)` is non-empty.

The block decomposition is passed as explicit hypotheses: they are exactly the facts about
the block structure that the proof uses (`B = K1 ∪ K2 ∪ {z}`, `K1 ∩ K2 = {c}`, no edges
between `K1 - c` and `K2 - c`, `Ki - c` connected and non-empty), together with
`B` 2-connected and `P5`-free.  The proof only uses `Ei ⊆ Ki - c` and `Ei` non-empty (never
the Hamiltonian-path property), exactly as in the report.

The `P5`-freeness predicate is named `NoInducedP5` here (rather than `P5Free`) because
`Conjecture199Domination.lean` already declares a `P5Free` in the same namespace.

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false
set_option linter.style.haveILetI false

@[expose] public section

open SimpleGraph
open ProofGen.Conjecture199
open ProofGen.Conjecture199.Toughness

namespace ProofGen.Conjecture199

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- `a b c d e` induces a path `P5` in `G` (in this order). -/
def IsInducedP5 (G : SimpleGraph β) (a b c d e : β) : Prop :=
  Function.Injective ![a, b, c, d, e] ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
    ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e

/-- `G` has no induced `P5`. -/
def NoInducedP5 (G : SimpleGraph β) : Prop :=
  ∀ a b c d e : β, ¬ IsInducedP5 G a b c d e

/-- In a connected graph, a non-empty vertex set closed under taking neighbours is
everything (predicate form, convenient for subtypes). -/
theorem forall_of_connected_of_closed {γ : Type*} {H : SimpleGraph γ} (hH : H.Connected)
    {P : γ → Prop} (hne : ∃ x, P x) (hclosed : ∀ x, P x → ∀ y, H.Adj x y → P y) :
    ∀ x, P x := by
  obtain ⟨s, hs⟩ := hne
  intro x
  have key : ∀ {a b : γ}, H.Walk a b → P a → P b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a m b ham rest ih => exact fun ha => ih (hclosed a ha m ham)
  exact key (hH.preconnected s x).some hs

/-- **Theorem C2** (W13 R2 report, Section 3).  In a 2-connected `P5`-free graph `B`,
if `B - z` is the union of two blocks `K1, K2` glued at `c`, and `Ei` is a non-empty set
of vertices of `Ki - c` (in the application: the vertices completing a Hamiltonian path of
`Ki` from `c`), then `(E1 ∩ N1) ∪ (E2 ∩ N2) ≠ ∅` where `Ni = N(z) ∩ (Ki - c)`. -/
theorem theorem_C2
    (B : SimpleGraph β) (z c : β) (K1 K2 : Finset β)
    (hBconn : B.Connected) (hBκ : 2 ≤ vertexConnectivity B)
    (hP5 : NoInducedP5 B)
    (hzK1 : z ∉ K1) (hzK2 : z ∉ K2)
    (hc1 : c ∈ K1) (hc2 : c ∈ K2)
    (hinter : ∀ x, x ∈ K1 → x ∈ K2 → x = c)
    (hcover : ∀ x, x ∈ K1 ∨ x ∈ K2 ∨ x = z)
    (hnoedge : ∀ x ∈ K1, x ≠ c → ∀ y ∈ K2, y ≠ c → ¬ B.Adj x y)
    (hK1c : (B.induce (((K1.erase c : Finset β)) : Set β)).Connected)
    (hK2c : (B.induce (((K2.erase c : Finset β)) : Set β)).Connected)
    (hK1ne : (K1.erase c).Nonempty) (hK2ne : (K2.erase c).Nonempty)
    (N1 N2 E1 E2 : Finset β)
    (hN1 : ∀ x, x ∈ N1 ↔ x ∈ K1.erase c ∧ B.Adj z x)
    (hN2 : ∀ x, x ∈ N2 ↔ x ∈ K2.erase c ∧ B.Adj z x)
    (hE1sub : E1 ⊆ K1.erase c) (hE2sub : E2 ⊆ K2.erase c)
    (hE1ne : E1.Nonempty) (hE2ne : E2.Nonempty) :
    ((E1 ∩ N1) ∪ (E2 ∩ N2)).Nonempty := by
  classical
  have hzc : z ≠ c := fun h => hzK1 (h.symm ▸ hc1)
  -- `B - c` is connected (2-connectivity)
  have hBc : (B.induce ({c}ᶜ : Set β)).Connected :=
    ProofGen.Conjecture199.Toughness.connected_induce_compl_singleton B hBconn hBκ c
  -- **Step 1**: `N1` and `N2` are non-empty.
  have hN1ne : N1.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hclosed : ∀ x : ↥({c}ᶜ : Set β), (x : β) ∈ K1.erase c →
        ∀ y : ↥({c}ᶜ : Set β), (B.induce ({c}ᶜ : Set β)).Adj x y → (y : β) ∈ K1.erase c := by
      intro x hx y hxy
      have hxy' : B.Adj (x : β) (y : β) := hxy
      have hxK : (x : β) ∈ K1.erase c := hx
      have hxK1 : (x : β) ∈ K1 := (Finset.mem_erase.mp hxK).2
      have hxc : (x : β) ≠ c := (Finset.mem_erase.mp hxK).1
      have hyc : (y : β) ≠ c := y.2
      rcases hcover (y : β) with hy | hy | hy
      · exact Finset.mem_erase.mpr ⟨hyc, hy⟩
      · exact absurd hxy' (hnoedge (x : β) hxK1 hxc (y : β) hy hyc)
      · exfalso
        have hxN : (x : β) ∈ N1 := by
          rw [hN1]
          exact ⟨hxK, hy ▸ hxy'.symm⟩
        rw [h] at hxN
        exact Finset.notMem_empty _ hxN
    obtain ⟨x0, hx0⟩ := hK1ne
    have hall := forall_of_connected_of_closed hBc
      (P := fun x : ↥({c}ᶜ : Set β) => (x : β) ∈ K1.erase c)
      ⟨⟨x0, (Finset.mem_erase.mp hx0).1⟩, hx0⟩ hclosed
    have hzmem : ((⟨z, hzc⟩ : ↥({c}ᶜ : Set β)) : β) ∈ K1.erase c := hall ⟨z, hzc⟩
    exact hzK1 (Finset.mem_erase.mp hzmem).2
  have hN2ne : N2.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hclosed : ∀ x : ↥({c}ᶜ : Set β), (x : β) ∈ K2.erase c →
        ∀ y : ↥({c}ᶜ : Set β), (B.induce ({c}ᶜ : Set β)).Adj x y → (y : β) ∈ K2.erase c := by
      intro x hx y hxy
      have hxy' : B.Adj (x : β) (y : β) := hxy
      have hxK : (x : β) ∈ K2.erase c := hx
      have hxK2 : (x : β) ∈ K2 := (Finset.mem_erase.mp hxK).2
      have hxc : (x : β) ≠ c := (Finset.mem_erase.mp hxK).1
      have hyc : (y : β) ≠ c := y.2
      rcases hcover (y : β) with hy | hy | hy
      · exact absurd hxy'.symm (hnoedge (y : β) hy hyc (x : β) hxK2 hxc)
      · exact Finset.mem_erase.mpr ⟨hyc, hy⟩
      · exfalso
        have hxN : (x : β) ∈ N2 := by
          rw [hN2]
          exact ⟨hxK, hy ▸ hxy'.symm⟩
        rw [h] at hxN
        exact Finset.notMem_empty _ hxN
    obtain ⟨x0, hx0⟩ := hK2ne
    have hall := forall_of_connected_of_closed hBc
      (P := fun x : ↥({c}ᶜ : Set β) => (x : β) ∈ K2.erase c)
      ⟨⟨x0, (Finset.mem_erase.mp hx0).1⟩, hx0⟩ hclosed
    have hzmem : ((⟨z, hzc⟩ : ↥({c}ᶜ : Set β)) : β) ∈ K2.erase c := hall ⟨z, hzc⟩
    exact hzK2 (Finset.mem_erase.mp hzmem).2
  -- **Step 2**: a neighbour of `n1` outside `N1` and one of `n2` outside `N2` give a `P5`.
  have step2 : ∀ {n1 a n2 b : β}, n1 ∈ N1 → a ∈ K1.erase c → B.Adj n1 a → a ∉ N1 →
      n2 ∈ N2 → b ∈ K2.erase c → B.Adj n2 b → b ∉ N2 → False := by
    intro n1 a n2 b hn1 ha han1 haN hn2 hb hbn2 hbN
    have hn1K : n1 ∈ K1.erase c := ((hN1 n1).mp hn1).1
    have hn1z : B.Adj z n1 := ((hN1 n1).mp hn1).2
    have hn2K : n2 ∈ K2.erase c := ((hN2 n2).mp hn2).1
    have hn2z : B.Adj z n2 := ((hN2 n2).mp hn2).2
    have haK : a ∈ K1 := (Finset.mem_erase.mp ha).2
    have haC : a ≠ c := (Finset.mem_erase.mp ha).1
    have hbK : b ∈ K2 := (Finset.mem_erase.mp hb).2
    have hbC : b ≠ c := (Finset.mem_erase.mp hb).1
    have hn1C : n1 ≠ c := (Finset.mem_erase.mp hn1K).1
    have hn2C : n2 ≠ c := (Finset.mem_erase.mp hn2K).1
    have hn1K1 : n1 ∈ K1 := (Finset.mem_erase.mp hn1K).2
    have hn2K2 : n2 ∈ K2 := (Finset.mem_erase.mp hn2K).2
    have hzinj : Function.Injective ![a, n1, z, n2, b] := by
      apply injective_five
      · intro h; exact haN (h.symm ▸ hn1)
      · intro h; exact hzK1 (Finset.mem_erase.mp (h ▸ ha)).2
      · intro h; exact haC (hinter a haK (h.symm ▸ hn2K2))
      · intro h; exact haC (hinter a haK (h.symm ▸ hbK))
      · intro h; exact hzK1 (Finset.mem_erase.mp (h ▸ hn1K)).2
      · intro h; exact hn1C (hinter n1 hn1K1 (h.symm ▸ hn2K2))
      · intro h; exact hn1C (hinter n1 hn1K1 (h.symm ▸ hbK))
      · intro h; exact hzK2 (Finset.mem_erase.mp (h.symm ▸ hn2K)).2
      · intro h; exact hzK2 (Finset.mem_erase.mp (h.symm ▸ hb)).2
      · intro h; exact hbN (h ▸ hn2)
    refine hP5 a n1 z n2 b ⟨hzinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact han1.symm
    · exact hn1z.symm
    · exact hn2z
    · exact hbn2
    · intro h; exact haN ((hN1 a).mpr ⟨ha, h.symm⟩)
    · exact hnoedge a haK haC n2 hn2K2 hn2C
    · exact hnoedge a haK haC b hbK hbC
    · exact hnoedge n1 hn1K1 hn1C n2 hn2K2 hn2C
    · exact hnoedge n1 hn1K1 hn1C b hbK hbC
    · intro h; exact hbN ((hN2 b).mpr ⟨hb, h⟩)
  -- **Step 3**: closure.
  by_cases hcl : ∀ n1 ∈ N1, ∀ y ∈ K1.erase c, B.Adj n1 y → y ∈ N1
  · -- `N1 = K1 - c`.
    have hN1all : ∀ y ∈ K1.erase c, y ∈ N1 := by
      have hall := forall_of_connected_of_closed hK1c
        (P := fun x : ↥((K1.erase c : Finset β) : Set β) => (x : β) ∈ N1)
        (by obtain ⟨x0, hx0⟩ := hN1ne
            exact ⟨⟨x0, ((hN1 x0).mp hx0).1⟩, hx0⟩)
        (fun x hx y hxy => hcl x hx y y.2 hxy)
      intro y hy
      exact hall ⟨y, hy⟩
    obtain ⟨e, he⟩ := hE1ne
    exact ⟨e, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, hN1all e (hE1sub he)⟩)⟩
  · push Not at hcl
    obtain ⟨n1, hn1, a, ha, hna, haN⟩ := hcl
    -- every `n2 ∈ N2` has all its `K2 - c` neighbours in `N2`
    have hcl2 : ∀ n2 ∈ N2, ∀ y ∈ K2.erase c, B.Adj n2 y → y ∈ N2 := by
      intro n2 hn2 y hy hny
      by_contra hyN
      exact step2 hn1 ha hna haN hn2 hy hny hyN
    have hN2all : ∀ y ∈ K2.erase c, y ∈ N2 := by
      have hall := forall_of_connected_of_closed hK2c
        (P := fun x : ↥((K2.erase c : Finset β) : Set β) => (x : β) ∈ N2)
        (by obtain ⟨x0, hx0⟩ := hN2ne
            exact ⟨⟨x0, ((hN2 x0).mp hx0).1⟩, hx0⟩)
        (fun x hx y hxy => hcl2 x hx y y.2 hxy)
      intro y hy
      exact hall ⟨y, hy⟩
    obtain ⟨e, he⟩ := hE2ne
    exact ⟨e, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, hN2all e (hE2sub he)⟩)⟩

end ProofGen.Conjecture199
