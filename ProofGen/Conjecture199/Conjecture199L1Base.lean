import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric

open SimpleGraph

namespace ProofGen.Conjecture199.L1

section Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- No vertex has three pairwise non-adjacent neighbours. -/
def ClawFree (G : SimpleGraph α) : Prop :=
  ∀ v ⦃a b c⦄, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Local completion at `x`: make `N(x)` a clique. -/
def localCompletion (G : SimpleGraph α) (x : α) : SimpleGraph α where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ G.Adj x u ∧ G.Adj x v)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨huv, hxu, hxv⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨huv.symm, hxv, hxu⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with h | ⟨huv, _, _⟩
    · exact G.loopless.irrefl u h
    · exact huv rfl⟩

/-- `x` is eligible: `N(x)` is connected and not a clique. -/
def Eligible (G : SimpleGraph α) (x : α) : Prop :=
  (G.induce (G.neighborSet x)).Connected ∧
    ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ ¬ G.Adj u v

lemma le_localCompletion (G : SimpleGraph α) (x : α) : G ≤ localCompletion G x :=
  fun _ _ h => Or.inl h

lemma adj_localCompletion {G : SimpleGraph α} {x u v : α} (h : u ≠ v) :
    (localCompletion G x).Adj u v ↔ G.Adj u v ∨ (G.Adj x u ∧ G.Adj x v) := by
  constructor
  · rintro (h' | ⟨-, hxu, hxv⟩)
    · exact Or.inl h'
    · exact Or.inr ⟨hxu, hxv⟩
  · rintro (h' | ⟨hxu, hxv⟩)
    · exact Or.inl h'
    · exact Or.inr ⟨h, hxu, hxv⟩

end Basic

/-! ## Consecutive adjacency in a list -/

section ListAdj

variable {β : Type*} {R S : β → β → Prop}

/-- `ListAdj R l` means consecutive elements of `l` are related by `R`. -/
def ListAdj (R : β → β → Prop) : List β → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ ListAdj R (b :: l)

lemma listAdj_mono (h : ∀ a b, R a b → S a b) :
    ∀ {l : List β}, ListAdj R l → ListAdj S l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hh => ⟨h _ _ hh.1, listAdj_mono h hh.2⟩

lemma listAdj_tail :
    ∀ {l : List β}, ListAdj R l → ListAdj R l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

lemma listAdj_of_append_left :
    ∀ {l l' : List β}, ListAdj R (l ++ l') → ListAdj R l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => ⟨h.1, listAdj_of_append_left h.2⟩

lemma listAdj_of_append_right :
    ∀ {l l' : List β}, ListAdj R (l ++ l') → ListAdj R l'
  | [], _, h => h
  | [_], l', h => by
      cases l' with
      | nil => trivial
      | cons _ _ => exact h.2
  | a :: b :: t, l', h => by
      have h' : ListAdj R ((b :: t) ++ l') := by simpa using h.2
      exact listAdj_of_append_right h'

lemma listAdj_take {l : List β} (h : ListAdj R l) (n : ℕ) : ListAdj R (l.take n) :=
  listAdj_of_append_left (l' := l.drop n) (by rwa [List.take_append_drop])

lemma listAdj_drop {l : List β} (h : ListAdj R l) (n : ℕ) : ListAdj R (l.drop n) :=
  listAdj_of_append_right (l := l.take n) (by rwa [List.take_append_drop])

end ListAdj

/-! ## Cycles -/

section Cycle

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- A nonempty list whose consecutive pairs are adjacent gives a walk from its head to
its last vertex with support exactly the list. -/
lemma exists_walk_of_listAdj :
    ∀ {l : List α} (h : l ≠ []), ListAdj G.Adj l →
      ∃ p : G.Walk (l.head h) (l.getLast h), p.support = l
  | [], h, _ => absurd rfl h
  | [a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hh => by
      have hrest : b :: rest ≠ [] := List.cons_ne_nil _ _
      obtain ⟨p, hp⟩ := exists_walk_of_listAdj hrest hh.2
      exact ⟨Walk.cons hh.1 p, by
        show a :: p.support = a :: b :: rest
        rw [hp]⟩

lemma Walk.support_listAdj {u v : α} (p : G.Walk u v) : ListAdj G.Adj p.support := by
  induction p with
  | nil => trivial
  | cons h q ih =>
      rw [Walk.support_cons]
      cases q with
      | nil => exact ⟨h, trivial⟩
      | cons h' q' => exact ⟨h, ih⟩

/-- `l` is a cyclic list in `G`: consecutive vertices are adjacent, cyclically. -/
structure CycAdj (G : SimpleGraph α) (l : List α) : Prop where
  consec : ListAdj G.Adj l
  close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)

/-- A Hamiltonian cycle presented as a cyclic list. -/
structure IsHamCycle (G : SimpleGraph α) (l : List α) : Prop where
  nodup : l.Nodup
  toFinset_eq : l.toFinset = Finset.univ
  cyc : CycAdj G l

theorem IsHamCycle.length_eq (h : IsHamCycle G l) : l.length = Fintype.card α := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.toFinset_eq, Finset.card_univ]

theorem IsHamCycle.isHamiltonian (h : IsHamCycle G l) (hcard : 3 ≤ Fintype.card α) :
    G.IsHamiltonian := by
  have hne : l ≠ [] := by
    rintro rfl
    have hcard0 : Fintype.card α = 0 := by
      rw [← Finset.card_univ, ← h.toFinset_eq]
      simp
    omega
  obtain ⟨p, hp⟩ := exists_walk_of_listAdj hne h.cyc.consec
  have hpath : p.IsPath := by
    rw [Walk.isPath_def, hp]
    exact h.nodup
  have hmem : ∀ v, v ∈ p.support := by
    intro v
    rw [hp, ← List.mem_toFinset, h.toFinset_eq]
    exact Finset.mem_univ v
  have hlen : p.length ≠ 1 := by
    have h1 := p.length_support
    rw [hp] at h1
    have h2 := h.length_eq
    intro h3
    rw [h3] at h1
    omega
  exact Walk.IsHamiltonian.isHamiltonian_of_adj (hpath.isHamiltonian_of_mem hmem)
    (h.cyc.close hne).symm hlen

end Cycle

end ProofGen.Conjecture199.L1
