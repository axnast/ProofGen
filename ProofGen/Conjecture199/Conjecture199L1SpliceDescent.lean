import ProofGen.Conjecture199.Conjecture199L1SpliceAssembly
import ProofGen.Conjecture199.Conjecture199L1Traceable

open SimpleGraph

namespace ProofGen.Conjecture199.L1

/-!
# Connecting the splice assembly to the descent and the L1 statement

`splice_assembly` produces a Hamiltonian cycle of the local completion with at most
`k - 2` non-`G` edges.  This file turns that into

* `IsHamiltonian`/`Traceable` of the local completion (the L1 side), and
* a count of the actual `Blue` edges of the re-spliced cycle (the descent side).
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

section Decidable

variable {G : SimpleGraph α} {x : α} [DecidableRel G.Adj]

/-- Decidability of the adjacency of the local completion. -/
instance instDecidableRelLocalCompletion : DecidableRel (localCompletion G x).Adj :=
  fun u v =>
    if h : u = v then
      isFalse (by subst h; exact (localCompletion G x).loopless.irrefl u)
    else
      decidable_of_iff (G.Adj u v ∨ (G.Adj x u ∧ G.Adj x v))
        (adj_localCompletion (G := G) (x := x) h).symm

/-- Decidability of `Blue`. -/
instance instDecidableBlue : DecidableRel (Blue G x) :=
  fun u v => inferInstanceAs (Decidable ((localCompletion G x).Adj u v ∧ ¬ G.Adj u v))

end Decidable

/-- The re-spliced cycle spans all vertices, so the local completion at `x` is
Hamiltonian. -/
theorem hamiltonian_of_splice_assembly {G : SimpleGraph α} {x : α} [DecidableRel G.Adj]
    {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd} {Ds : List (Block α)}
    (hcard : 3 ≤ Fintype.card α)
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hx : x ∉ Block.flatten Bs)
    (hspan : (x :: Block.flatten Bs).toFinset = Finset.univ)
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last)
    (hjoin : G.Adj (B.pick eB) (C.pick eC)) :
    (localCompletion G x).IsHamiltonian :=
  (splice_assembly hperm hnd hx hspan hseg hends hjoin).1.isHamiltonian hcard

/-- Hence the local completion at `x` is traceable: this is the (L1) conclusion for the
completion. -/
theorem traceable_of_splice_assembly {G : SimpleGraph α} {x : α} [DecidableRel G.Adj]
    [Nontrivial α]
    {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd} {Ds : List (Block α)}
    (hcard : 3 ≤ Fintype.card α)
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hx : x ∉ Block.flatten Bs)
    (hspan : (x :: Block.flatten Bs).toFinset = Finset.univ)
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last)
    (hjoin : G.Adj (B.pick eB) (C.pick eC)) :
    Traceable (localCompletion G x) :=
  traceable_of_hamiltonian
    (hamiltonian_of_splice_assembly hcard hperm hnd hx hspan hseg hends hjoin)

/-- Consecutive pairs of a `ListAdj` list are related (no decidability needed). -/
lemma listAdj_forall_mem_consPairs {R : α → α → Prop} {L : List α} (h : ListAdj R L) :
    ∀ p ∈ consPairs L, R p.1 p.2 := by
  induction L with
  | nil => intro p hp; exact absurd hp (by simp [consPairs])
  | cons a t ih =>
    cases t with
    | nil => intro p hp; exact absurd hp (by simp [consPairs])
    | cons b t =>
      intro p hp
      rw [consPairs] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1
      · exact ih h.2 p hp'

/-- Every cyclic pair of a `CycAdj` list is an edge. -/
lemma CycAdj.forall_mem_cycPairs {G : SimpleGraph α} {l : List α} (h : CycAdj G l) :
    ∀ p ∈ cycPairs l, G.Adj p.1 p.2 := by
  cases l with
  | nil => intro p hp; exact absurd hp (by simp [cycPairs])
  | cons a t =>
    intro p hp
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    have hclose : G.Adj ((a :: t).getLast hne) a := h.close hne
    have hconsec : ListAdj G.Adj (a :: t) := h.consec
    rw [show cycPairs (a :: t) =
        consPairs (a :: t) ++ [((a :: t).getLast hne, a)] from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact listAdj_forall_mem_consPairs hconsec p hp
    · rw [List.mem_singleton] at hp
      rw [hp]
      exact hclose

/-- Along the re-spliced cycle, `Blue` edges are exactly the consecutive pairs that are
not edges of `G`. -/
lemma countP_blue_cycPairs_eq {G : SimpleGraph α} {x : α} [DecidableRel G.Adj]
    {L : List α} (h : CycAdj (localCompletion G x) L) :
    (cycPairs L).countP (fun (p : α × α) => decide (Blue G x p.1 p.2)) =
      countNotP G.Adj L := by
  rw [countNotP_eq]
  apply List.countP_congr
  intro p hp
  have hc : (localCompletion G x).Adj p.1 p.2 := h.forall_mem_cycPairs p hp
  simp only [Blue, badPair]
  by_cases hg : G.Adj p.1 p.2 <;> simp [hc, hg]

/-- **Blue count of the splice.** The re-spliced Hamiltonian cycle has at most
`|Bs| - 2` blue edges, i.e. at most `k - 2` for a decomposition into `k` segments. -/
theorem blue_count_spliceList {G : SimpleGraph α} {x : α} [DecidableRel G.Adj]
    {Bs : List (Block α)} {B C : Block α} {eB eC : SegEnd} {Ds : List (Block α)}
    (hperm : Bs.Perm (B :: C :: Ds))
    (hnd : (Block.flatten Bs).Nodup)
    (hx : x ∉ Block.flatten Bs)
    (hspan : (x :: Block.flatten Bs).toFinset = Finset.univ)
    (hseg : ∀ D ∈ Bs, ListAdj G.Adj D.l)
    (hends : ∀ D ∈ Bs, G.Adj x D.head ∧ G.Adj x D.last)
    (hjoin : G.Adj (B.pick eB) (C.pick eC)) :
    (cycPairs (spliceList x B C eB eC Ds)).countP
        (fun (p : α × α) => decide (Blue G x p.1 p.2)) ≤ Bs.length - 2 := by
  rw [countP_blue_cycPairs_eq (splice_assembly hperm hnd hx hspan hseg hends hjoin).1.cyc]
  exact (splice_assembly hperm hnd hx hspan hseg hends hjoin).2

end ProofGen.Conjecture199.L1
