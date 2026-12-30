import ProofGen.Conjecture199.Conjecture199L1Base

open SimpleGraph

namespace ProofGen.Conjecture199.L1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- No induced path on five vertices (explicit forbidden pattern). -/
def P5Free (G : SimpleGraph α) : Prop :=
  ∀ ⦃a b c d e⦄, a ≠ b → b ≠ c → c ≠ d → d ≠ e →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj a e ∨ G.Adj b d ∨ G.Adj b e ∨ G.Adj c e

/-- The graph has a Hamiltonian path. -/
def Traceable (G : SimpleGraph α) : Prop :=
  ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian

/-- 2-connectedness (connected, at least 3 vertices, no cut vertex). -/
def TwoConnected (G : SimpleGraph α) : Prop :=
  G.Connected ∧ 3 ≤ Fintype.card α ∧ ∀ v : α, (G.induce {w : α | w ≠ v}).Connected

/-- The (L1) statement: every finite 2-connected `{P5, K13}`-free graph is traceable. -/
def L1Statement : Prop :=
  ∀ (G : SimpleGraph α), TwoConnected G → ClawFree G → P5Free G → Traceable G

/-- A Hamiltonian graph is traceable. -/
theorem traceable_of_hamiltonian [Nontrivial α] {G : SimpleGraph α} (h : G.IsHamiltonian) :
    Traceable G := by
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle (Classical.arbitrary α)
  exact ⟨_, _, p.dropLast, hp.isHamiltonian_dropLast⟩

/-- The Hamiltonian strengthening of (L1) implies (L1). The strengthening is what the
closure/structure part of the L1 chain is supposed to prove; the Hamiltonian descent
`hamiltonian_descent` would then transfer it back from the closure. Neither is completed
in this file. -/
theorem L1_of_hamiltonian [Nontrivial α]
    (h : ∀ G : SimpleGraph α, TwoConnected G → ClawFree G → P5Free G → G.IsHamiltonian) :
    L1Statement (α := α) :=
  fun G h2 hc hp => traceable_of_hamiltonian (h G h2 hc hp)

end ProofGen.Conjecture199.L1
