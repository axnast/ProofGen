import ProofGen.Conjecture199.Conjecture199BJLemmaVExact

/-!
# WOWII Conjecture 199 — Unconditional Longest Cycle in `Cone G` & Chvátal–Erdős (Module #108)

Discharges the `(hmax : IsLongestCycle (Cone G) L cyc)` hypothesis of
`BJLemmaVExact.traceable_of_indepNum_le_kappa_succ` (Module #107) completely!

1. `exists_cone_three_cycle`: every connected graph `G` with `2 ≤ |V|` has an
   edge `u ~ v`, yielding the 3-cycle `none - u - v - none` in `Cone G`.
2. `exists_longest_cycle_cone`: by maximality over the finite range
   `[3, Fintype.card (Option V)]`, `Cone G` always admits a longest cycle
   `IsLongestCycle (Cone G) L cyc`.
3. `chvatal_erdos_traceable`: **unconditional** traceability theorem from the
   Cone pipeline (`2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, `α(G) ≤ κ(G) + 1`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.ChvatalErdos

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.GapEx1Tight
open ProofGen.Conjecture199.BJFramework
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemmaVExact

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected graph with `2 ≤ |V|` has at least one edge. -/
lemma exists_adj_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard2 : 2 ≤ Fintype.card V) : ∃ u v : V, G.Adj u v := by
  have h1 : 1 < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨w⟩ := hG.preconnected a b
  cases w with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, _, hadj⟩

/-- Every connected graph with `2 ≤ |V|` gives a 3-cycle `none - u - v - none`
in `Cone G`. -/
lemma exists_cone_three_cycle {G : SimpleGraph V} (hG : G.Connected)
    (hcard2 : 2 ≤ Fintype.card V) :
    ∃ cyc : Fin 3 → Option V, IsCycleEmb (Cone G) 3 cyc := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected hG hcard2
  have hne : u ≠ v := G.ne_of_adj huv
  let cyc : Fin 3 → Option V
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some u
    | ⟨2, _⟩ => some v
  refine ⟨cyc, le_refl 3, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cyc]
  · intro i
    fin_cases i
    · change (Cone G).Adj none (some u); trivial
    · change (Cone G).Adj (some u) (some v); exact huv
    · change (Cone G).Adj (some v) none; trivial

/-- **Every connected graph with `2 ≤ |V|` admits a longest cycle in `Cone G`.** -/
theorem exists_longest_cycle_cone {G : SimpleGraph V} (hG : G.Connected)
    (hcard2 : 2 ≤ Fintype.card V) :
    ∃ (L : ℕ) (cyc : Fin L → Option V), IsLongestCycle (Cone G) L cyc := by
  classical
  let valid : Finset ℕ := (Finset.range (Fintype.card (Option V) + 1)).filter
    (fun L => ∃ cyc : Fin L → Option V, IsCycleEmb (Cone G) L cyc)
  have h3_mem : 3 ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, exists_cone_three_cycle hG hcard2⟩
    have : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    omega
  let L0 : ℕ := valid.max' ⟨3, h3_mem⟩
  have hL0_mem : L0 ∈ valid := Finset.max'_mem valid ⟨3, h3_mem⟩
  obtain ⟨cyc0, hcyc0⟩ := (Finset.mem_filter.mp hL0_mem).2
  refine ⟨L0, cyc0, hcyc0, ?_⟩
  intro L' cyc' hcyc'
  have hle_card : L' ≤ Fintype.card (Option V) := by
    have := Fintype.card_le_of_injective cyc' hcyc'.2.1
    simpa [Fintype.card_fin] using this
  have hmem' : L' ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), cyc', hcyc'⟩
  exact Finset.le_max' valid L' hmem'

/-- **Unconditional Chvátal–Erdős Traceability (zero `hmax` hypothesis!):**
Every connected graph `G` with `2 ≤ κ(G)`, `3 ≤ |V|`, `ExcessLe G 1`, and
`α(G) ≤ κ(G) + 1` has a Hamiltonian path (`G` is traceable). -/
theorem chvatal_erdos_traceable {G : SimpleGraph V}
    (hG : G.Connected) (hκ2 : 2 ≤ vertexConnectivity G)
    (hcard3 : 3 ≤ Fintype.card V)
    (hex : ExcessLe G 1)
    (hα : G.indepNum ≤ vertexConnectivity G + 1) :
    ∃ p : Fin (Fintype.card V) → V,
      Function.Injective p ∧
      (∀ i : Fin (Fintype.card V), ∀ hi : i.val + 1 < Fintype.card V,
        G.Adj (p i) (p ⟨i.val + 1, hi⟩)) := by
  obtain ⟨L, cyc, hmax⟩ := exists_longest_cycle_cone hG (by omega)
  exact traceable_of_indepNum_le_kappa_succ hG hκ2 hcard3 hex hα hmax

end ProofGen.Conjecture199.ChvatalErdos
