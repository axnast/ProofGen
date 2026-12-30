import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Setup (Module #39)

This module starts the faithful component-level formalization of the Bigalke–Jung (1979)
Satz 3 setup: instead of a single off-cycle vertex `h`, we fix a whole component `H`
of `G - C` and let the attachment set be the set of cycle indices adjacent to *some*
vertex of `H` (the paper's `V = N_G(H) ∩ V(C)`).

We prove unconditionally (zero `sorry`, zero custom axioms):
- `exists_H_path`: any two vertices of a connected off-cycle set `H` are joined by an
  injective path all of whose vertices lie in `H`.
- `false_of_insert_path_consec`: on a longest cycle `cyc`, no path through off-cycle
  vertices can join `cyc a` to `cyc (cSucc a)`.
-/

namespace ProofGen.Conjecture199.BJComponent

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- A simple path through vertices of `H` between two vertices of `H`, packaged as an
injective map `Fin (k + 1) → V` with all vertices in `H`. -/
lemma exists_H_path {G : SimpleGraph V} {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected) {x y : V} (hx : x ∈ H) (hy : y ∈ H) :
    ∃ (k : ℕ) (Q : Fin (k + 1) → V),
      Function.Injective Q ∧ (∀ j : Fin (k + 1), Q j ∈ H) ∧
      Q ⟨0, Nat.zero_lt_succ k⟩ = x ∧ Q ⟨k, Nat.lt_succ_self k⟩ = y ∧
      (∀ j : ℕ, (hj : j + 1 < k + 1) →
        G.Adj (Q ⟨j, by omega⟩) (Q ⟨j + 1, hj⟩)) := by
  let u : {v : V // v ∈ (H : Set V)} := ⟨x, hx⟩
  let v : {v : V // v ∈ (H : Set V)} := ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  let k : ℕ := p.support.length - 1
  have hk : k + 1 = p.support.length := by
    have h := p.length_support
    simp only [k]
    omega
  let Q : Fin (k + 1) → V := fun j => (p.support.get ⟨j.val, by omega⟩).val
  have hQinj : Function.Injective Q := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hmapnd : (p.support.map Subtype.val).Nodup :=
      hnd.map Subtype.val_injective
    have hget : Function.Injective (fun j : Fin (p.support.map Subtype.val).length =>
        (p.support.map Subtype.val)[j.val]) :=
      List.nodup_iff_injective_getElem.mp hmapnd
    intro a b hab
    have hlen : (p.support.map Subtype.val).length = k + 1 := by simp [hk]
    apply Fin.ext
    have := @hget ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by
      simp only [List.getElem_map]
      exact hab)
    simpa using congrArg Fin.val this
  have hQmem : ∀ j : Fin (k + 1), Q j ∈ H := by
    intro j
    exact (p.support.get ⟨j.val, by omega⟩).property
  have hQ0 : Q ⟨0, Nat.zero_lt_succ k⟩ = x := by
    have h := p.support_getElem_zero
    simp only [Q, List.get_eq_getElem]
    exact congrArg Subtype.val h
  have hQlast : Q ⟨k, Nat.lt_succ_self k⟩ = y := by
    have h := p.support_getElem_length
    have hlen := p.length_support
    have hidx : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
        ⟨p.length, by omega⟩ := by
      apply Fin.ext
      simp only [k]
      omega
    simp only [Q, hidx, List.get_eq_getElem]
    exact congrArg Subtype.val h
  have hQadj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
      G.Adj (Q ⟨j, by omega⟩) (Q ⟨j + 1, hj⟩) := by
    intro j hj
    have hchain := p.isChain_adj_support
    have hlt : j + 1 < p.support.length := by omega
    have hstep := (List.isChain_iff_getElem.mp hchain) j hlt
    simpa [Q, List.get_eq_getElem] using hstep
  exact ⟨k, Q, hQinj, hQmem, hQ0, hQlast, hQadj⟩

/-- **Faithful component `S0`:** No off-cycle path can replace a single edge of a longest
cycle. If `Q : Fin (k + 1) → V` is an injective path disjoint from `range cyc` with
`cyc a ~ Q 0` and `Q k ~ cyc (cSucc a)`, then `cyc` is not a longest cycle. -/
theorem false_of_insert_path_consec {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {a : Fin L} {k : ℕ}
    {Q : Fin (k + 1) → V} (hQinj : Function.Injective Q)
    (hQdisj : ∀ (j : Fin (k + 1)) (i : Fin L), Q j ≠ cyc i)
    (hQadj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
      G.Adj (Q ⟨j, by omega⟩) (Q ⟨j + 1, hj⟩))
    (hstart : G.Adj (cyc a) (Q ⟨0, Nat.zero_lt_succ k⟩))
    (hend : G.Adj (Q ⟨k, Nat.lt_succ_self k⟩) (cyc (cSucc a))) : False := by
  have hL3 : 3 ≤ L := hmax.1.1
  let cyc0 : Fin L → V := fun i =>
    cyc ⟨(i.val + a.val) % L, Nat.mod_lt _ (by have := i.isLt; have := a.isLt; omega)⟩
  have hc0 : IsCycleEmb G L cyc0 := shiftCycle hmax.1 a
  have hcyc0_0 : cyc0 ⟨0, by omega⟩ = cyc a := by
    simp only [cyc0, Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  have hcyc0_1 : cyc0 ⟨1, by omega⟩ = cyc (cSucc a) := by
    apply congrArg cyc
    apply Fin.ext
    change (1 + a.val) % L = (a.val + 1) % L
    rw [Nat.add_comm]
  let L' : ℕ := L + (k + 1)
  have hL' : 3 ≤ L' := by omega
  let cyc' : Fin L' → V := fun t =>
    if ht0 : t.val = 0 then cyc0 ⟨0, by omega⟩
    else if htm : t.val ≤ k + 1 then Q ⟨t.val - 1, by omega⟩
    else cyc0 ⟨t.val - (k + 1), by have := t.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (by omega)
    · have hxy' : cyc0 ⟨0, by omega⟩ = cyc' y := by
        simpa only [cyc', dite_eq_left hx0] using hxy
      by_cases hym : y.val ≤ k + 1
      · simp only [cyc', dite_eq_right hy0, dite_eq_left hym, cyc0] at hxy'
        exact absurd hxy'.symm (hQdisj _ _)
      · simp only [cyc', dite_eq_right hy0, dite_eq_right hym] at hxy'
        have h := congrArg Fin.val (hc0.2.1 hxy')
        simp only at h
        omega
    · have hxy' : cyc' x = cyc0 ⟨0, by omega⟩ := by
        simpa only [cyc', dite_eq_left hy0] using hxy
      by_cases hxm : x.val ≤ k + 1
      · simp only [cyc', dite_eq_right hx0, dite_eq_left hxm, cyc0] at hxy'
        exact absurd hxy' (hQdisj _ _)
      · simp only [cyc', dite_eq_right hx0, dite_eq_right hxm] at hxy'
        have h := congrArg Fin.val (hc0.2.1 hxy')
        simp only at h
        omega
    · by_cases hxm : x.val ≤ k + 1 <;> by_cases hym : y.val ≤ k + 1
      · simp only [cyc', dite_eq_right hx0, dite_eq_left hxm,
          dite_eq_right hy0, dite_eq_left hym] at hxy
        have h := congrArg Fin.val (hQinj hxy); simp only at h
        exact Fin.ext (by omega)
      · simp only [cyc', dite_eq_right hx0, dite_eq_left hxm,
          dite_eq_right hy0, dite_eq_right hym, cyc0] at hxy
        exact absurd hxy (hQdisj _ _)
      · simp only [cyc', dite_eq_right hx0, dite_eq_right hxm,
          dite_eq_right hy0, dite_eq_left hym, cyc0] at hxy
        exact absurd hxy.symm (hQdisj _ _)
      · simp only [cyc', dite_eq_right hx0, dite_eq_right hxm,
          dite_eq_right hy0, dite_eq_right hym] at hxy
        have h := congrArg Fin.val (hc0.2.1 hxy); simp only at h
        exact Fin.ext (by omega)
  have hcyc'_adj : ∀ t : Fin L', G.Adj (cyc' t) (cyc' (cSucc t)) := by
    intro t
    have ht := t.isLt
    by_cases ht0 : t.val = 0
    · have hnext : cSucc t = ⟨1, by omega⟩ :=
        Fin.ext (by change (t.val + 1) % L' = 1; rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dite_eq_left ht0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (by omega : (1 : ℕ) ≤ k + 1), hcyc0_0]
      exact hstart
    · by_cases htm : t.val ≤ k + 1
      · by_cases hlt : t.val < k + 1
        · have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_left htm,
            dite_eq_right (by omega : ¬ t.val + 1 = 0),
            dite_eq_left (by omega : t.val + 1 ≤ k + 1)]
          have hstep := hQadj (t.val - 1) (by omega)
          simpa only [show t.val - 1 + 1 = t.val + 1 - 1 by omega] using hstep
        · have hteq : t.val = k + 1 := by omega
          have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_left htm,
            dite_eq_right (by omega : ¬ t.val + 1 = 0),
            dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1)]
          rw [show (⟨t.val - 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from
                Fin.ext (by simp only; omega),
              show (⟨t.val + 1 - (k + 1), by have := t.isLt; omega⟩ : Fin L) = ⟨1, by omega⟩ from
                Fin.ext (by simp only; omega),
              hcyc0_1]
          exact hend
      · by_cases hlast : t.val + 1 = L'
        · have hnext : cSucc t = ⟨0, by omega⟩ :=
            Fin.ext (by change (t.val + 1) % L' = 0; rw [hlast, Nat.mod_self])
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_right htm, dite_eq_left (rfl : (0 : ℕ) = 0)]
          have hstep := hc0.2.2 ⟨L - 1, by omega⟩
          have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
            Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
          rw [hc] at hstep
          rwa [show (⟨t.val - (k + 1), by have := t.isLt; omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
            Fin.ext (by simp only; omega)]
        · have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_right htm,
            dite_eq_right (by omega : ¬ t.val + 1 = 0),
            dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1)]
          have htL := t.isLt
          have hstep := hc0.2.2 ⟨t.val - (k + 1), by omega⟩
          have hmod : (t.val - (k + 1) + 1) < L := by omega
          have hc : cSucc (⟨t.val - (k + 1), by omega⟩ : Fin L) =
              ⟨t.val + 1 - (k + 1), by omega⟩ := by
            apply Fin.ext
            change (t.val - (k + 1) + 1) % L = t.val + 1 - (k + 1)
            rw [Nat.mod_eq_of_lt hmod]
            omega
          rw [hc] at hstep
          exact hstep
  have hle := hmax.2 L' cyc' ⟨hL', hcyc'_inj, hcyc'_adj⟩
  omega

end ProofGen.Conjecture199.BJComponent
