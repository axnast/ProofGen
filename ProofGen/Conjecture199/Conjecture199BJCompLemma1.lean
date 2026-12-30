import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJComponent
import ProofGen.Conjecture199.Conjecture199BJCompStruct

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Component Lemma 1 (Module #41)

Component version of **Bigalke–Jung Lemma 1** (independence of the successor set `U`
of attachments): for a longest cycle `cyc` and a connected component `H` of `G - C`,
if two distinct attachment vertices `cyc i`, `cyc j` (of the same component `H`) are
given, then their successors `cyc (cSucc i)` and `cyc (cSucc j)` are not adjacent.

The proof adapts the single-vertex Chvátal–Erdős cycle-insertion argument: instead of
one vertex `h` adjacent to both attachments, we use an injective path `Q` inside `H`
joining a neighbour of `cyc i` to a neighbour of `cyc j`, and splice it into a cycle of
length `L + (k + 1) > L`.
-/

namespace ProofGen.Conjecture199.BJCompLemma1

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJComponent
open ProofGen.Conjecture199.BJCompStruct

variable {V : Type*}

/-- **Component Lemma 1 (`U` is independent):** If `cyc` is a longest cycle of `G`,
`H` is a connected component disjoint from `cyc`, and `i ≠ j` are attachment indices of
`H`, then `cyc (cSucc i)` and `cyc (cSucc j)` are non-adjacent. -/
theorem no_edge_between_succs_of_component {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {H : Finset V}
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {i j : Fin L} (hij : i ≠ j)
    (hi : AttIdx G cyc H i) (hj : AttIdx G cyc H j) :
    ¬ G.Adj (cyc (cSucc i)) (cyc (cSucc j)) := by
  intro hsu
  have hi0 : AttIdx G cyc H i := hi
  have hj0 : AttIdx G cyc H j := hj
  obtain ⟨x, hxH, hxi⟩ := hi
  obtain ⟨y, hyH, hyj⟩ := hj
  obtain ⟨k, Q, hQinj, hQH, hQ0, hQlast, hQadj⟩ := exists_H_path hconn hxH hyH
  -- Shift so that `i` becomes `0` and `j` becomes `p`.
  let cyc0 : Fin L → V := fun t =>
    cyc ⟨(t.val + i.val) % L, Nat.mod_lt _ (by have := t.isLt; have := i.isLt; omega)⟩
  have hc0 : IsCycleEmb G L cyc0 := shiftCycle hmax.1 i
  obtain ⟨hL, hinj0, hadj0⟩ := hc0
  let p : ℕ := (j.val + L - i.val) % L
  have hp_lt : p < L := Nat.mod_lt _ (by omega)
  have hpi : (p + i.val) % L = j.val := by
    have hiL := i.isLt; have hjL := j.isLt
    change ((j.val + L - i.val) % L + i.val) % L = j.val
    rw [Nat.mod_add_mod, show j.val + L - i.val + i.val = j.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    have hjeq : i = j := Fin.ext (by
      rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt i.isLt] at hpi; exact hpi)
    exact hij hjeq
  have hp_not_last : p + 1 < L := by
    by_contra hge
    have hpeq : p = L - 1 := by omega
    have hji : cSucc j = i := by
      apply Fin.ext
      change (j.val + 1) % L = i.val
      have hj_eq : (L - 1 + i.val) % L = j.val := by
        simpa [hpeq] using hpi
      rw [← hj_eq, Nat.mod_add_mod, show L - 1 + i.val + 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact false_of_att_consec hmax hconn hdisj (a := j) hj0 (by simpa [hji] using hi0)
  -- Endpoint adjacencies of the `H`-path `Q`.
  have h0Q : G.Adj (cyc0 ⟨0, by omega⟩) (Q ⟨0, Nat.zero_lt_succ k⟩) := by
    have hcyc0eq : cyc0 ⟨0, by omega⟩ = cyc i := by
      simp only [cyc0, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    rw [hcyc0eq, hQ0]; exact hxi
  have hQp : G.Adj (Q ⟨k, Nat.lt_succ_self k⟩) (cyc0 ⟨p, hp_lt⟩) := by
    have hpeq2 : cyc0 ⟨p, hp_lt⟩ = cyc j := congrArg cyc (Fin.ext hpi)
    rw [hpeq2, hQlast]; exact hyj.symm
  have hsu0 : G.Adj (cyc0 ⟨1, by omega⟩) (cyc0 ⟨p + 1, hp_not_last⟩) := by
    have h1 : cyc0 ⟨1, by omega⟩ = cyc (cSucc i) := by
      apply congrArg cyc; apply Fin.ext
      change (1 + i.val) % L = (i.val + 1) % L; rw [Nat.add_comm]
    have hp1 : cyc0 ⟨p + 1, hp_not_last⟩ = cyc (cSucc j) := by
      apply congrArg cyc; apply Fin.ext
      change (p + 1 + i.val) % L = (j.val + 1) % L
      rw [show p + 1 + i.val = (p + i.val) + 1 by omega, ← Nat.mod_add_mod, hpi]
    rwa [h1, hp1]
  -- Explicit longer cycle of length `L + (k + 1)`:
  --   `0 ↦ cyc0 0`, `1..k+1 ↦ Q 0..Q k`,
  --   `k+2..k+1+p ↦ cyc0 p, cyc0 (p-1), ..., cyc0 1`,
  --   `k+2+p..k+L ↦ cyc0 (p+1), ..., cyc0 (L-1)`.
  let L' : ℕ := L + (k + 1)
  have hL' : 3 ≤ L' := by omega
  let cyc' : Fin L' → V := fun t =>
    if ht0 : t.val = 0 then cyc0 ⟨0, by omega⟩
    else if htk : t.val ≤ k + 1 then Q ⟨t.val - 1, by omega⟩
    else if htb : t.val ≤ k + 1 + p then
      cyc0 ⟨k + 2 + p - t.val, by omega⟩
    else cyc0 ⟨t.val - k - 1, by have := t.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dite_eq_left ha0, dite_eq_right hb0] at hab
      split_ifs at hab
      · exact absurd hab.symm (hdisj _ (hQH _) _)
      · have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
      · have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
    · simp only [cyc', dite_eq_right ha0, dite_eq_left hb0] at hab
      split_ifs at hab
      · exact absurd hab (hdisj _ (hQH _) _)
      · have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
      · have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
    · by_cases hak : a.val ≤ k + 1 <;> by_cases hbk : b.val ≤ k + 1
      · simp only [cyc', dite_eq_right ha0, dite_eq_left hak,
          dite_eq_right hb0, dite_eq_left hbk] at hab
        have h := congrArg Fin.val (hQinj hab); simp only at h
        exact Fin.ext (by omega)
      · simp only [cyc', dite_eq_right ha0, dite_eq_left hak,
          dite_eq_right hb0, dite_eq_right hbk] at hab
        split_ifs at hab
        · exact absurd hab (hdisj _ (hQH _) _)
        · exact absurd hab (hdisj _ (hQH _) _)
      · simp only [cyc', dite_eq_right ha0, dite_eq_right hak,
          dite_eq_right hb0, dite_eq_left hbk] at hab
        split_ifs at hab
        · exact absurd hab.symm (hdisj _ (hQH _) _)
        · exact absurd hab.symm (hdisj _ (hQH _) _)
      · by_cases habt : a.val ≤ k + 1 + p <;> by_cases hbbt : b.val ≤ k + 1 + p
        · simp only [cyc', dite_eq_right ha0, dite_eq_right hak,
            dite_eq_right hb0, dite_eq_right hbk,
            dite_eq_left habt, dite_eq_left hbbt] at hab
          have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
        · simp only [cyc', dite_eq_right ha0, dite_eq_right hak,
            dite_eq_right hb0, dite_eq_right hbk,
            dite_eq_left habt, dite_eq_right hbbt] at hab
          have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
        · simp only [cyc', dite_eq_right ha0, dite_eq_right hak,
            dite_eq_right hb0, dite_eq_right hbk,
            dite_eq_right habt, dite_eq_left hbbt] at hab
          have h := congrArg Fin.val (hinj0 hab); simp only at h; omega
        · simp only [cyc', dite_eq_right ha0, dite_eq_right hak,
            dite_eq_right hb0, dite_eq_right hbk,
            dite_eq_right habt, dite_eq_right hbbt] at hab
          have h := congrArg Fin.val (hinj0 hab); simp only at h
          exact Fin.ext (by omega)
  have hcyc'_adj : ∀ t : Fin L', G.Adj (cyc' t) (cyc' (cSucc t)) := by
    intro t
    have ht := t.isLt
    by_cases ht0 : t.val = 0
    · have hnext : cSucc t = ⟨1, by omega⟩ :=
        Fin.ext (by change (t.val + 1) % L' = 1; rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dite_eq_left ht0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (by omega : (1 : ℕ) ≤ k + 1)]
      exact h0Q
    · by_cases htk : t.val ≤ k + 1
      · by_cases hlt : t.val < k + 1
        · have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_left htk,
            dite_eq_right (by omega : ¬ t.val + 1 = 0),
            dite_eq_left (by omega : t.val + 1 ≤ k + 1)]
          have hstep := hQadj (t.val - 1) (by omega)
          simpa only [show t.val - 1 + 1 = t.val + 1 - 1 by omega] using hstep
        · have hteq : t.val = k + 1 := by omega
          have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dite_eq_right ht0, dite_eq_left htk,
            dite_eq_right (by omega : ¬ t.val + 1 = 0),
            dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1)]
          have htb2 : t.val + 1 ≤ k + 1 + p := by omega
          simp only [dite_eq_left htb2]
          rw [show (⟨k + 2 + p - (t.val + 1), by omega⟩ : Fin L) = ⟨p, hp_lt⟩ from
                Fin.ext (by simp only; omega),
              show (⟨t.val - 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from
                Fin.ext (by simp only; omega)]
          exact hQp
      · by_cases htb : t.val ≤ k + 1 + p
        · by_cases htb' : t.val < k + 1 + p
          · have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dite_eq_right ht0, dite_eq_right htk,
              dite_eq_left htb,
              dite_eq_right (by omega : ¬ t.val + 1 = 0),
              dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1),
              dite_eq_left (by omega : t.val + 1 ≤ k + 1 + p)]
            have hm : k + 2 + p - t.val - 1 < L := by omega
            have hstep := hadj0 ⟨k + 2 + p - t.val - 1, hm⟩
            have hc : cSucc (⟨k + 2 + p - t.val - 1, hm⟩ : Fin L) =
                ⟨k + 2 + p - t.val, by omega⟩ := by
              apply Fin.ext
              change (k + 2 + p - t.val - 1 + 1) % L = k + 2 + p - t.val
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hc] at hstep
            exact hstep.symm
          · have hteq : t.val = k + 1 + p := by omega
            have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dite_eq_right ht0, dite_eq_right htk,
              dite_eq_left htb,
              dite_eq_right (by omega : ¬ t.val + 1 = 0),
              dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1),
              dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1 + p)]
            rw [show (⟨k + 2 + p - t.val, by omega⟩ : Fin L) = ⟨1, by omega⟩ from
                  Fin.ext (by simp only; omega),
                show (⟨t.val + 1 - k - 1, by have := t.isLt; omega⟩ : Fin L) =
                  ⟨p + 1, hp_not_last⟩ from Fin.ext (by simp only; omega)]
            exact hsu0
        · by_cases hlast : t.val + 1 = L'
          · have hnext : cSucc t = ⟨0, by omega⟩ :=
              Fin.ext (by change (t.val + 1) % L' = 0; rw [hlast, Nat.mod_self])
            rw [hnext]
            simp only [cyc', dite_eq_right ht0, dite_eq_right htk,
              dite_eq_right htb, dite_eq_left (rfl : (0 : ℕ) = 0)]
            have hstep := hadj0 ⟨L - 1, by omega⟩
            have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
              Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
            rw [hc] at hstep
            rwa [show (⟨t.val - k - 1, by have := t.isLt; omega⟩ : Fin L) =
              ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          · have hnext : cSucc t = ⟨t.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dite_eq_right ht0, dite_eq_right htk,
              dite_eq_right htb,
              dite_eq_right (by omega : ¬ t.val + 1 = 0),
              dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1),
              dite_eq_right (by omega : ¬ t.val + 1 ≤ k + 1 + p)]
            have hstep := hadj0 ⟨t.val - k - 1, by omega⟩
            have hc : cSucc (⟨t.val - k - 1, by omega⟩ : Fin L) =
                ⟨t.val + 1 - k - 1, by omega⟩ := by
              apply Fin.ext
              change (t.val - k - 1 + 1) % L = t.val + 1 - k - 1
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hc] at hstep
            exact hstep
  have hle := hmax.2 L' cyc' ⟨hL', hcyc'_inj, hcyc'_adj⟩
  omega

end ProofGen.Conjecture199.BJCompLemma1
