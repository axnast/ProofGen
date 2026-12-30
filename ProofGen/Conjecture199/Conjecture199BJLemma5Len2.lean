import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `|L₁| = 2` No-Crossing Theorem (Module #32)

100% self-contained, unconditional Lean 4 formalization of the **no-crossing theorem
for a segment of length 2** (`|L₁| = 2`, i.e., `v₁ = cyc 0, u₁ = cyc 1, w₁ = cyc 2,
v₂ = cyc 3, u₂ = cyc 4`):

On ANY longest cycle `cyc : Fin L → V` with off-cycle vertex `h` (`v₁ = cyc 0, v₂ = cyc 3`,
`5 < L`):
If **`G.Adj w₁ u₂`** (`G.Adj (cyc 2) (cyc 4)`), then **`u₁` has NO edge to `W \ {w₁}`**!
(Equivalently, for **every** attachment `q` of `h` with `q ≠ 3`,
**`¬ G.Adj (cyc 1) (cyc (cPred q))`**!)

Proof (pure longest-cycle surgery, zero `α` bound, `[propext, Quot.sound]` only!):
- **Case A (`q = 0`, `cPred q = L - 1`):**
  Explicit `(L+1)`-cycle `[h, 0, 1, (L-1)..4, 2, 3]`.
- **Case B (`q = 4`, i.e. `cPred q = 3 = v₂`):**
  Impossible by `S0` (`no_consec_attach_of_longest` on `v₂ = 3` and `q = 4`).
- **Case C (`q = 5`, i.e. `cPred q = 4 = u₂`):**
  Impossible by `Lemma 1` (`no_edge_between_succs_of_longest` on `u₁ = 1` and `u₂ = 4`).
- **Case D (`6 ≤ q < L`, `w = q - 1 ≥ 5`):**
  Explicit `(L+1)`-cycle `[h, 3, 2, 4..(q-1), 1, 0, (L-1)..q]`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma5Len2

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- **Case A (`q = 0`, `w = L - 1`):** `[h, 0, 1, (L-1)..4, 2, 3]`. -/
theorem no_crossing_len2_w_last {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hL5 : 5 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    (hu1wr : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨L - 1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val = 2 then cyc ⟨1, by omega⟩
    else if hk3 : k.val ≤ L - 2 then cyc ⟨L + 2 - k.val, by omega⟩
    else if hk4 : k.val = L - 1 then cyc ⟨2, by omega⟩
    else cyc ⟨3, by omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dite_eq_left ha0, dite_eq_right hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out _)
    · simp only [cyc', dite_eq_right ha0, dite_eq_left hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out _)
    · simp only [cyc', dite_eq_right ha0, dite_eq_right hb0] at hab
      split_ifs at hab
      all_goals
        have hval := congrArg Fin.val (hinj hab)
        dsimp only at hval
        exact Fin.ext (by omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k; have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]; simp only [cyc', dite_eq_left hk0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (rfl : (1 : ℕ) = 1)]
      exact hv1
    · by_cases hk1 : k.val = 1
      · have hnext : cSucc k = ⟨2, by omega⟩ :=
          Fin.ext (by change (k.val + 1) % (L + 1) = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_left hk1,
          dite_eq_right (by omega : ¬ (2 : ℕ) = 0), dite_eq_right (by omega : ¬ (2 : ℕ) = 1),
          dite_eq_left (rfl : (2 : ℕ) = 2)]
        have hstep := hadj ⟨0, by omega⟩
        have hc : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
          Fin.ext (by change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
        rwa [hc] at hstep
      · by_cases hk2 : k.val = 2
        · have hnext : cSucc k = ⟨3, by omega⟩ :=
            Fin.ext (by change (k.val + 1) % (L + 1) = 3; rw [hk2, Nat.mod_eq_of_lt (by omega)])
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_left hk2,
            dite_eq_right (by omega : ¬ (3 : ℕ) = 0), dite_eq_right (by omega : ¬ (3 : ℕ) = 1),
            dite_eq_right (by omega : ¬ (3 : ℕ) = 2), dite_eq_left (by omega : 3 ≤ L - 2)]
          rw [show (⟨L + 2 - 3, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
          exact hu1wr
        · by_cases hk3_lt : k.val < L - 2
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
              dite_eq_left (by omega : k.val ≤ L - 2),
              dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
              dite_eq_right (by omega : ¬ k.val + 1 = 2), dite_eq_left (by omega : k.val + 1 ≤ L - 2)]
            have hstep := hadj ⟨L + 2 - (k.val + 1), by omega⟩
            have hc : cSucc (⟨L + 2 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 2 - k.val, by omega⟩ :=
              Fin.ext (by change (L + 2 - (k.val + 1) + 1) % L = L + 2 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rw [hc] at hstep; exact hstep.symm
          · by_cases hk3_eq : k.val = L - 2
            · have hnext : cSucc k = ⟨L - 1, by omega⟩ := Fin.ext (by
                change (k.val + 1) % (L + 1) = L - 1; rw [hk3_eq, Nat.mod_eq_of_lt (by omega)]; omega)
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                dite_eq_left (by omega : k.val ≤ L - 2),
                dite_eq_right (by omega : ¬ L - 1 = 0), dite_eq_right (by omega : ¬ L - 1 = 1),
                dite_eq_right (by omega : ¬ L - 1 = 2), dite_eq_right (by omega : ¬ L - 1 ≤ L - 2),
                dite_eq_left (rfl : L - 1 = L - 1)]
              rw [show (⟨L + 2 - k.val, by omega⟩ : Fin L) = ⟨4, by omega⟩ from Fin.ext (by simp only; omega)]
              exact hw1u2.symm
            · by_cases hk4 : k.val = L - 1
              · have hnext : cSucc k = ⟨L, by omega⟩ := Fin.ext (by
                  change (k.val + 1) % (L + 1) = L; rw [hk4, Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                  dite_eq_right (by omega : ¬ k.val ≤ L - 2), dite_eq_left hk4,
                  dite_eq_right (by omega : ¬ L = 0), dite_eq_right (by omega : ¬ L = 1),
                  dite_eq_right (by omega : ¬ L = 2), dite_eq_right (by omega : ¬ L ≤ L - 2),
                  dite_eq_right (by omega : ¬ L = L - 1)]
                have hstep := hadj ⟨2, by omega⟩
                have hc : cSucc (⟨2, by omega⟩ : Fin L) = ⟨3, by omega⟩ :=
                  Fin.ext (by change (2 + 1) % L = 3; rw [Nat.mod_eq_of_lt (by omega)])
                rwa [hc] at hstep
              · have hklast : k.val = L := by omega
                have hnext : cSucc k = ⟨0, by omega⟩ := Fin.ext (by
                  change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                  dite_eq_right (by omega : ¬ k.val ≤ L - 2), dite_eq_right hk4,
                  dite_eq_left (rfl : (0 : ℕ) = 0)]
                exact hv2.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Case D (`6 ≤ q < L`):** `[h, 3, 2, 4..(q-1), 1, 0, (L-1)..q]`. -/
theorem no_crossing_len2_w_mid {G : SimpleGraph V} {L q : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hq_ge : 6 ≤ q) (hq_lt : q < L)
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, hq_lt⟩))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    (hu1wq : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨q - 1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨3, by omega⟩
    else if hk2 : k.val = 2 then cyc ⟨2, by omega⟩
    else if hk3 : k.val ≤ q - 2 then cyc ⟨k.val + 1, by omega⟩
    else if hk4 : k.val = q - 1 then cyc ⟨1, by omega⟩
    else if hk5 : k.val = q then cyc ⟨0, by omega⟩
    else cyc ⟨L + q - k.val, by have := k.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dite_eq_left ha0, dite_eq_right hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out _)
    · simp only [cyc', dite_eq_right ha0, dite_eq_left hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out _)
    · simp only [cyc', dite_eq_right ha0, dite_eq_right hb0] at hab
      split_ifs at hab
      all_goals
        have hval := congrArg Fin.val (hinj hab)
        dsimp only at hval
        exact Fin.ext (by omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k; have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]; simp only [cyc', dite_eq_left hk0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (rfl : (1 : ℕ) = 1)]
      exact hv2
    · by_cases hk1 : k.val = 1
      · have hnext : cSucc k = ⟨2, by omega⟩ :=
          Fin.ext (by change (k.val + 1) % (L + 1) = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)])
        rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_left hk1,
          dite_eq_right (by omega : ¬ (2 : ℕ) = 0), dite_eq_right (by omega : ¬ (2 : ℕ) = 1),
          dite_eq_left (rfl : (2 : ℕ) = 2)]
        have hstep := hadj ⟨2, by omega⟩
        have hc : cSucc (⟨2, by omega⟩ : Fin L) = ⟨3, by omega⟩ :=
          Fin.ext (by change (2 + 1) % L = 3; rw [Nat.mod_eq_of_lt (by omega)])
        rw [hc] at hstep; exact hstep.symm
      · by_cases hk2 : k.val = 2
        · have hnext : cSucc k = ⟨3, by omega⟩ :=
            Fin.ext (by change (k.val + 1) % (L + 1) = 3; rw [hk2, Nat.mod_eq_of_lt (by omega)])
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_left hk2,
            dite_eq_right (by omega : ¬ (3 : ℕ) = 0), dite_eq_right (by omega : ¬ (3 : ℕ) = 1),
            dite_eq_right (by omega : ¬ (3 : ℕ) = 2), dite_eq_left (by omega : 3 ≤ q - 2)]
          exact hw1u2
        · by_cases hk3_lt : k.val < q - 2
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
              dite_eq_left (by omega : k.val ≤ q - 2),
              dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
              dite_eq_right (by omega : ¬ k.val + 1 = 2), dite_eq_left (by omega : k.val + 1 ≤ q - 2)]
            have hstep := hadj ⟨k.val + 1, by omega⟩
            have hc : cSucc (⟨k.val + 1, by omega⟩ : Fin L) = ⟨k.val + 1 + 1, by omega⟩ :=
              Fin.ext (by change (k.val + 1 + 1) % L = k.val + 1 + 1; rw [Nat.mod_eq_of_lt (by omega)])
            rwa [hc] at hstep
          · by_cases hk3_eq : k.val = q - 2
            · have hnext : cSucc k = ⟨q - 1, by omega⟩ := Fin.ext (by
                change (k.val + 1) % (L + 1) = q - 1; rw [hk3_eq, Nat.mod_eq_of_lt (by omega)]; omega)
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                dite_eq_left (by omega : k.val ≤ q - 2),
                dite_eq_right (by omega : ¬ q - 1 = 0), dite_eq_right (by omega : ¬ q - 1 = 1),
                dite_eq_right (by omega : ¬ q - 1 = 2), dite_eq_right (by omega : ¬ q - 1 ≤ q - 2),
                dite_eq_left (rfl : q - 1 = q - 1)]
              rw [show (⟨k.val + 1, by omega⟩ : Fin L) = ⟨q - 1, by omega⟩ from Fin.ext (by simp only; omega)]
              exact hu1wq.symm
            · by_cases hk4 : k.val = q - 1
              · have hnext : cSucc k = ⟨q, by omega⟩ := Fin.ext (by
                  change (k.val + 1) % (L + 1) = q; rw [hk4, Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                  dite_eq_right (by omega : ¬ k.val ≤ q - 2), dite_eq_left hk4,
                  dite_eq_right (by omega : ¬ q = 0), dite_eq_right (by omega : ¬ q = 1),
                  dite_eq_right (by omega : ¬ q = 2), dite_eq_right (by omega : ¬ q ≤ q - 2),
                  dite_eq_right (by omega : ¬ q = q - 1), dite_eq_left (rfl : q = q)]
                have hstep := hadj ⟨0, by omega⟩
                have hc : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
                  Fin.ext (by change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
                rw [hc] at hstep; exact hstep.symm
              · by_cases hk5 : k.val = q
                · have hnext : cSucc k = ⟨q + 1, by omega⟩ := Fin.ext (by
                    change (k.val + 1) % (L + 1) = q + 1; rw [hk5, Nat.mod_eq_of_lt (by omega)])
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                    dite_eq_right (by omega : ¬ k.val ≤ q - 2), dite_eq_right hk4, dite_eq_left hk5,
                    dite_eq_right (by omega : ¬ q + 1 = 0), dite_eq_right (by omega : ¬ q + 1 = 1),
                    dite_eq_right (by omega : ¬ q + 1 = 2), dite_eq_right (by omega : ¬ q + 1 ≤ q - 2),
                    dite_eq_right (by omega : ¬ q + 1 = q - 1), dite_eq_right (by omega : ¬ q + 1 = q)]
                  have hstep := hadj ⟨L - 1, by omega⟩
                  have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
                    Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
                  rw [hc] at hstep
                  rw [show (⟨L + q - (q + 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
                  exact hstep.symm
                · by_cases hklast : k.val = L
                  · have hnext : cSucc k = ⟨0, by omega⟩ := Fin.ext (by
                      change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                    rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                      dite_eq_right (by omega : ¬ k.val ≤ q - 2), dite_eq_right hk4, dite_eq_right hk5,
                      dite_eq_left (rfl : (0 : ℕ) = 0)]
                    rw [show (⟨L + q - k.val, by omega⟩ : Fin L) = ⟨q, hq_lt⟩ from Fin.ext (by simp only; omega)]
                    exact hvq.symm
                  · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                    rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1, dite_eq_right hk2,
                      dite_eq_right (by omega : ¬ k.val ≤ q - 2), dite_eq_right hk4, dite_eq_right hk5,
                      dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                      dite_eq_right (by omega : ¬ k.val + 1 = 2), dite_eq_right (by omega : ¬ k.val + 1 ≤ q - 2),
                      dite_eq_right (by omega : ¬ k.val + 1 = q - 1), dite_eq_right (by omega : ¬ k.val + 1 = q)]
                    have hstep := hadj ⟨L + q - (k.val + 1), by omega⟩
                    have hc : cSucc (⟨L + q - (k.val + 1), by omega⟩ : Fin L) = ⟨L + q - k.val, by omega⟩ :=
                      Fin.ext (by change (L + q - (k.val + 1) + 1) % L = L + q - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                    rw [hc] at hstep; exact hstep.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Unified `|L₁| = 2` No-Crossing Theorem (`∀ q ∈ V_att \ {v₂}, ¬ G.Adj u₁ (cPred q)`):**
If `|L₁| = 2` (`v₁ = 0, u₁ = 1, w₁ = 2, v₂ = 3, u₂ = 4`) and **`G.Adj w₁ u₂`**, then
**`u₁` has NO edge to `W \ {w₁}`**! -/
theorem no_edge_u1_to_other_W_of_len2_w1_u2 {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hL5 : 5 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨3, by omega⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ 2 → ¬ G.Adj h (cyc k))
    (hw1u2 : G.Adj (cyc ⟨2, by omega⟩) (cyc ⟨4, by omega⟩))
    {q : Fin L} (hq_adj : G.Adj h (cyc q)) (hq_ne : q ≠ ⟨3, by omega⟩) :
    ¬ G.Adj (cyc ⟨1, by omega⟩) (cyc (cPred q)) := by
  intro hbad
  have hqL := q.isLt
  by_cases hq0 : q.val = 0
  · have hc : cPred q = ⟨L - 1, by omega⟩ := Fin.ext (by
      change (q.val + L - 1) % L = L - 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    rw [hc] at hbad
    exact no_crossing_len2_w_last hmax hh_out hL5 hv1 hv2 hw1u2 hbad
  · have hq_gt3 : 3 < q.val := by
      by_contra hle
      have hne3 : q.val ≠ 3 := fun heq => hq_ne (Fin.ext heq)
      exact hnone q (by omega) (by omega) hq_adj
    by_cases hq4 : q.val = 4
    · have hc : cSucc ⟨3, by omega⟩ = q := Fin.ext (by
        change (3 + 1) % L = q.val; rw [hq4, Nat.mod_eq_of_lt (by omega)])
      exact no_consec_attach_of_longest hmax hh_out hv2 (hc ▸ hq_adj)
    · by_cases hq5 : q.val = 5
      · have hc : cPred q = ⟨4, by omega⟩ := Fin.ext (by
          change (q.val + L - 1) % L = 4
          rw [hq5, show 5 + L - 1 = 4 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hc] at hbad
        have hsucc0 : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ := by
          apply Fin.ext
          change (0 + 1) % L = 1
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hsucc3 : cSucc (⟨3, by omega⟩ : Fin L) = ⟨4, by omega⟩ := by
          apply Fin.ext
          change (3 + 1) % L = 4
          rw [Nat.mod_eq_of_lt (by omega)]
        have hne03 : (⟨0, by omega⟩ : Fin L) ≠ ⟨3, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        exact (no_edge_between_succs_of_longest hmax hh_out hne03 hv1 hv2)
          (by rw [hsucc0, hsucc3]; exact hbad)
      · have hq_ge6 : 6 ≤ q.val := by omega
        have hc : cPred q = ⟨q.val - 1, by omega⟩ := Fin.ext (by
          change (q.val + L - 1) % L = q.val - 1
          rw [show q.val + L - 1 = (q.val - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hc] at hbad
        exact no_crossing_len2_w_mid hmax hh_out hq_ge6 hqL hv2 hq_adj hw1u2 hbad

end ProofGen.Conjecture199.BJLemma5Len2