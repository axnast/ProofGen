import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4_6

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 10 / `u₁`-Neighbor Rules (Module #27)

100% self-contained, unconditional Lean 4 formalization of the **longest-cycle `u₁`-neighbor
exchange rules** underlying **Bigalke–Jung (1979) Lemma 10**:

Let `cyc : Fin L → V` be a longest cycle of `G` with `h ∉ range cyc`, normalized so
`v₁ = cyc 0` (`G.Adj h (cyc 0)`) and `u₁ = cyc 1`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`no_edge_ysucc_to_u_before_of_u1_adj`** (pure longest-cycle surgery, `[propext, Quot.sound]`):
   If `G.Adj (cyc 1) (cyc y)`, `1 ≤ q < y`, `y + 1 < L`, and `G.Adj h (cyc q)`, then
   **`¬ G.Adj (cyc (y + 1)) (cyc (q + 1))`**!
   (Explicit `(L+1)`-cycle: `[h, 0, (L-1)..(y+1), (q+1)..y, 1..q]`.)
2. **`no_edge_ypred_to_u_after_of_u1_adj`** (pure longest-cycle surgery, `[propext, Quot.sound]`):
   If `G.Adj (cyc 1) (cyc (y + 1))`, `1 < y`, `y + 1 ≤ q`, `q + 1 < L`, and `G.Adj h (cyc q)`,
   then **`¬ G.Adj (cyc y) (cyc (q + 1))`**!
   (Explicit `(L+1)`-cycle: `[h, 0, (L-1)..(q+1), y..1, (y+1)..q]`.)
3. **`u1_adj_between_of_gap2`** (under `α(G) ≤ |V_att| + 1`):
   If `G.Adj (cyc 1) (cyc y)` and `G.Adj (cyc 1) (cyc (y + 2))` with `1 < y`, `y + 2 < L`,
   `¬ G.Adj h (cyc y)`, and `¬ G.Adj h (cyc (y + 1))`, then **`G.Adj (cyc 1) (cyc (y + 1))`**!
   (Proof: otherwise `insert (cyc (y + 1)) (insert h U)` is an independent set of size
   `|V_att| + 2`, using #1 for `q < y` and #2 for `q ≥ y + 2`!)

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma10

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4_6

variable {V : Type*}

/-- **Rule 1 (Pure Longest-Cycle Surgery, Zero `α` Needed):**
If `u₁ = cyc 1` is adjacent to `cyc y`, and `q` is an attachment of `h` with `1 ≤ q < y`
and `y + 1 < L`, then `cyc (y + 1)` cannot be adjacent to `uₜ = cyc (q + 1)`!
Explicit `(L + 1)`-cycle: `[h, 0, (L - 1)..(y + 1), (q + 1)..y, 1..q]`. -/
theorem no_edge_ysucc_to_u_before_of_u1_adj {G : SimpleGraph V} {L q y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hq_ge : 1 ≤ q) (hq_lt : q < y) (hy_lt : y + 1 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, by omega⟩))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, by omega⟩)) :
    ¬ G.Adj (cyc ⟨y + 1, hy_lt⟩) (cyc ⟨q + 1, by omega⟩) := by
  intro hbad
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - y then cyc ⟨L + 1 - k.val, by omega⟩
    else if hk3 : k.val ≤ L - q then cyc ⟨q + k.val - (L - y), by omega⟩
    else cyc ⟨k.val - (L - q), by have := k.isLt; omega⟩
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
      split_ifs at hab <;>
        (have := congrArg Fin.val (hinj hab); simp at this; first | exact Fin.ext (by omega) | omega)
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
          dite_eq_left (by omega : 2 ≤ L - y)]
        have hstep := hadj ⟨L - 1, by omega⟩
        have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        rw [hc] at hstep
        rw [show (⟨L + 1 - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
        exact hstep.symm
      · by_cases hk2_lt : k.val < L - y
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
            dite_eq_left (by omega : k.val ≤ L - y), dite_eq_right (by omega : ¬ k.val + 1 = 0),
            dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_left (by omega : k.val + 1 ≤ L - y)]
          have hstep := hadj ⟨L + 1 - (k.val + 1), by omega⟩
          have hc : cSucc (⟨L + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 1 - k.val, by omega⟩ :=
            Fin.ext (by change (L + 1 - (k.val + 1) + 1) % L = L + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc] at hstep; exact hstep.symm
        · by_cases hk2_eq : k.val = L - y
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
              dite_eq_left (by omega : k.val ≤ L - y), dite_eq_right (by omega : ¬ k.val + 1 = 0),
              dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y),
              dite_eq_left (by omega : k.val + 1 ≤ L - q)]
            have ha : L + 1 - k.val = y + 1 := by omega
            have hb : q + (k.val + 1) - (L - y) = q + 1 := by omega
            simpa only [ha, hb] using hbad
          · by_cases hk3_lt : k.val < L - q
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                dite_eq_right (by omega : ¬ k.val ≤ L - y), dite_eq_left (by omega : k.val ≤ L - q),
                dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y), dite_eq_left (by omega : k.val + 1 ≤ L - q)]
              have hstep := hadj ⟨q + k.val - (L - y), by omega⟩
              have hc : cSucc (⟨q + k.val - (L - y), by omega⟩ : Fin L) = ⟨q + (k.val + 1) - (L - y), by omega⟩ :=
                Fin.ext (by change (q + k.val - (L - y) + 1) % L = q + (k.val + 1) - (L - y); rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rwa [hc] at hstep
            · by_cases hk3_eq : k.val = L - q
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                  dite_eq_right (by omega : ¬ k.val ≤ L - y), dite_eq_left (by omega : k.val ≤ L - q),
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q)]
                have ha : q + k.val - (L - y) = y := by omega
                have hb : k.val + 1 - (L - q) = 1 := by omega
                simpa only [ha, hb] using hu1y.symm
              · by_cases hklast : k.val = L
                · have hnext : cSucc k = ⟨0, by omega⟩ :=
                    Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - y), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                    dite_eq_left (rfl : (0 : ℕ) = 0)]
                  rw [show (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨q, by omega⟩ from Fin.ext (by simp only; omega)]
                  exact hvq.symm
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - y), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q)]
                  have hstep := hadj ⟨k.val - (L - q), by omega⟩
                  have hc : cSucc (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨k.val + 1 - (L - q), by omega⟩ :=
                    Fin.ext (by change (k.val - (L - q) + 1) % L = k.val + 1 - (L - q); rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rwa [hc] at hstep
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Rule 2 (Pure Longest-Cycle Surgery, Zero `α` Needed):**
If `u₁ = cyc 1` is adjacent to `cyc (y + 1)`, and `q` is an attachment of `h` with
`1 < y`, `y + 1 ≤ q`, and `q + 1 < L`, then `cyc y` cannot be adjacent to `uₜ = cyc (q + 1)`!
Explicit `(L + 1)`-cycle: `[h, 0, (L - 1)..(q + 1), y..1, (y + 1)..q]`. -/
theorem no_edge_ypred_to_u_after_of_u1_adj {G : SimpleGraph V} {L y q : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hy_gt : 1 < y) (hq_ge : y + 1 ≤ q) (hq_lt : q + 1 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, by omega⟩))
    (hu1y1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y + 1, by omega⟩)) :
    ¬ G.Adj (cyc ⟨y, by omega⟩) (cyc ⟨q + 1, hq_lt⟩) := by
  intro hbad
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - q then cyc ⟨L + 1 - k.val, by omega⟩
    else if hk3 : k.val ≤ L - q + y then cyc ⟨y + L - q + 1 - k.val, by omega⟩
    else cyc ⟨k.val - (L - q), by have := k.isLt; omega⟩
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
      split_ifs at hab <;>
        (have := congrArg Fin.val (hinj hab); simp at this; first | exact Fin.ext (by omega) | omega)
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
          dite_eq_left (by omega : 2 ≤ L - q)]
        have hstep := hadj ⟨L - 1, by omega⟩
        have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        rw [hc] at hstep
        rw [show (⟨L + 1 - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
        exact hstep.symm
      · by_cases hk2_lt : k.val < L - q
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
            dite_eq_left (by omega : k.val ≤ L - q), dite_eq_right (by omega : ¬ k.val + 1 = 0),
            dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_left (by omega : k.val + 1 ≤ L - q)]
          have hstep := hadj ⟨L + 1 - (k.val + 1), by omega⟩
          have hc : cSucc (⟨L + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 1 - k.val, by omega⟩ :=
            Fin.ext (by change (L + 1 - (k.val + 1) + 1) % L = L + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc] at hstep; exact hstep.symm
        · by_cases hk2_eq : k.val = L - q
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
              dite_eq_left (by omega : k.val ≤ L - q), dite_eq_right (by omega : ¬ k.val + 1 = 0),
              dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q),
              dite_eq_left (by omega : k.val + 1 ≤ L - q + y)]
            have ha : L + 1 - k.val = q + 1 := by omega
            have hb : y + L - q + 1 - (k.val + 1) = y := by omega
            simpa only [ha, hb] using hbad.symm
          · by_cases hk3_lt : k.val < L - q + y
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                dite_eq_right (by omega : ¬ k.val ≤ L - q), dite_eq_left (by omega : k.val ≤ L - q + y),
                dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q), dite_eq_left (by omega : k.val + 1 ≤ L - q + y)]
              have hstep := hadj ⟨y + L - q + 1 - (k.val + 1), by omega⟩
              have hc : cSucc (⟨y + L - q + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨y + L - q + 1 - k.val, by omega⟩ :=
                Fin.ext (by change (y + L - q + 1 - (k.val + 1) + 1) % L = y + L - q + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rw [hc] at hstep; exact hstep.symm
            · by_cases hk3_eq : k.val = L - q + y
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                  dite_eq_right (by omega : ¬ k.val ≤ L - q), dite_eq_left (by omega : k.val ≤ L - q + y),
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q + y)]
                have ha : y + L - q + 1 - k.val = 1 := by omega
                have hb : k.val + 1 - (L - q) = y + 1 := by omega
                simpa only [ha, hb] using hu1y1
              · by_cases hklast : k.val = L
                · have hnext : cSucc k = ⟨0, by omega⟩ :=
                    Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - q), dite_eq_right (by omega : ¬ k.val ≤ L - q + y),
                    dite_eq_left (rfl : (0 : ℕ) = 0)]
                  rw [show (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨q, by omega⟩ from Fin.ext (by simp only; omega)]
                  exact hvq.symm
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - q), dite_eq_right (by omega : ¬ k.val ≤ L - q + y),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q + y)]
                  have hstep := hadj ⟨k.val - (L - q), by omega⟩
                  have hc : cSucc (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨k.val + 1 - (L - q), by omega⟩ :=
                    Fin.ext (by change (k.val - (L - q) + 1) % L = k.val + 1 - (L - q); rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rwa [hc] at hstep
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Bigalke–Jung Lemma 10 Corollary (`u₁` gap-2 closure under `α ≤ |V_att| + 1`):**
If `u₁ = cyc 1` is adjacent to both `cyc y` and `cyc (y + 2)` (`1 < y`, `y + 2 < L`),
and neither `cyc y` nor `cyc (y + 1)` is an attachment of `h`, then
**`G.Adj (cyc 1) (cyc (y + 1))`**! -/
theorem u1_adj_between_of_gap2 [DecidableEq V] {G : SimpleGraph V} {L y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hy_gt : 1 < y) (hy_lt : y + 2 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hy_not : ¬ G.Adj h (cyc ⟨y, by omega⟩))
    (hy1_not : ¬ G.Adj h (cyc ⟨y + 1, by omega⟩))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, by omega⟩))
    (hu1y2 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y + 2, hy_lt⟩)) :
    G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y + 1, by omega⟩) := by
  by_contra hnot
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  let z := cyc ⟨y + 1, by omega⟩
  have hz_not : z ∉ insert h U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hzU
    · exact hh_out _ heq
    · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hzU
      have hc : cSucc q = ⟨y + 1, by omega⟩ := hmax.1.2.1 hqeq
      have hq_eq : q = ⟨y, by omega⟩ := by
        have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
        exact Fin.ext (by
          change (y + 1 + L - 1) % L = y
          rw [show y + 1 + L - 1 = y + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      exact hy_not (hq_eq ▸ (hV_att q).mp hqV)
  have hno_zU : ∀ u ∈ U, ¬ G.Adj z u := by
    intro u hu hzu
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
    have hqL := q.isLt
    by_cases hq0 : q.val = 0
    · have hc : cSucc q = ⟨1, by omega⟩ := Fin.ext (by
        change (q.val + 1) % L = 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hc] at hzu; exact hnot hzu.symm
    · by_cases hq_lt : q.val < y
      · have hq1_lt : q.val + 1 < L := by omega
        have hc : cSucc q = ⟨q.val + 1, hq1_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hq1_lt)
        rw [hc] at hzu
        exact no_edge_ysucc_to_u_before_of_u1_adj hmax hh_out (by omega) hq_lt (by omega) hv1 hq_adj hu1y hzu
      · have hq_ge : y + 2 ≤ q.val := by
          by_contra hlt
          have : q = ⟨y, by omega⟩ ∨ q = ⟨y + 1, by omega⟩ := by
            by_cases he : q.val = y
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (Fin.ext (by simp only; omega))
          rcases this with heq | heq
          · exact hy_not (heq ▸ hq_adj)
          · exact hy1_not (heq ▸ hq_adj)
        have hq1_lt : q.val + 1 < L := by
          by_contra hge
          have hc : cSucc q = ⟨0, by omega⟩ := Fin.ext (by
            change (q.val + 1) % L = 0; rw [show q.val + 1 = L by omega, Nat.mod_self])
          exact no_consec_attach_of_longest hmax hh_out hq_adj (hc ▸ hv1)
        have hc : cSucc q = ⟨q.val + 1, hq1_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hq1_lt)
        rw [hc] at hzu
        exact no_edge_ypred_to_u_after_of_u1_adj hmax hh_out (by omega : 1 < y + 1) hq_ge hq1_lt hv1 hq_adj hu1y2 hzu
  have hind : G.IsIndepSet ((insert z (insert h U) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | haU
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hne rfl
      · rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact hy1_not hadj.symm
        · exact hno_zU b hbU' hadj
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · rcases Finset.mem_insert.mp haU with rfl | haU'
        · exact hy1_not hadj
        · exact hno_zU a haU' hadj.symm
      · exact hU_ind haU hbU hne hadj
  have hle := halpha (insert z (insert h U)) hind
  rw [Finset.card_insert_of_notMem hz_not, hU_card] at hle
  omega

end ProofGen.Conjecture199.BJLemma10