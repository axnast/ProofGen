import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 4 (`L4(4)` & `L4(5)`) (Module #25)

100% self-contained, unconditional Lean 4 formalization of **Bigalke–Jung (1979) Lemma 4**
(edge version: `G.Adj u₁ w₁` on a longest cycle `cyc` with `AlphaLe G (|V| + 1)`):

Let `cyc : Fin L → V` be a longest cycle of `G` with `h ∉ range cyc`, normalized by
cyclic shift so that:
- `v₁ = cyc 0` is an attachment of `h` (`G.Adj h (cyc 0)`);
- `v₂ = cyc (m + 1)` is the next attachment of `h` (`G.Adj h (cyc (m + 1))`, with `2 ≤ m`
  and `m + 1 < L`, and `∀ k, 1 ≤ k ≤ m → ¬ G.Adj h (cyc k)`);
- `u₁ = cyc 1`, `w₁ = cyc m`, and `G.Adj u₁ w₁`.

Let `V_att := {k : Fin L | G.Adj h (cyc k)}`, `W := V_att.image cPred`, and `U := V_att.image cSucc`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`no_edge_to_other_W_of_pred_adj_w1`:**
   *Pure longest-cycle surgery (no `α` bound required!)*:
   For any `1 ≤ p < m` with `G.Adj (cyc p) (cyc m)` (`xₖ ~ w₁`) and any attachment
   `q ∈ V_att` with `q ≠ ⟨m + 1, _⟩`, **`¬ G.Adj (cyc (p + 1)) (cyc (cPred q))`**.
   - Case A (`q = 0`): explicit `(L + 1)`-cycle `[h, 0..p, m..(p+1), (L-1)..(m+1)]`.
   - Case B (`m + 1 < q`): explicit `(L + 1)`-cycle `[h, (m+1)..(q-1), (p+1)..m, p..0, (L-1)..q]`.
2. **`adj_w1_of_u1_adj_w1` (`L4(4)`, first half):**
   If `∀ S, G.IsIndepSet S → S.card ≤ V_att.card + 1` and `G.Adj (cyc 1) (cyc m)`,
   then **`∀ k, 1 ≤ k < m → G.Adj (cyc k) (cyc m)`** (every vertex of `C[u₁, w₁)` is adj to `w₁`).
3. **`no_edge_inner_to_other_W`:**
   Every inner vertex `cyc k` (`2 ≤ k < m`) has **no edge to `W \ {w₁}`**.
4. **`inner_is_clique_of_u1_adj_w1` (`L4(5)`):**
   Every two distinct inner vertices `cyc i, cyc j` (`2 ≤ i, j < m`, `i ≠ j`) are **adjacent**!
   (Proof: otherwise `{cyc i, cyc j, h} ∪ (W \ {w₁})` is an independent set of size `V_att.card + 2`!)
5. **`adj_u1_of_u1_adj_w1` (`L4(4)`, second half):**
   Mirror via `revCycle`: every vertex of `C(u₁, w₁]` is **adjacent to `u₁`**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma4

open ProofGen.Conjecture199.BJLemma1

variable {V : Type*}

/-- Helper: Case A (`q = 0`) of the longest-cycle surgery for `p` with `cyc p ~ cyc m`.
Explicit `(L + 1)`-cycle: `[h, 0..p, m..(p+1), (L-1)..(m+1)]`. -/
private lemma no_edge_to_w_last_of_pred_adj_w1 {G : SimpleGraph V} {L m p : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (hp_ge : 1 ≤ p) (hp_lt : p < m)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hpm : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨m, by omega⟩))
    (hbad : G.Adj (cyc ⟨p + 1, by omega⟩) (cyc ⟨L - 1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val ≤ p + 1 then cyc ⟨k.val - 1, by omega⟩
    else if hk2 : k.val ≤ m + 1 then cyc ⟨m + p + 2 - k.val, by omega⟩
    else cyc ⟨L + m + 1 - k.val, by have := k.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dif_pos ha0, dif_neg hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out _)
    · simp only [cyc', dif_neg ha0, dif_pos hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out _)
    · by_cases ha1 : a.val ≤ p + 1 <;> by_cases hb1 : b.val ≤ p + 1
      · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_pos hb1] at hab
        have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
      · by_cases hb2 : b.val ≤ m + 1
        · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
      · by_cases ha2 : a.val ≤ m + 1
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos ha2, dif_neg hb0, dif_pos hb1] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg hb0, dif_pos hb1] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
      · by_cases ha2 : a.val ≤ m + 1 <;> by_cases hb2 : b.val ≤ m + 1
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos ha2,
            dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_pos ha2,
            dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg ha2,
            dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · simp only [cyc', dif_neg ha0, dif_neg ha1, dif_neg ha2,
            dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dif_pos hk0, dif_neg (by omega : ¬ (1 : ℕ) = 0), dif_pos (by omega : 1 ≤ p + 1)]
      exact hv1
    · by_cases hk1_lt : k.val < p + 1
      · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnext]
        simp only [cyc', dif_neg hk0, dif_pos (by omega : k.val ≤ p + 1),
          dif_neg (by omega : ¬ k.val + 1 = 0), dif_pos (by omega : k.val + 1 ≤ p + 1)]
        have hstep := hadj ⟨k.val - 1, by omega⟩
        have hc : cSucc (⟨k.val - 1, by omega⟩ : Fin L) = ⟨k.val + 1 - 1, by omega⟩ :=
          Fin.ext (by change (k.val - 1 + 1) % L = k.val + 1 - 1; rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt (by omega)]; omega)
        rwa [hc] at hstep
      · by_cases hk1_eq : k.val = p + 1
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dif_neg hk0, dif_pos (by omega : k.val ≤ p + 1),
            dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 ≤ p + 1),
            dif_pos (by omega : k.val + 1 ≤ m + 1)]
          rw [show (⟨k.val - 1, by omega⟩ : Fin L) = ⟨p, by omega⟩ from Fin.ext (by simp only; omega),
              show (⟨m + p + 2 - (k.val + 1), by omega⟩ : Fin L) = ⟨m, by omega⟩ from Fin.ext (by simp only; omega)]
          exact hpm
        · by_cases hk2_lt : k.val < m + 1
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ p + 1),
              dif_pos (by omega : k.val ≤ m + 1), dif_neg (by omega : ¬ k.val + 1 = 0),
              dif_neg (by omega : ¬ k.val + 1 ≤ p + 1), dif_pos (by omega : k.val + 1 ≤ m + 1)]
            have hstep := hadj ⟨m + p + 2 - (k.val + 1), by omega⟩
            have hc : cSucc (⟨m + p + 2 - (k.val + 1), by omega⟩ : Fin L) = ⟨m + p + 2 - k.val, by omega⟩ :=
              Fin.ext (by change (m + p + 2 - (k.val + 1) + 1) % L = m + p + 2 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rw [hc] at hstep
            exact hstep.symm
          · by_cases hk2_eq : k.val = m + 1
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]
              simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ p + 1),
                dif_pos (by omega : k.val ≤ m + 1), dif_neg (by omega : ¬ k.val + 1 = 0),
                dif_neg (by omega : ¬ k.val + 1 ≤ p + 1), dif_neg (by omega : ¬ k.val + 1 ≤ m + 1)]
              rw [show (⟨m + p + 2 - k.val, by omega⟩ : Fin L) = ⟨p + 1, by omega⟩ from Fin.ext (by simp only; omega),
                  show (⟨L + m + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
              exact hbad
            · by_cases hklast : k.val = L
              · have hnext : cSucc k = ⟨0, by omega⟩ :=
                  Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                rw [hnext]
                simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ p + 1),
                  dif_neg (by omega : ¬ k.val ≤ m + 1), dif_pos (rfl : (0 : ℕ) = 0)]
                rw [show (⟨L + m + 1 - k.val, by omega⟩ : Fin L) = ⟨m + 1, hm_lt⟩ from Fin.ext (by simp only; omega)]
                exact hv2.symm
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]
                simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ p + 1),
                  dif_neg (by omega : ¬ k.val ≤ m + 1), dif_neg (by omega : ¬ k.val + 1 = 0),
                  dif_neg (by omega : ¬ k.val + 1 ≤ p + 1), dif_neg (by omega : ¬ k.val + 1 ≤ m + 1)]
                have hstep := hadj ⟨L + m + 1 - (k.val + 1), by omega⟩
                have hc : cSucc (⟨L + m + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + m + 1 - k.val, by omega⟩ :=
                  Fin.ext (by change (L + m + 1 - (k.val + 1) + 1) % L = L + m + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hc] at hstep
                exact hstep.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- Helper: Case B (`m + 1 < q < L - 1`) of the longest-cycle surgery for `p` with `cyc p ~ cyc m`.
Explicit `(L + 1)`-cycle: `[h, (m+1)..(q-1), (p+1)..m, p..0, (L-1)..q]`. -/
private lemma no_edge_to_w_mid_of_pred_adj_w1 {G : SimpleGraph V} {L m p q : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hq_gt : m + 2 < q) (hq_lt : q < L)
    (hp_ge : 1 ≤ p) (hp_lt : p < m)
    (hv2 : G.Adj h (cyc ⟨m + 1, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, hq_lt⟩))
    (hpm : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨m, by omega⟩))
    (hbad : G.Adj (cyc ⟨p + 1, by omega⟩) (cyc ⟨q - 1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val ≤ q - m - 1 then cyc ⟨m + k.val, by omega⟩
    else if hk2 : k.val ≤ q - p - 1 then cyc ⟨p + 1 + k.val - (q - m), by omega⟩
    else if hk3 : k.val ≤ q then cyc ⟨q - k.val, by omega⟩
    else cyc ⟨L + q - k.val, by have := k.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dif_pos ha0, dif_neg hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out _)
    · simp only [cyc', dif_neg ha0, dif_pos hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out _)
    · simp only [cyc', dif_neg ha0, dif_neg hb0] at hab
      split_ifs at hab <;>
        (have := congrArg Fin.val (hinj hab); simp at this; first | exact Fin.ext (by omega) | omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]
      simp only [cyc', dif_pos hk0, dif_neg (by omega : ¬ (1 : ℕ) = 0),
        dif_pos (by omega : 1 ≤ q - m - 1)]
      exact hv2
    · by_cases hk1_lt : k.val < q - m - 1
      · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnext]
        simp only [cyc', dif_neg hk0, dif_pos (by omega : k.val ≤ q - m - 1),
          dif_neg (by omega : ¬ k.val + 1 = 0), dif_pos (by omega : k.val + 1 ≤ q - m - 1)]
        have hstep := hadj ⟨m + k.val, by omega⟩
        have hc : cSucc (⟨m + k.val, by omega⟩ : Fin L) = ⟨m + (k.val + 1), by omega⟩ :=
          Fin.ext (by change (m + k.val + 1) % L = m + (k.val + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rwa [hc] at hstep
      · by_cases hk1_eq : k.val = q - m - 1
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]
          simp only [cyc', dif_neg hk0, dif_pos (by omega : k.val ≤ q - m - 1),
            dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1),
            dif_pos (by omega : k.val + 1 ≤ q - p - 1)]
          rw [show (⟨m + k.val, by omega⟩ : Fin L) = ⟨q - 1, by omega⟩ from Fin.ext (by simp only; omega),
              show (⟨p + 1 + (k.val + 1) - (q - m), by omega⟩ : Fin L) = ⟨p + 1, by omega⟩ from Fin.ext (by simp only; omega)]
          exact hbad.symm
        · by_cases hk2_lt : k.val < q - p - 1
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]
            simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
              dif_pos (by omega : k.val ≤ q - p - 1), dif_neg (by omega : ¬ k.val + 1 = 0),
              dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1), dif_pos (by omega : k.val + 1 ≤ q - p - 1)]
            have hstep := hadj ⟨p + 1 + k.val - (q - m), by omega⟩
            have hc : cSucc (⟨p + 1 + k.val - (q - m), by omega⟩ : Fin L) = ⟨p + 1 + (k.val + 1) - (q - m), by omega⟩ :=
              Fin.ext (by change (p + 1 + k.val - (q - m) + 1) % L = p + 1 + (k.val + 1) - (q - m); rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rwa [hc] at hstep
          · by_cases hk2_eq : k.val = q - p - 1
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]
              simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
                dif_pos (by omega : k.val ≤ q - p - 1), dif_neg (by omega : ¬ k.val + 1 = 0),
                dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1), dif_neg (by omega : ¬ k.val + 1 ≤ q - p - 1),
                dif_pos (by omega : k.val + 1 ≤ q)]
              rw [show (⟨p + 1 + k.val - (q - m), by omega⟩ : Fin L) = ⟨m, by omega⟩ from Fin.ext (by simp only; omega),
                  show (⟨q - (k.val + 1), by omega⟩ : Fin L) = ⟨p, by omega⟩ from Fin.ext (by simp only; omega)]
              exact hpm.symm
            · by_cases hk3_lt : k.val < q
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]
                simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
                  dif_neg (by omega : ¬ k.val ≤ q - p - 1), dif_pos (by omega : k.val ≤ q),
                  dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1),
                  dif_neg (by omega : ¬ k.val + 1 ≤ q - p - 1), dif_pos (by omega : k.val + 1 ≤ q)]
                have hstep := hadj ⟨q - (k.val + 1), by omega⟩
                have hc : cSucc (⟨q - (k.val + 1), by omega⟩ : Fin L) = ⟨q - k.val, by omega⟩ :=
                  Fin.ext (by change (q - (k.val + 1) + 1) % L = q - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hc] at hstep
                exact hstep.symm
              · by_cases hk3_eq : k.val = q
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]
                  simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
                    dif_neg (by omega : ¬ k.val ≤ q - p - 1), dif_pos (by omega : k.val ≤ q),
                    dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1),
                    dif_neg (by omega : ¬ k.val + 1 ≤ q - p - 1), dif_neg (by omega : ¬ k.val + 1 ≤ q)]
                  have hstep := hadj ⟨L - 1, by omega⟩
                  have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
                    Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
                  rw [hc] at hstep
                  rw [show (⟨q - k.val, by omega⟩ : Fin L) = ⟨0, by omega⟩ from Fin.ext (by simp only; omega),
                      show (⟨L + q - (k.val + 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
                  exact hstep.symm
                · by_cases hklast : k.val = L
                  · have hnext : cSucc k = ⟨0, by omega⟩ :=
                      Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                    rw [hnext]
                    simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
                      dif_neg (by omega : ¬ k.val ≤ q - p - 1), dif_neg (by omega : ¬ k.val ≤ q),
                      dif_pos (rfl : (0 : ℕ) = 0)]
                    rw [show (⟨L + q - k.val, by omega⟩ : Fin L) = ⟨q, hq_lt⟩ from Fin.ext (by simp only; omega)]
                    exact hvq.symm
                  · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                    rw [hnext]
                    simp only [cyc', dif_neg hk0, dif_neg (by omega : ¬ k.val ≤ q - m - 1),
                      dif_neg (by omega : ¬ k.val ≤ q - p - 1), dif_neg (by omega : ¬ k.val ≤ q),
                      dif_neg (by omega : ¬ k.val + 1 = 0), dif_neg (by omega : ¬ k.val + 1 ≤ q - m - 1),
                      dif_neg (by omega : ¬ k.val + 1 ≤ q - p - 1), dif_neg (by omega : ¬ k.val + 1 ≤ q)]
                    have hstep := hadj ⟨L + q - (k.val + 1), by omega⟩
                    have hc : cSucc (⟨L + q - (k.val + 1), by omega⟩ : Fin L) = ⟨L + q - k.val, by omega⟩ :=
                      Fin.ext (by change (L + q - (k.val + 1) + 1) % L = L + q - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                    rw [hc] at hstep
                    exact hstep.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Theorem A (Pure Longest-Cycle Lemma for BJ Lemma 4):**
On a longest cycle `cyc` with `v₁ = cyc 0`, `v₂ = cyc (m + 1)` consecutive attachments of `h`,
and `1 ≤ p < m` with `G.Adj (cyc p) (cyc m)`: for **every** attachment `q` of `h` with
`q ≠ v₂`, **`¬ G.Adj (cyc (p + 1)) (cyc (cPred q))`**. -/
theorem no_edge_to_other_W_of_pred_adj_w1 {G : SimpleGraph V} {L m p : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (hp_ge : 1 ≤ p) (hp_lt : p < m)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hpm : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨m, by omega⟩))
    {q : Fin L} (hq_adj : G.Adj h (cyc q)) (hq_ne : q ≠ ⟨m + 1, hm_lt⟩) :
    ¬ G.Adj (cyc ⟨p + 1, by omega⟩) (cyc (cPred q)) := by
  intro hbad
  have hqL := q.isLt
  by_cases hq0 : q.val = 0
  · have hcpred : cPred q = ⟨L - 1, by omega⟩ := Fin.ext (by
      change (q.val + L - 1) % L = L - 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    rw [hcpred] at hbad
    exact no_edge_to_w_last_of_pred_adj_w1 hmax hh_out hm_ge hm_lt hp_ge hp_lt hv1 hv2 hpm hbad
  · have hq_gt_m1 : m + 1 < q.val := by
      by_contra hle
      have : q.val ≤ m := by
        have hne_val : q.val ≠ m + 1 := fun heq => hq_ne (Fin.ext heq)
        omega
      exact hnone q (by omega) this hq_adj
    have hq_gt_m2 : m + 2 < q.val := by
      by_contra hle
      have hq_eq : q = cSucc ⟨m + 1, hm_lt⟩ := Fin.ext (by
        change q.val = (m + 1 + 1) % L; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact no_consec_attach_of_longest hmax hh_out hv2 (hq_eq ▸ hq_adj)
    have hcpred : cPred q = ⟨q.val - 1, by omega⟩ := Fin.ext (by
      change (q.val + L - 1) % L = q.val - 1
      rw [show q.val + L - 1 = (q.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
    rw [hcpred] at hbad
    exact no_edge_to_w_mid_of_pred_adj_w1 hmax hh_out hm_ge hq_gt_m2 hqL hp_ge hp_lt hv2 hq_adj hpm hbad

/-- **`W` is independent together with `h` (`|insert h W| = |V_att| + 1`).** -/
lemma indep_insert_h_W [DecidableEq V] {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k)) :
    let W := V_att.image (fun k => cyc (cPred k))
    G.IsIndepSet ((insert h W : Finset V) : Set V) ∧ (insert h W).card = V_att.card + 1 := by
  intro W
  have hinj := hmax.1.2.1
  have hW_card : W.card = V_att.card :=
    Finset.card_image_of_injective V_att (fun a b hab => by
      have := hinj hab
      have := congrArg cSucc this
      simpa only [cSucc_cPred] using this)
  have hh_notW : h ∉ W := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hh_out (cPred k) hk
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hh_notW, hW_card]⟩
  intro x hx y hy hne hadj
  rcases Finset.mem_insert.mp hx with rfl | hxW
  · rcases Finset.mem_insert.mp hy with rfl | hyW
    · exact hne rfl
    · obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.mp hyW
      have hk_adj : G.Adj x (cyc k) := (hV_att k).mp hkV
      exact no_consec_attach_of_longest hmax hh_out hadj (by rwa [cSucc_cPred])
  · rcases Finset.mem_insert.mp hy with rfl | hyW
    · obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.mp hxW
      have hk_adj : G.Adj y (cyc k) := (hV_att k).mp hkV
      exact no_consec_attach_of_longest hmax hh_out hadj.symm (by rwa [cSucc_cPred])
    · obtain ⟨i, hiV, rfl⟩ := Finset.mem_image.mp hxW
      obtain ⟨j, hjV, rfl⟩ := Finset.mem_image.mp hyW
      have hij : i ≠ j := fun heq => hne (congrArg (fun k => cyc (cPred k)) heq)
      exact no_edge_between_preds_of_longest hmax hh_out hij
        ((hV_att i).mp hiV) ((hV_att j).mp hjV) hadj

/-- **Bigalke–Jung Lemma 4(4), First Half (`∀ k ∈ [1, m), cyc k ~ w₁`):**
If `G` has `α(G) ≤ |V_att| + 1` and `G.Adj u₁ w₁`, then every vertex of `C[u₁, w₁)`
is adjacent to `w₁`! -/
theorem adj_w1_of_u1_adj_w1 [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hu1w1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨m, by omega⟩)) :
    ∀ k : ℕ, 1 ≤ k → (hk : k < m) → G.Adj (cyc ⟨k, by omega⟩) (cyc ⟨m, by omega⟩) := by
  let W := V_att.image (fun k => cyc (cPred k))
  obtain ⟨hW_ind, hW_card⟩ := indep_insert_h_W hmax hh_out V_att hV_att
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ p ih =>
    by_cases hp0 : p = 0
    · subst hp0; exact hu1w1
    · have hpm : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨m, by omega⟩) := ih (by omega) (by omega)
      by_contra hnot
      let x := cyc ⟨p + 1, by omega⟩
      have hx_not : x ∉ insert h W := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hxW
        · exact hh_out ⟨p + 1, by omega⟩ heq
        · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hxW
          have hcpred_eq : cPred q = ⟨p + 1, by omega⟩ := hmax.1.2.1 hqeq
          have hq_eq : q = ⟨p + 2, by omega⟩ := by
            have := congrArg cSucc hcpred_eq
            rw [cSucc_cPred] at this
            rw [this]
            exact Fin.ext (by change (p + 1 + 1) % L = p + 2; rw [Nat.mod_eq_of_lt (by omega)])
          have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
          by_cases hp2 : p + 2 = m + 1
          · omega
          · exact hnone q (by rw [hq_eq]; simp) (by rw [hq_eq]; simp; omega) hq_adj
      have hx_ind : G.IsIndepSet ((insert x (insert h W) : Finset V) : Set V) := by
        intro a ha b hb hne hadj
        rcases Finset.mem_insert.mp ha with rfl | haW
        · rcases Finset.mem_insert.mp hb with rfl | hbW
          · exact hne rfl
          · rcases Finset.mem_insert.mp hbW with rfl | hbW'
            · exact hnone ⟨p + 1, by omega⟩ (by simp only; omega) (by simp only; omega) hadj.symm
            · obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hbW'
              by_cases hqv2 : q = ⟨m + 1, hm_lt⟩
              · subst hqv2
                have hcpred : cPred ⟨m + 1, hm_lt⟩ = ⟨m, by omega⟩ := Fin.ext (by
                  change (m + 1 + L - 1) % L = m
                  rw [show m + 1 + L - 1 = m + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)])
                rw [hcpred] at hadj
                exact hnot hadj
              · exact no_edge_to_other_W_of_pred_adj_w1 hmax hh_out hm_ge hm_lt
                  (by omega) (by omega) hv1 hv2 hnone hpm ((hV_att q).mp hqV) hqv2 hadj
        · rcases Finset.mem_insert.mp hb with rfl | hbW
          · rcases Finset.mem_insert.mp haW with rfl | haW'
            · exact hnone ⟨p + 1, by omega⟩ (by simp only; omega) (by simp only; omega) hadj
            · obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp haW'
              by_cases hqv2 : q = ⟨m + 1, hm_lt⟩
              · subst hqv2
                have hcpred : cPred ⟨m + 1, hm_lt⟩ = ⟨m, by omega⟩ := Fin.ext (by
                  change (m + 1 + L - 1) % L = m
                  rw [show m + 1 + L - 1 = m + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)])
                rw [hcpred] at hadj
                exact hnot hadj.symm
              · exact no_edge_to_other_W_of_pred_adj_w1 hmax hh_out hm_ge hm_lt
                  (by omega) (by omega) hv1 hv2 hnone hpm ((hV_att q).mp hqV) hqv2 hadj.symm
          · exact hW_ind haW hbW hne hadj
      have hle := halpha (insert x (insert h W)) hx_ind
      rw [Finset.card_insert_of_notMem hx_not, hW_card] at hle
      omega

/-- **Bigalke–Jung Lemma 4(5) (`C(u₁, w₁)` is a Clique!):**
Under the hypotheses of Lemma 4(4), any two distinct vertices `cyc i, cyc j` strictly
between `u₁` and `w₁` (`2 ≤ i, j < m`, `i ≠ j`) are **adjacent**! -/
theorem inner_is_clique_of_u1_adj_w1 [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hu1w1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨m, by omega⟩))
    {i j : ℕ} (hi2 : 2 ≤ i) (him : i < m) (hj2 : 2 ≤ j) (hjm : j < m) (hij : i ≠ j) :
    G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩) := by
  have hall := adj_w1_of_u1_adj_w1 hmax hh_out hm_ge hm_lt V_att hV_att halpha hv1 hv2 hnone hu1w1
  by_contra hnot
  let V' := V_att.erase ⟨m + 1, hm_lt⟩
  let W' := V'.image (fun k => cyc (cPred k))
  let xi := cyc ⟨i, by omega⟩
  let xj := cyc ⟨j, by omega⟩
  have hv2_mem : (⟨m + 1, hm_lt⟩ : Fin L) ∈ V_att := (hV_att _).mpr hv2
  have hinj := hmax.1.2.1
  have hW'_card : W'.card = V_att.card - 1 := by
    rw [Finset.card_image_of_injective V' (fun a b hab => by
      have := congrArg cSucc (hinj hab); simpa only [cSucc_cPred] using this)]
    exact Finset.card_erase_of_mem hv2_mem
  have hV_pos : 1 ≤ V_att.card := Finset.card_pos.mpr ⟨_, hv2_mem⟩
  have hno_W' : ∀ (t : ℕ), 2 ≤ t → (htm : t < m) → ∀ w ∈ W', ¬ G.Adj (cyc ⟨t, by omega⟩) w := by
    intro t ht2 htm w hw
    obtain ⟨q, hqV', rfl⟩ := Finset.mem_image.mp hw
    have hq_ne : q ≠ ⟨m + 1, hm_lt⟩ := (Finset.mem_erase.mp hqV').1
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp (Finset.mem_erase.mp hqV').2
    have hpred : G.Adj (cyc ⟨t - 1, by omega⟩) (cyc ⟨m, by omega⟩) := hall (t - 1) (by omega) (by omega)
    have hstep := no_edge_to_other_W_of_pred_adj_w1 hmax hh_out hm_ge hm_lt
      (by omega : 1 ≤ t - 1) (by omega : t - 1 < m) hv1 hv2 hnone hpred hq_adj hq_ne
    rwa [show (⟨t - 1 + 1, by omega⟩ : Fin L) = ⟨t, by omega⟩ from Fin.ext (by simp only; omega)] at hstep
  have hnot_in_W' : ∀ (t : ℕ), 2 ≤ t → (htm : t < m) → cyc ⟨t, by omega⟩ ∉ insert h W' := by
    intro t ht2 htm hmem
    rcases Finset.mem_insert.mp hmem with heq | hw
    · exact hh_out _ heq
    · obtain ⟨q, hqV', hqeq⟩ := Finset.mem_image.mp hw
      have hq_ne : q ≠ ⟨m + 1, hm_lt⟩ := (Finset.mem_erase.mp hqV').1
      have hcpred_eq : cPred q = ⟨t, by omega⟩ := hinj hqeq
      have hq_eq : q = ⟨t + 1, by omega⟩ := by
        have := congrArg cSucc hcpred_eq
        rw [cSucc_cPred] at this
        rw [this]
        exact Fin.ext (by change (t + 1) % L = t + 1; rw [Nat.mod_eq_of_lt (by omega)])
      by_cases ht1 : t + 1 = m + 1
      · exact hq_ne (by rw [hq_eq]; exact Fin.ext (by simp [ht1]))
      · exact hnone q (by rw [hq_eq]; simp) (by rw [hq_eq]; simp; omega)
          ((hV_att q).mp (Finset.mem_erase.mp hqV').2)
  have hxi_not : xi ∉ insert h W' := hnot_in_W' i hi2 him
  have hxj_not : xj ∉ insert xi (insert h W') := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact hij (congrArg Fin.val (hinj heq)).symm
    · exact hnot_in_W' j hj2 hjm hmem'
  obtain ⟨hW_ind, _⟩ := indep_insert_h_W hmax hh_out V_att hV_att
  have hW'_sub : insert h W' ⊆ insert h (V_att.image (fun k => cyc (cPred k))) :=
    Finset.insert_subset_insert h (Finset.image_subset_image (Finset.erase_subset _ _))
  have hh_notW' : h ∉ W' := fun hm => by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm; exact hh_out _ hq
  have hind : G.IsIndepSet ((insert xj (insert xi (insert h W')) : Finset V) : Set V) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact hne rfl
      · rcases Finset.mem_insert.mp hb1 with rfl | hb2
        · exact hnot hadj.symm
        · rcases Finset.mem_insert.mp hb2 with rfl | hb3
          · exact hnone ⟨j, by omega⟩ (by simp only; omega) (by simp only; omega) hadj.symm
          · exact hno_W' j hj2 hjm b hb3 hadj
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hnot hadj
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hne rfl
          · rcases Finset.mem_insert.mp hb2 with rfl | hb3
            · exact hnone ⟨i, by omega⟩ (by simp only; omega) (by simp only; omega) hadj.symm
            · exact hno_W' i hi2 him b hb3 hadj
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · rcases Finset.mem_insert.mp ha2 with rfl | ha3
          · exact hnone ⟨j, by omega⟩ (by simp only; omega) (by simp only; omega) hadj
          · exact hno_W' j hj2 hjm a ha3 hadj.symm
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · rcases Finset.mem_insert.mp ha2 with rfl | ha3
            · exact hnone ⟨i, by omega⟩ (by simp only; omega) (by simp only; omega) hadj
            · exact hno_W' i hi2 him a ha3 hadj.symm
          · exact hW_ind (hW'_sub ha2) (hW'_sub hb2) hne hadj
  have hle := halpha (insert xj (insert xi (insert h W'))) hind
  rw [Finset.card_insert_of_notMem hxj_not, Finset.card_insert_of_notMem hxi_not,
      Finset.card_insert_of_notMem hh_notW', hW'_card] at hle
  omega

/-- **Bigalke–Jung Lemma 4(4), Second Half (`∀ k ∈ (1, m], u₁ ~ cyc k`):**
Mirror image of `adj_w1_of_u1_adj_w1` via reversing the cycle orientation! -/
theorem adj_u1_of_u1_adj_w1 [DecidableEq V] {G : SimpleGraph V} {L m : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 2 ≤ m) (hm_lt : m + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hu1w1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨m, by omega⟩)) :
    ∀ k : ℕ, 1 < k → (hkm : k ≤ m) → G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, by omega⟩) := by
  -- Reverse `cyc` and shift by `L - 1 - (m + 1)` so `v₂` becomes `0`, `w₁` becomes `1`,
  -- `u₁` becomes `m`, and `v₁` becomes `m + 1`!
  let s : ℕ := L - 1 - (m + 1)
  let phi : Fin L → Fin L := fun i => ⟨(m + 1 + L - i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hphi_inj : Function.Injective phi := by
    intro a b hab
    have hval : (m + 1 + L - a.val) % L = (m + 1 + L - b.val) % L := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val ≤ m + 1 <;> by_cases h2 : b.val ≤ m + 1
    · rw [show m + 1 + L - a.val = (m + 1 - a.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega),
          show m + 1 + L - b.val = (m + 1 - b.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [show m + 1 + L - a.val = (m + 1 - a.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega),
          show m + 1 + L - b.val = (m + 1 - b.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hphi_inv : ∀ i : Fin L, phi (phi i) = i := by
    intro i; have hi := i.isLt
    apply Fin.ext
    change (m + 1 + L - (m + 1 + L - i.val) % L) % L = i.val
    by_cases hle : i.val ≤ m + 1
    · rw [show m + 1 + L - i.val = (m + 1 - i.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m + 1 - i.val < L),
          show m + 1 + L - (m + 1 - i.val) = i.val + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_of_lt (by omega : m + 1 + L - i.val < L),
          show m + 1 + L - (m + 1 + L - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]
  let cycR : Fin L → V := fun i => cyc (phi i)
  have hcycR : IsCycleEmb G L cycR := by
    refine ⟨hmax.1.1, hmax.1.2.1.comp hphi_inj, fun i => ?_⟩
    have hi := i.isLt
    have hnext : cSucc (phi (cSucc i)) = phi i := by
      apply Fin.ext
      change ((m + 1 + L - (i.val + 1) % L) % L + 1) % L = (m + 1 + L - i.val) % L
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
        congr 1; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_add_mod,
            show m + 1 + L + 1 = (m + 1 + L - i.val) + L by omega, Nat.add_mod_right]
    dsimp only [cycR]
    rw [← hnext]
    exact (hmax.1.2.2 _).symm
  have hmaxR : IsLongestCycle G L cycR := ⟨hcycR, hmax.2⟩
  let V_attR : Finset (Fin L) := V_att.image phi
  have hVR_card : V_attR.card = V_att.card := Finset.card_image_of_injective V_att hphi_inj
  have hVR_iff : ∀ k : Fin L, k ∈ V_attR ↔ G.Adj h (cycR k) := by
    intro k; constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      dsimp only [cycR]; rw [hphi_inv]; exact (hV_att j).mp hj
    · intro hadj
      have hmem : phi k ∈ V_att := (hV_att _).mpr hadj
      exact Finset.mem_image.mpr ⟨phi k, hmem, hphi_inv k⟩
  have hphi_le : ∀ (t : ℕ), (ht : t ≤ m + 1) → phi ⟨t, by omega⟩ = ⟨m + 1 - t, by omega⟩ := by
    intro t ht; apply Fin.ext
    change (m + 1 + L - t) % L = m + 1 - t
    rw [show m + 1 + L - t = (m + 1 - t) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hv1R : G.Adj h (cycR ⟨0, by omega⟩) := by
    dsimp only [cycR]; rw [hphi_le 0 (by omega)]; exact hv2
  have hv2R : G.Adj h (cycR ⟨m + 1, hm_lt⟩) := by
    dsimp only [cycR]; rw [hphi_le (m + 1) (by omega)]
    rwa [show (⟨m + 1 - (m + 1), by omega⟩ : Fin L) = ⟨0, by omega⟩ from Fin.ext (by simp only; omega)]
  have hnoneR : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cycR k) := by
    intro k hk1 hkm
    dsimp only [cycR]; rw [hphi_le k.val (by omega)]
    exact hnone ⟨m + 1 - k.val, by omega⟩ (by simp only; omega) (by simp only; omega)
  have hu1w1R : G.Adj (cycR ⟨1, by omega⟩) (cycR ⟨m, by omega⟩) := by
    dsimp only [cycR]; rw [hphi_le 1 (by omega), hphi_le m (by omega)]
    rw [show (⟨m + 1 - 1, by omega⟩ : Fin L) = ⟨m, by omega⟩ from Fin.ext (by simp only; omega),
        show (⟨m + 1 - m, by omega⟩ : Fin L) = ⟨1, by omega⟩ from Fin.ext (by simp only; omega)]
    exact hu1w1.symm
  have hallR := adj_w1_of_u1_adj_w1 hmaxR (fun k => hh_out _) hm_ge hm_lt V_attR hVR_iff
    (by rwa [hVR_card]) hv1R hv2R hnoneR hu1w1R
  intro k hk1 hkm
  have hres := hallR (m + 1 - k) (by omega) (by omega)
  dsimp only [cycR] at hres
  rw [hphi_le (m + 1 - k) (by omega), hphi_le m (by omega)] at hres
  rw [show (⟨m + 1 - (m + 1 - k), by omega⟩ : Fin L) = ⟨k, by omega⟩ from Fin.ext (by simp only; omega),
      show (⟨m + 1 - m, by omega⟩ : Fin L) = ⟨1, by omega⟩ from Fin.ext (by simp only; omega)] at hres
  exact hres.symm

end ProofGen.Conjecture199.BJLemma4