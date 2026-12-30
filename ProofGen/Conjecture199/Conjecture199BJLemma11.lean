import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4
import ProofGen.Conjecture199.Conjecture199BJLemma4_6
import ProofGen.Conjecture199.Conjecture199BJLemma10

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 11 & `Lᵣ`-Tail Clique (Module #34)

100% self-contained, unconditional Lean 4 formalization of **Bigalke–Jung (1979) Lemma 11**
(without even needing 1-toughness or `κ = r ≥ 3`!):

Let `cyc : Fin L → V` be a longest cycle with `h ∉ range cyc`, `V_att = {k | h ~ cyc k}`,
`v₁ = cyc 0`, `vᵣ = cyc vr` the **last** attachment before `0` (`∀ k, vr < k < L → ¬ h ~ cyc k`),
`u₁ = cyc 1`, `wᵣ = cyc (L - 1)`, and `α(G) ≤ |V_att| + 1`.

We prove unconditionally (zero `sorry`, zero custom axioms):
1. **`u1_adj_tail_of_u1_adj_Lr`:**
   If `G.Adj u₁ (cyc y)` for some `vr < y < L`, then **`∀ k, y ≤ k < L → G.Adj u₁ (cyc k)`**!
   (Induction using `BJLemma10.no_edge_ysucc_to_u_before_of_u1_adj` + `indep_insert_h_U`!)
2. **`u1_adj_wr_of_u1_adj_Lr` (`BJ Lemma 11`):**
   If `G.Adj u₁ (cyc y)` for some `vr < y < L`, then **`G.Adj u₁ (cyc (L - 1))`** (`u₁ ~ wᵣ`)!
3. **`no_edge_ysucc_to_other_W_of_u1_adj_Lr`** (`[propext, Quot.sound]`):
   If `G.Adj u₁ (cyc y)` with `vr < y`, `y + 1 < L`, and `q ∈ V_att` with `1 ≤ q ≤ vr`, then
   **`¬ G.Adj (cyc (y + 1)) (cyc (q - 1))`**!
   (Explicit `(L+1)`-cycle: `[h, 0, (L-1)..(y+1), (q-1)..1, y..q]`!)
4. **`tail_is_clique_of_u1_adj_Lr`:**
   Under `α(G) ≤ |V_att| + 1`, if `G.Adj u₁ (cyc y)` (`vr < y < L`), then every two distinct
   vertices `cyc i, cyc j` with `y < i, j < L` are **adjacent**!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma11

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4
open ProofGen.Conjecture199.BJLemma4_6
open ProofGen.Conjecture199.BJLemma10

variable {V : Type*}

/-- **Full `Lᵣ`-Tail Induction (`BJ Lemma 11` Strengthened):**
If `u₁ = cyc 1` is adjacent to `cyc y` in the last segment `Lᵣ = (vr, L)`, then `u₁`
is adjacent to **every** vertex `cyc k` with `y ≤ k < L`. -/
theorem u1_adj_tail_of_u1_adj_Lr [DecidableEq V] {G : SimpleGraph V} {L vr y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hvr_lt : vr < L) (hy_gt : vr < y) (hy_lt : y < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hlast : ∀ k : Fin L, vr < k.val → ¬ G.Adj h (cyc k))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, hy_lt⟩)) :
    ∀ k : ℕ, y ≤ k → (hk : k < L) → G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, hk⟩) := by
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  intro k hk_ge hk_lt
  induction k with
  | zero => omega
  | succ p ih =>
    by_cases hpy : p + 1 = y
    · simpa only [hpy] using hu1y
    · have hp_ge : y ≤ p := by omega
      have hp_lt : p < L := by omega
      have hu1p : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨p, hp_lt⟩) := ih hp_ge hp_lt
      by_contra hnot
      let z := cyc ⟨p + 1, hk_lt⟩
      have hz_not : z ∉ insert h U := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hzU
        · exact hh_out _ heq
        · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hzU
          have hc : cSucc q = ⟨p + 1, hk_lt⟩ := hmax.1.2.1 hqeq
          have hq_eq : q = ⟨p, hp_lt⟩ := by
            have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
            exact Fin.ext (by
              change (p + 1 + L - 1) % L = p
              rw [show p + 1 + L - 1 = p + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hp_lt])
          exact hlast q (by rw [hq_eq]; simp; omega) ((hV_att q).mp hqV)
      have hno_zU : ∀ u ∈ U, ¬ G.Adj z u := by
        intro u hu hzu
        obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
        have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
        have hq_le : q.val ≤ vr := by
          by_contra hgt; exact hlast q (by omega) hq_adj
        by_cases hq0 : q.val = 0
        · have hc : cSucc q = ⟨1, by omega⟩ := Fin.ext (by
            change (q.val + 1) % L = 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
          rw [hc] at hzu; exact hnot hzu.symm
        · have hq1_lt : q.val + 1 < L := by omega
          have hc : cSucc q = ⟨q.val + 1, hq1_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hq1_lt)
          rw [hc] at hzu
          exact no_edge_ysucc_to_u_before_of_u1_adj hmax hh_out
            (by omega : 1 ≤ q.val) (by omega : q.val < p) hk_lt hv1 hq_adj hu1p hzu
      have hz_no_h : ¬ G.Adj h z := hlast ⟨p + 1, hk_lt⟩ (by simp only; omega)
      have hind : G.IsIndepSet ((insert z (insert h U) : Finset V) : Set V) := by
        intro a ha b hb hne hadj
        rcases Finset.mem_insert.mp ha with rfl | haU
        · rcases Finset.mem_insert.mp hb with rfl | hbU
          · exact hne rfl
          · rcases Finset.mem_insert.mp hbU with rfl | hbU'
            · exact hz_no_h hadj.symm
            · exact hno_zU b hbU' hadj
        · rcases Finset.mem_insert.mp hb with rfl | hbU
          · rcases Finset.mem_insert.mp haU with rfl | haU'
            · exact hz_no_h hadj
            · exact hno_zU a haU' hadj.symm
          · exact hU_ind haU hbU hne hadj
      have hle := halpha (insert z (insert h U)) hind
      rw [Finset.card_insert_of_notMem hz_not, hU_card] at hle
      omega

/-- **Bigalke–Jung Lemma 11 (`u₁ ~ y ∈ Lᵣ ⇒ u₁ ~ wᵣ`):** -/
theorem u1_adj_wr_of_u1_adj_Lr [DecidableEq V] {G : SimpleGraph V} {L vr y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hvr_lt : vr < L) (hy_gt : vr < y) (hy_lt : y < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hlast : ∀ k : Fin L, vr < k.val → ¬ G.Adj h (cyc k))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, hy_lt⟩)) :
    G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨L - 1, by omega⟩) :=
  u1_adj_tail_of_u1_adj_Lr hmax hh_out hvr_lt hy_gt hy_lt V_att hV_att halpha hv1 hlast hu1y
    (L - 1) (by omega) (by omega)

/-- **Pure Longest-Cycle Surgery (`[propext, Quot.sound]`):**
If `u₁ = cyc 1` is adjacent to `cyc y` (`q < y`, `y + 1 < L`, `1 ≤ q`), and `h ~ cyc q`,
then **`¬ G.Adj (cyc (y + 1)) (cyc (q - 1))`**!
Explicit `(L + 1)`-cycle: `[h, 0, (L - 1)..(y + 1), (q - 1)..1, y..q]`. -/
theorem no_edge_ysucc_to_w_before_of_u1_adj {G : SimpleGraph V} {L q y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hq_ge : 2 ≤ q) (hq_lt : q < y) (hy_lt : y + 1 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, by omega⟩))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, by omega⟩)) :
    ¬ G.Adj (cyc ⟨y + 1, hy_lt⟩) (cyc ⟨q - 1, by omega⟩) := by
  intro hbad
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - y then cyc ⟨L + 1 - k.val, by omega⟩
    else if hk3 : k.val ≤ L - y + q - 1 then cyc ⟨q - (k.val - (L - y)), by omega⟩
    else cyc ⟨y + (L - y + q) - k.val, by have := k.isLt; omega⟩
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
        (have := congrArg Fin.val (hinj hab); simp only at this; first | exact Fin.ext (by omega) | omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k; have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]; simp only [cyc', dite_eq_left hk0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0)]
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
              dite_eq_left (by omega : k.val + 1 ≤ L - y + q - 1)]
            have ha : L + 1 - k.val = y + 1 := by omega
            have hb : q - (k.val + 1 - (L - y)) = q - 1 := by omega
            simpa only [ha, hb] using hbad
          · by_cases hk3_lt : k.val < L - y + q - 1
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                dite_eq_right (by omega : ¬ k.val ≤ L - y),
                dite_eq_left (by omega : k.val ≤ L - y + q - 1),
                dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y),
                dite_eq_left (by omega : k.val + 1 ≤ L - y + q - 1)]
              have hstep := hadj ⟨q - (k.val + 1 - (L - y)), by omega⟩
              have hc : cSucc (⟨q - (k.val + 1 - (L - y)), by omega⟩ : Fin L) =
                  ⟨q - (k.val - (L - y)), by omega⟩ :=
                Fin.ext (by
                  change (q - (k.val + 1 - (L - y)) + 1) % L = q - (k.val - (L - y))
                  rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rw [hc] at hstep; exact hstep.symm
            · by_cases hk3_eq : k.val = L - y + q - 1
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                  dite_eq_right (by omega : ¬ k.val ≤ L - y),
                  dite_eq_left (by omega : k.val ≤ L - y + q - 1),
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y + q - 1)]
                have ha : q - (k.val - (L - y)) = 1 := by omega
                have hb : y + (L - y + q) - (k.val + 1) = y := by omega
                simpa only [ha, hb] using hu1y
              · by_cases hklast : k.val = L
                · have hnext : cSucc k = ⟨0, by omega⟩ := Fin.ext (by
                    change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - y),
                    dite_eq_right (by omega : ¬ k.val ≤ L - y + q - 1),
                    dite_eq_left (rfl : (0 : ℕ) = 0)]
                  rw [show (⟨y + (L - y + q) - k.val, by omega⟩ : Fin L) = ⟨q, by omega⟩ from
                    Fin.ext (by simp only; omega)]
                  exact hvq.symm
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - y),
                    dite_eq_right (by omega : ¬ k.val ≤ L - y + q - 1),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - y + q - 1)]
                  have hstep := hadj ⟨y + (L - y + q) - (k.val + 1), by omega⟩
                  have hc : cSucc (⟨y + (L - y + q) - (k.val + 1), by omega⟩ : Fin L) =
                      ⟨y + (L - y + q) - k.val, by omega⟩ :=
                    Fin.ext (by
                      change (y + (L - y + q) - (k.val + 1) + 1) % L = y + (L - y + q) - k.val
                      rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [hc] at hstep; exact hstep.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **`Lᵣ`-Tail Clique Theorem:**
Under `α(G) ≤ |V_att| + 1`, if `u₁ ~ cyc y` (`vr < y < L`), then any two distinct
vertices `cyc i, cyc j` with `y < i, j < L` are **adjacent**! -/
theorem tail_is_clique_of_u1_adj_Lr [DecidableEq V] {G : SimpleGraph V} {L vr y : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hvr_lt : vr < L) (hy_gt : vr < y) (hy_lt : y < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hlast : ∀ k : Fin L, vr < k.val → ¬ G.Adj h (cyc k))
    (hu1y : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨y, hy_lt⟩))
    {i j : ℕ} (hi_gt : y < i) (hi_lt : i < L) (hj_gt : y < j) (hj_lt : j < L) (hij : i ≠ j) :
    G.Adj (cyc ⟨i, hi_lt⟩) (cyc ⟨j, hj_lt⟩) := by
  have htail := u1_adj_tail_of_u1_adj_Lr hmax hh_out hvr_lt hy_gt hy_lt V_att hV_att halpha
    hv1 hlast hu1y
  by_contra hnot
  let V' := V_att.erase ⟨0, by omega⟩
  let W' := V'.image (fun k => cyc (cPred k))
  let xi := cyc ⟨i, hi_lt⟩
  let xj := cyc ⟨j, hj_lt⟩
  have hv1_mem : (⟨0, by omega⟩ : Fin L) ∈ V_att := (hV_att _).mpr hv1
  have hinj := hmax.1.2.1
  have hW'_card : W'.card = V_att.card - 1 := by
    rw [Finset.card_image_of_injective V' (fun a b hab => by
      have := congrArg cSucc (hinj hab); simpa only [cSucc_cPred] using this)]
    exact Finset.card_erase_of_mem hv1_mem
  have hV_pos : 1 ≤ V_att.card := Finset.card_pos.mpr ⟨_, hv1_mem⟩
  have hno_W' : ∀ (t : ℕ), y < t → (htL : t < L) → ∀ w ∈ W', ¬ G.Adj (cyc ⟨t, htL⟩) w := by
    intro t ht_gt htL w hw
    obtain ⟨q, hqV', rfl⟩ := Finset.mem_image.mp hw
    have hq_ne0 : q ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hqV').1
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp (Finset.mem_erase.mp hqV').2
    have hq_le : q.val ≤ vr := by by_contra hgt; exact hlast q (by omega) hq_adj
    have hq_ge2 : 2 ≤ q.val := by
      have hq_ne0' : q.val ≠ 0 := fun h0 => hq_ne0 (Fin.ext h0)
      by_contra hlt
      have hq1 : q = cSucc ⟨0, by omega⟩ := Fin.ext (by
        change q.val = (0 + 1) % L; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      exact no_consec_attach_of_longest hmax hh_out hv1 (hq1 ▸ hq_adj)
    have hpred_eq : cPred q = ⟨q.val - 1, by omega⟩ := Fin.ext (by
      change (q.val + L - 1) % L = q.val - 1
      rw [show q.val + L - 1 = (q.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
    have hu1_prev : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨t - 1, by omega⟩) :=
      htail (t - 1) (by omega) (by omega)
    rw [hpred_eq]
    have hstep := no_edge_ysucc_to_w_before_of_u1_adj hmax hh_out hq_ge2
      (by omega : q.val < t - 1) (by omega : t - 1 + 1 < L) hv1 hq_adj hu1_prev
    simpa only [show t - 1 + 1 = t by omega] using hstep
  have hnot_in_W' : ∀ (t : ℕ), y < t → (htL : t < L) → cyc ⟨t, htL⟩ ∉ insert h W' := by
    intro t ht_gt htL hmem
    rcases Finset.mem_insert.mp hmem with heq | hw
    · exact hh_out _ heq
    · obtain ⟨q, hqV', hqeq⟩ := Finset.mem_image.mp hw
      have hq_ne0 : q ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hqV').1
      have hc : cPred q = ⟨t, htL⟩ := hinj hqeq
      have hq_eq : q = cSucc ⟨t, htL⟩ := by
        have := congrArg cSucc hc; rw [cSucc_cPred] at this; exact this
      by_cases htlast : t + 1 = L
      · have hq0 : q = ⟨0, by omega⟩ := by
          rw [hq_eq]; exact Fin.ext (by change (t + 1) % L = 0; rw [htlast, Nat.mod_self])
        exact hq_ne0 hq0
      · have hq_gt_vr : vr < q.val := by
          rw [hq_eq]; change vr < (t + 1) % L; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact hlast q hq_gt_vr ((hV_att q).mp (Finset.mem_erase.mp hqV').2)
  have hxi_not : xi ∉ insert h W' := hnot_in_W' i hi_gt hi_lt
  have hxj_not : xj ∉ insert xi (insert h W') := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact hij (congrArg Fin.val (hinj heq)).symm
    · exact hnot_in_W' j hj_gt hj_lt hmem'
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
          · exact hlast ⟨j, hj_lt⟩ (by simp only; omega) hadj.symm
          · exact hno_W' j hj_gt hj_lt b hb3 hadj
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hnot hadj
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hne rfl
          · rcases Finset.mem_insert.mp hb2 with rfl | hb3
            · exact hlast ⟨i, hi_lt⟩ (by simp only; omega) hadj.symm
            · exact hno_W' i hi_gt hi_lt b hb3 hadj
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · rcases Finset.mem_insert.mp ha2 with rfl | ha3
          · exact hlast ⟨j, hj_lt⟩ (by simp only; omega) hadj
          · exact hno_W' j hj_gt hj_lt a ha3 hadj.symm
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · rcases Finset.mem_insert.mp ha2 with rfl | ha3
            · exact hlast ⟨i, hi_lt⟩ (by simp only; omega) hadj
            · exact hno_W' i hi_gt hi_lt a ha3 hadj.symm
          · exact hW_ind (hW'_sub ha2) (hW'_sub hb2) hne hadj
  have hle := halpha (insert xj (insert xi (insert h W'))) hind
  rw [Finset.card_insert_of_notMem hxj_not, Finset.card_insert_of_notMem hxi_not,
      Finset.card_insert_of_notMem hh_notW', hW'_card] at hle
  omega

end ProofGen.Conjecture199.BJLemma11