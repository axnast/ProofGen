import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import ProofGen.Conjecture199.Conjecture199BJLemma1
import ProofGen.Conjecture199.Conjecture199BJLemma4

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) Lemma 4(6) (Module #26)

100% self-contained, unconditional Lean 4 formalization of **Bigalke–Jung (1979) Lemma 4(6)**:
Under the Lemma 4 hypotheses (`cyc : Fin L → V` longest cycle, `h ∉ range cyc`,
`v₁ = cyc 0`, `v₂ = cyc (m + 1)` consecutive attachments, `u₁ = cyc 1`, `w₁ = cyc m`,
`G.Adj u₁ w₁`, `α(G) ≤ |V_att| + 1`):

**No edge joins any inner vertex `x = cyc p` (`2 ≤ p < m`) to any vertex `y = cyc yv` in
`⋃_{j≥2} Lⱼ` (`m + 1 < yv < L`, `y ∉ V_att`, `y⁺ ∉ V_att`)!**

Proof structure (completely elementary — zero external citations):
Using the already-proved **Lemma 4(4)** & **Lemma 4(5)** (`Conjecture199BJLemma4.lean`),
the segment `[1..m]` admits three spanning paths:
- `u₁ → … → p`: `1, m, (m-1), …, (p+1), (p-1), …, 2, p` (uses `u₁ ~ w₁`, `w₁ ~ 2`, `L4(5)`)
- `p → … → m` (exits to `v₂`): `p, (p-1), …, 1, (p+1), …, m` (uses `L4(4)` `u₁ ~ p+1`)
- `p → … → 1` (exits to `v₁`): `p, (p+1), …, m, (p-1), …, 1` (uses `L4(4)` `w₁ ~ p-1`)

If `G.Adj (cyc p) (cyc yv)`, then `cyc (yv + 1)` has **NO edge to `U = V_att.image cSucc`**:
1. **`q = 0` (`u₁ = 1`):** explicit `(L+1)`-cycle `[h, 0, (L-1)..(yv+1), (1..p), yv..(m+1)]`.
2. **`m + 1 ≤ q < yv` (`uₜ = q + 1`):** explicit `(L+1)`-cycle
   `[h, 0, (L-1)..(yv+1), (q+1)..yv, (p..m), (m+1)..q]`.
3. **`yv + 1 < q < L` (`uₜ = q + 1`):** explicit `(L+1)`-cycle
   `[h, (m+1)..yv, (p..1), 0, (L-1)..(q+1), (yv+1)..q]`.
(Wait: note `q ≠ yv` and `q ≠ yv + 1` because `y, y⁺ ∉ V_att`!)

Hence `insert (cyc (yv + 1)) (insert h U)` is an independent set of size `|V_att| + 2`,
contradicting `α(G) ≤ |V_att| + 1`!

We also export the helper `no_edge_inner_to_w_other` (from `Conjecture199BJLemma4`)
so that combining both covers **every** vertex of `⋃_{j≥2} Lⱼ` including `wⱼ`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJLemma4_6

open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJLemma4

variable {V : Type*}

/-- Spanning permutation of `1..m` from `p` to `m`:
`p, p-1, …, 1, p+1, p+2, …, m`. -/
private def segPtoM (m p k : ℕ) : ℕ :=
  if k < p then p - k else k + 1

private lemma segPtoM_bounds {m p k : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) (hk : k < m) :
    1 ≤ segPtoM m p k ∧ segPtoM m p k ≤ m := by
  unfold segPtoM; split_ifs <;> omega

private lemma segPtoM_inj {m p k₁ k₂ : ℕ}
    (heq : segPtoM m p k₁ = segPtoM m p k₂) : k₁ = k₂ := by
  unfold segPtoM at heq; split_ifs at heq <;> omega

private lemma segPtoM_zero {m p : ℕ} (hp : 1 ≤ p) : segPtoM m p 0 = p := by
  unfold segPtoM; rw [if_pos (by omega)]; omega

private lemma segPtoM_last {m p : ℕ} (hpm : p < m) : segPtoM m p (m - 1) = m := by
  unfold segPtoM; rw [if_neg (by omega)]; omega

/-- Spanning permutation of `1..m` from `p` to `1`:
`p, p+1, …, m, p-1, p-2, …, 1`. -/
private def segPto1 (m p k : ℕ) : ℕ :=
  if k ≤ m - p then p + k else m - k

private lemma segPto1_bounds {m p k : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) (hk : k < m) :
    1 ≤ segPto1 m p k ∧ segPto1 m p k ≤ m := by
  unfold segPto1; split_ifs <;> omega

private lemma segPto1_inj {m p k₁ k₂ : ℕ} (hp2 : 2 ≤ p) (hpm : p < m)
    (hk1 : k₁ < m) (hk2 : k₂ < m)
    (heq : segPto1 m p k₁ = segPto1 m p k₂) : k₁ = k₂ := by
  unfold segPto1 at heq; split_ifs at heq <;> omega

private lemma segPto1_zero {m p : ℕ} (hpm : p < m) : segPto1 m p 0 = p := by
  unfold segPto1; rw [if_pos (by omega)]; omega

private lemma segPto1_last {m p : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) : segPto1 m p (m - 1) = 1 := by
  unfold segPto1; rw [if_neg (by omega)]; omega

/-- Spanning permutation of `1..m` from `1` to `p`:
`1, m, m-1, …, p+1, p-1, p-2, …, 2, p`. -/
private def seg1toP (m p k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k ≤ m - p then m + 1 - k
  else if k < m - 1 then m - k
  else p

private lemma seg1toP_bounds {m p k : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) (hk : k < m) :
    1 ≤ seg1toP m p k ∧ seg1toP m p k ≤ m := by
  unfold seg1toP; split_ifs <;> omega

private lemma seg1toP_inj {m p k₁ k₂ : ℕ} (hp2 : 2 ≤ p) (hpm : p < m)
    (hk1 : k₁ < m) (hk2 : k₂ < m)
    (heq : seg1toP m p k₁ = seg1toP m p k₂) : k₁ = k₂ := by
  unfold seg1toP at heq; split_ifs at heq <;> omega

private lemma seg1toP_zero (m p : ℕ) : seg1toP m p 0 = 1 := by
  unfold seg1toP; rw [if_pos rfl]

private lemma seg1toP_last {m p : ℕ} (hp2 : 2 ≤ p) (hpm : p < m) : seg1toP m p (m - 1) = p := by
  unfold seg1toP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Adjacency along `segPtoM` using `u₁ ~ p+1` (from Lemma 4(4)). -/
private lemma segPtoM_adj {G : SimpleGraph V} {L m p : ℕ} {cyc : Fin L → V}
    (hcyc : IsCycleEmb G L cyc)
    (hm_lt : m + 1 < L) (hp2 : 2 ≤ p) (hpm : p < m)
    (hu1_all : ∀ k : ℕ, 1 < k → (hkm : k ≤ m) → G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, by omega⟩))
    {k : ℕ} (hk : k + 1 < m) :
    G.Adj (cyc ⟨segPtoM m p k, by have := segPtoM_bounds hp2 hpm (by omega : k < m); omega⟩)
          (cyc ⟨segPtoM m p (k + 1), by have := segPtoM_bounds hp2 hpm (by omega : k + 1 < m); omega⟩) := by
  by_cases h1 : k + 1 < p
  · have ha : segPtoM m p k = p - k := by unfold segPtoM; exact if_pos (by omega)
    have hb : segPtoM m p (k + 1) = p - (k + 1) := by unfold segPtoM; exact if_pos h1
    have hstep := hcyc.2.2 ⟨p - (k + 1), by omega⟩
    have hc : cSucc (⟨p - (k + 1), by omega⟩ : Fin L) = ⟨p - k, by omega⟩ :=
      Fin.ext (by change (p - (k + 1) + 1) % L = p - k; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hc] at hstep
    simpa only [ha, hb] using hstep.symm
  · by_cases h2 : k < p
    · have hk_eq : k = p - 1 := by omega
      have ha : segPtoM m p k = 1 := by unfold segPtoM; rw [if_pos h2]; omega
      have hb : segPtoM m p (k + 1) = p + 1 := by unfold segPtoM; rw [if_neg (by omega)]; omega
      simpa only [ha, hb] using hu1_all (p + 1) (by omega) (by omega)
    · have ha : segPtoM m p k = k + 1 := by unfold segPtoM; exact if_neg h2
      have hb : segPtoM m p (k + 1) = k + 2 := by unfold segPtoM; exact if_neg (by omega)
      have hstep := hcyc.2.2 ⟨k + 1, by omega⟩
      have hc : cSucc (⟨k + 1, by omega⟩ : Fin L) = ⟨k + 2, by omega⟩ :=
        Fin.ext (by change (k + 1 + 1) % L = k + 2; rw [Nat.mod_eq_of_lt (by omega)])
      rw [hc] at hstep
      simpa only [ha, hb] using hstep

/-- Adjacency along `segPto1` using `p-1 ~ w₁` (from Lemma 4(4)). -/
private lemma segPto1_adj {G : SimpleGraph V} {L m p : ℕ} {cyc : Fin L → V}
    (hcyc : IsCycleEmb G L cyc)
    (hm_lt : m + 1 < L) (hp2 : 2 ≤ p) (hpm : p < m)
    (hw1_all : ∀ k : ℕ, 1 ≤ k → (hkm : k < m) → G.Adj (cyc ⟨k, by omega⟩) (cyc ⟨m, by omega⟩))
    {k : ℕ} (hk : k + 1 < m) :
    G.Adj (cyc ⟨segPto1 m p k, by have := segPto1_bounds hp2 hpm (by omega : k < m); omega⟩)
          (cyc ⟨segPto1 m p (k + 1), by have := segPto1_bounds hp2 hpm (by omega : k + 1 < m); omega⟩) := by
  by_cases h1 : k + 1 ≤ m - p
  · have ha : segPto1 m p k = p + k := by unfold segPto1; exact if_pos (by omega)
    have hb : segPto1 m p (k + 1) = p + (k + 1) := by unfold segPto1; exact if_pos h1
    have hstep := hcyc.2.2 ⟨p + k, by omega⟩
    have hc : cSucc (⟨p + k, by omega⟩ : Fin L) = ⟨p + (k + 1), by omega⟩ :=
      Fin.ext (by change (p + k + 1) % L = p + (k + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hc] at hstep
    simpa only [ha, hb] using hstep
  · by_cases h2 : k ≤ m - p
    · have hk_eq : k = m - p := by omega
      have ha : segPto1 m p k = m := by unfold segPto1; rw [if_pos h2]; omega
      have hb : segPto1 m p (k + 1) = p - 1 := by unfold segPto1; rw [if_neg (by omega)]; omega
      simpa only [ha, hb] using (hw1_all (p - 1) (by omega) (by omega)).symm
    · have ha : segPto1 m p k = m - k := by unfold segPto1; exact if_neg h2
      have hb : segPto1 m p (k + 1) = m - (k + 1) := by unfold segPto1; exact if_neg (by omega)
      have hstep := hcyc.2.2 ⟨m - (k + 1), by omega⟩
      have hc : cSucc (⟨m - (k + 1), by omega⟩ : Fin L) = ⟨m - k, by omega⟩ :=
        Fin.ext (by change (m - (k + 1) + 1) % L = m - k; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hc] at hstep
      simpa only [ha, hb] using hstep.symm

/-- Adjacency along `seg1toP` using `u₁ ~ w₁`, `L4(4)`, and `L4(5)`! -/
private lemma seg1toP_adj {G : SimpleGraph V} {L m p : ℕ} {cyc : Fin L → V}
    (hcyc : IsCycleEmb G L cyc)
    (hm_lt : m + 1 < L) (hp2 : 2 ≤ p) (hpm : p < m)
    (hw1_all : ∀ k : ℕ, 1 ≤ k → (hkm : k < m) → G.Adj (cyc ⟨k, by omega⟩) (cyc ⟨m, by omega⟩))
    (hclique : ∀ {i j : ℕ}, 2 ≤ i → (hi : i < m) → 2 ≤ j → (hj : j < m) → i ≠ j →
      G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩))
    {k : ℕ} (hk : k + 1 < m) :
    G.Adj (cyc ⟨seg1toP m p k, by have := seg1toP_bounds hp2 hpm (by omega : k < m); omega⟩)
          (cyc ⟨seg1toP m p (k + 1), by have := seg1toP_bounds hp2 hpm (by omega : k + 1 < m); omega⟩) := by
  by_cases h0 : k = 0
  · subst h0
    have ha : seg1toP m p 0 = 1 := seg1toP_zero m p
    have hb : seg1toP m p 1 = m := by
      unfold seg1toP; rw [if_neg (by omega), if_pos (by omega)]; omega
    simpa only [ha, hb] using hw1_all 1 (by omega) (by omega)
  · by_cases h1 : k + 1 ≤ m - p
    · have ha : seg1toP m p k = m + 1 - k := by
        unfold seg1toP; rw [if_neg h0, if_pos (by omega)]
      have hb : seg1toP m p (k + 1) = m + 1 - (k + 1) := by
        unfold seg1toP; rw [if_neg (by omega), if_pos h1]
      have hstep := hcyc.2.2 ⟨m + 1 - (k + 1), by omega⟩
      have hc : cSucc (⟨m + 1 - (k + 1), by omega⟩ : Fin L) = ⟨m + 1 - k, by omega⟩ :=
        Fin.ext (by change (m + 1 - (k + 1) + 1) % L = m + 1 - k; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hc] at hstep
      simpa only [ha, hb] using hstep.symm
    · by_cases h2 : k ≤ m - p
      · have hk_eq : k = m - p := by omega
        have ha : seg1toP m p k = p + 1 := by
          unfold seg1toP; rw [if_neg h0, if_pos h2]; omega
        by_cases h3 : k + 1 < m - 1
        · have hb : seg1toP m p (k + 1) = p - 1 := by
            unfold seg1toP; rw [if_neg (by omega), if_neg h1, if_pos h3]; omega
          by_cases hpm1 : p + 1 = m
          · simpa only [ha, hb, hpm1] using (hw1_all (p - 1) (by omega) (by omega)).symm
          · simpa only [ha, hb] using
              hclique (by omega : 2 ≤ p + 1) (by omega : p + 1 < m)
                      (by omega : 2 ≤ p - 1) (by omega : p - 1 < m) (by omega : p + 1 ≠ p - 1)
        · have hb : seg1toP m p (k + 1) = p := by
            unfold seg1toP; rw [if_neg (by omega), if_neg h1, if_neg h3]
          have hstep := hcyc.2.2 ⟨p, by omega⟩
          have hc : cSucc (⟨p, by omega⟩ : Fin L) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by change (p + 1) % L = p + 1; rw [Nat.mod_eq_of_lt (by omega)])
          rw [hc] at hstep
          simpa only [ha, hb] using hstep.symm
      · by_cases h3 : k + 1 < m - 1
        · have ha : seg1toP m p k = m - k := by
            unfold seg1toP; rw [if_neg h0, if_neg h2, if_pos (by omega)]
          have hb : seg1toP m p (k + 1) = m - (k + 1) := by
            unfold seg1toP; rw [if_neg (by omega), if_neg h1, if_pos h3]
          have hstep := hcyc.2.2 ⟨m - (k + 1), by omega⟩
          have hc : cSucc (⟨m - (k + 1), by omega⟩ : Fin L) = ⟨m - k, by omega⟩ :=
            Fin.ext (by change (m - (k + 1) + 1) % L = m - k; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc] at hstep
          simpa only [ha, hb] using hstep.symm
        · have ha : seg1toP m p k = 2 := by
            unfold seg1toP; rw [if_neg h0, if_neg h2, if_pos (by omega)]; omega
          have hb : seg1toP m p (k + 1) = p := by
            unfold seg1toP; rw [if_neg (by omega), if_neg h1, if_neg h3]
          by_cases hp2eq : p = 2
          · subst hp2eq
            have : k = m - 2 := by omega
            omega
          · simpa only [ha, hb] using
              hclique (by omega : 2 ≤ 2) (by omega : 2 < m)
                      (by omega : 2 ≤ p) (by omega : p < m) (by omega : 2 ≠ p)

/-- Helper: **`U` is independent together with `h` (`|insert h U| = |V_att| + 1`).** -/
lemma indep_insert_h_U [DecidableEq V] {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k)) :
    let U := V_att.image (fun k => cyc (cSucc k))
    G.IsIndepSet ((insert h U : Finset V) : Set V) ∧ (insert h U).card = V_att.card + 1 := by
  intro U
  have hinj := hmax.1.2.1
  have hU_card : U.card = V_att.card :=
    Finset.card_image_of_injective V_att (fun a b hab => cSucc_injective (hinj hab))
  have hh_notU : h ∉ U := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hh_out (cSucc k) hk
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hh_notU, hU_card]⟩
  intro x hx y hy hne hadj
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · rcases Finset.mem_insert.mp hy with rfl | hyU
    · exact hne rfl
    · obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.mp hyU
      exact no_consec_attach_of_longest hmax hh_out ((hV_att k).mp hkV) hadj
  · rcases Finset.mem_insert.mp hy with rfl | hyU
    · obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.mp hxU
      exact no_consec_attach_of_longest hmax hh_out ((hV_att k).mp hkV) hadj.symm
    · obtain ⟨i, hiV, rfl⟩ := Finset.mem_image.mp hxU
      obtain ⟨j, hjV, rfl⟩ := Finset.mem_image.mp hyU
      have hij : i ≠ j := fun heq => hne (congrArg (fun k => cyc (cSucc k)) heq)
      exact no_edge_between_succs_of_longest hmax hh_out hij
        ((hV_att i).mp hiV) ((hV_att j).mp hjV) hadj

/-- **Case 1 (`q = 0`, `u₁ = 1`):** `y⁺` cannot be adjacent to `u₁`!
Explicit `(L+1)`-cycle: `[h, 0, (L-1)..(yv+1), seg1toP(0..m-1), yv..(m+1)]`. -/
private lemma no_edge_ysucc_u1 {G : SimpleGraph V} {L m p yv : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 3 ≤ m) (hp2 : 2 ≤ p) (hpm : p < m)
    (hyv_gt : m + 1 < yv) (hyv_lt : yv + 1 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, by omega⟩))
    (hw1_all : ∀ k : ℕ, 1 ≤ k → (hkm : k < m) → G.Adj (cyc ⟨k, by omega⟩) (cyc ⟨m, by omega⟩))
    (hclique : ∀ {i j : ℕ}, 2 ≤ i → (hi : i < m) → 2 ≤ j → (hj : j < m) → i ≠ j →
      G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩))
    (hxy : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩))
    (hbad : G.Adj (cyc ⟨yv + 1, hyv_lt⟩) (cyc ⟨1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - yv then cyc ⟨L + 1 - k.val, by omega⟩
    else if hk3 : k.val ≤ L - yv + m then
      cyc ⟨seg1toP m p (k.val - (L - yv + 1)), by
        have := seg1toP_bounds hp2 hpm (by omega : k.val - (L - yv + 1) < m); omega⟩
    else cyc ⟨L + m + 1 - k.val, by have := k.isLt; omega⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [cyc', dite_eq_left ha0, dite_eq_right hb0] at hab
      split_ifs at hab <;> exact absurd hab.symm (hh_out _)
    · simp only [cyc', dite_eq_right ha0, dite_eq_left hb0] at hab
      split_ifs at hab <;> exact absurd hab (hh_out _)
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (by omega)
      · simp only [cyc', dite_eq_right ha0, dite_eq_left ha1, dite_eq_right hb0, dite_eq_right hb1] at hab
        split_ifs at hab
        · have := congrArg Fin.val (hinj hab); simp at this; omega
        · have hbd := seg1toP_bounds hp2 hpm (by omega : b.val - (L - yv + 1) < m)
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · have := congrArg Fin.val (hinj hab); simp at this; omega
      · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right hb0, dite_eq_left hb1] at hab
        split_ifs at hab
        · have := congrArg Fin.val (hinj hab); simp at this; omega
        · have hbd := seg1toP_bounds hp2 hpm (by omega : a.val - (L - yv + 1) < m)
          have := congrArg Fin.val (hinj hab); simp at this; omega
        · have := congrArg Fin.val (hinj hab); simp at this; omega
      · by_cases ha2 : a.val ≤ L - yv <;> by_cases hb2 : b.val ≤ L - yv
        · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_left ha2,
            dite_eq_right hb0, dite_eq_right hb1, dite_eq_left hb2] at hab
          have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
        · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_left ha2,
            dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hb2] at hab
          split_ifs at hab
          · have hbd := seg1toP_bounds hp2 hpm (by omega : b.val - (L - yv + 1) < m)
            have := congrArg Fin.val (hinj hab); simp at this; omega
          · have := congrArg Fin.val (hinj hab); simp at this; omega
        · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha2,
            dite_eq_right hb0, dite_eq_right hb1, dite_eq_left hb2] at hab
          split_ifs at hab
          · have hbd := seg1toP_bounds hp2 hpm (by omega : a.val - (L - yv + 1) < m)
            have := congrArg Fin.val (hinj hab); simp at this; omega
          · have := congrArg Fin.val (hinj hab); simp at this; omega
        · by_cases ha3 : a.val ≤ L - yv + m <;> by_cases hb3 : b.val ≤ L - yv + m
          · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha2, dite_eq_left ha3,
              dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hb2, dite_eq_left hb3] at hab
            have := congrArg Fin.val (hinj hab); simp at this
            have := seg1toP_inj hp2 hpm (by omega) (by omega) this
            exact Fin.ext (by omega)
          · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha2, dite_eq_left ha3,
              dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hb2, dite_eq_right hb3] at hab
            have hbd := seg1toP_bounds hp2 hpm (by omega : a.val - (L - yv + 1) < m)
            have := congrArg Fin.val (hinj hab); simp at this; omega
          · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha2, dite_eq_right ha3,
              dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hb2, dite_eq_left hb3] at hab
            have hbd := seg1toP_bounds hp2 hpm (by omega : b.val - (L - yv + 1) < m)
            have := congrArg Fin.val (hinj hab); simp at this; omega
          · simp only [cyc', dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha2, dite_eq_right ha3,
              dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hb2, dite_eq_right hb3] at hab
            have := congrArg Fin.val (hinj hab); simp at this; exact Fin.ext (by omega)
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
          dite_eq_left (by omega : 2 ≤ L - yv)]
        have hstep := hadj ⟨L - 1, by omega⟩
        have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        rw [hc] at hstep
        rw [show (⟨L + 1 - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
        exact hstep.symm
      · by_cases hk2_lt : k.val < L - yv
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
            dite_eq_left (by omega : k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
            dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_left (by omega : k.val + 1 ≤ L - yv)]
          have hstep := hadj ⟨L + 1 - (k.val + 1), by omega⟩
          have hc : cSucc (⟨L + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 1 - k.val, by omega⟩ :=
            Fin.ext (by change (L + 1 - (k.val + 1) + 1) % L = L + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc] at hstep; exact hstep.symm
        · by_cases hk2_eq : k.val = L - yv
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
              dite_eq_left (by omega : k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
              dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv),
              dite_eq_left (by omega : k.val + 1 ≤ L - yv + m)]
            have ha : L + 1 - k.val = yv + 1 := by omega
            have hb : seg1toP m p (k.val + 1 - (L - yv + 1)) = 1 := by
              rw [show k.val + 1 - (L - yv + 1) = 0 by omega]; exact seg1toP_zero m p
            simpa only [ha, hb] using hbad
          · by_cases hk3_lt : k.val < L - yv + m
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_left (by omega : k.val ≤ L - yv + m),
                dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_left (by omega : k.val + 1 ≤ L - yv + m)]
              have hstep := seg1toP_adj hmax.1 (by omega) hp2 hpm hw1_all hclique
                (by omega : k.val - (L - yv + 1) + 1 < m)
              simpa only [show k.val - (L - yv + 1) + 1 = k.val + 1 - (L - yv + 1) by omega] using hstep
            · by_cases hk3_eq : k.val = L - yv + m
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                  dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_left (by omega : k.val ≤ L - yv + m),
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv + m)]
                have ha : seg1toP m p (k.val - (L - yv + 1)) = p := by
                  rw [show k.val - (L - yv + 1) = m - 1 by omega]; exact seg1toP_last hp2 hpm
                have hb : L + m + 1 - (k.val + 1) = yv := by omega
                simpa only [ha, hb] using hxy
              · by_cases hklast : k.val = L
                · have hnext : cSucc k = ⟨0, by omega⟩ :=
                    Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - yv + m),
                    dite_eq_left (rfl : (0 : ℕ) = 0)]
                  rw [show (⟨L + m + 1 - k.val, by omega⟩ : Fin L) = ⟨m + 1, by omega⟩ from Fin.ext (by simp only; omega)]
                  exact hv2.symm
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - yv + m),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv + m)]
                  have hstep := hadj ⟨L + m + 1 - (k.val + 1), by omega⟩
                  have hc : cSucc (⟨L + m + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + m + 1 - k.val, by omega⟩ :=
                    Fin.ext (by change (L + m + 1 - (k.val + 1) + 1) % L = L + m + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [hc] at hstep; exact hstep.symm
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Case 2 (`m + 1 ≤ q < yv`):** `y⁺` cannot be adjacent to `uₜ = q + 1`!
Explicit `(L+1)`-cycle: `[h, 0, (L-1)..(yv+1), (q+1)..yv, segPtoM(0..m-1), (m+1)..q]`. -/
private lemma no_edge_ysucc_u_lt {G : SimpleGraph V} {L m p yv q : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 3 ≤ m) (hp2 : 2 ≤ p) (hpm : p < m)
    (hq_ge : m + 1 ≤ q) (hq_lt : q < yv) (hyv_lt : yv + 1 < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, by omega⟩))
    (hu1_all : ∀ k : ℕ, 1 < k → (hkm : k ≤ m) → G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨k, by omega⟩))
    (hxy : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩))
    (hbad : G.Adj (cyc ⟨yv + 1, hyv_lt⟩) (cyc ⟨q + 1, by omega⟩)) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val = 1 then cyc ⟨0, by omega⟩
    else if hk2 : k.val ≤ L - yv then cyc ⟨L + 1 - k.val, by omega⟩
    else if hk3 : k.val ≤ L - q then cyc ⟨q + k.val - (L - yv), by omega⟩
    else if hk4 : k.val ≤ L - q + m then
      cyc ⟨segPtoM m p (k.val - (L - q + 1)), by
        have := segPtoM_bounds hp2 hpm (by omega : k.val - (L - q + 1) < m); omega⟩
    else cyc ⟨k.val - (L - q + m) + m, by have := k.isLt; omega⟩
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
      split_ifs at hab <;> (
        try have hba := segPtoM_bounds hp2 hpm (by omega : a.val - (L - q + 1) < m)
        try have hbb := segPtoM_bounds hp2 hpm (by omega : b.val - (L - q + 1) < m)
        have := congrArg Fin.val (hinj hab); simp at this
        try have := segPtoM_inj this
        first | exact Fin.ext (by omega) | omega)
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
          dite_eq_left (by omega : 2 ≤ L - yv)]
        have hstep := hadj ⟨L - 1, by omega⟩
        have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        rw [hc] at hstep
        rw [show (⟨L + 1 - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
        exact hstep.symm
      · by_cases hk2_lt : k.val < L - yv
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
            dite_eq_left (by omega : k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
            dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_left (by omega : k.val + 1 ≤ L - yv)]
          have hstep := hadj ⟨L + 1 - (k.val + 1), by omega⟩
          have hc : cSucc (⟨L + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + 1 - k.val, by omega⟩ :=
            Fin.ext (by change (L + 1 - (k.val + 1) + 1) % L = L + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hc] at hstep; exact hstep.symm
        · by_cases hk2_eq : k.val = L - yv
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
              dite_eq_left (by omega : k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
              dite_eq_right (by omega : ¬ k.val + 1 = 1), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv),
              dite_eq_left (by omega : k.val + 1 ≤ L - q)]
            have ha : L + 1 - k.val = yv + 1 := by omega
            have hb : q + (k.val + 1) - (L - yv) = q + 1 := by omega
            simpa only [ha, hb] using hbad
          · by_cases hk3_lt : k.val < L - q
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_left (by omega : k.val ≤ L - q),
                dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_left (by omega : k.val + 1 ≤ L - q)]
              have hstep := hadj ⟨q + k.val - (L - yv), by omega⟩
              have hc : cSucc (⟨q + k.val - (L - yv), by omega⟩ : Fin L) = ⟨q + (k.val + 1) - (L - yv), by omega⟩ :=
                Fin.ext (by change (q + k.val - (L - yv) + 1) % L = q + (k.val + 1) - (L - yv); rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rwa [hc] at hstep
            · by_cases hk3_eq : k.val = L - q
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                  dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_left (by omega : k.val ≤ L - q),
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q),
                  dite_eq_left (by omega : k.val + 1 ≤ L - q + m)]
                have ha : q + k.val - (L - yv) = yv := by omega
                have hb : segPtoM m p (k.val + 1 - (L - q + 1)) = p := by
                  rw [show k.val + 1 - (L - q + 1) = 0 by omega]; exact segPtoM_zero (by omega)
                simpa only [ha, hb] using hxy.symm
              · by_cases hk4_lt : k.val < L - q + m
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                    dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                    dite_eq_left (by omega : k.val ≤ L - q + m),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q),
                    dite_eq_left (by omega : k.val + 1 ≤ L - q + m)]
                  have hstep := segPtoM_adj hmax.1 (by omega) hp2 hpm hu1_all
                    (by omega : k.val - (L - q + 1) + 1 < m)
                  simpa only [show k.val - (L - q + 1) + 1 = k.val + 1 - (L - q + 1) by omega] using hstep
                · by_cases hk4_eq : k.val = L - q + m
                  · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                    rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                      dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                      dite_eq_left (by omega : k.val ≤ L - q + m),
                      dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                      dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q),
                      dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q + m)]
                    have ha : segPtoM m p (k.val - (L - q + 1)) = m := by
                      rw [show k.val - (L - q + 1) = m - 1 by omega]; exact segPtoM_last hpm
                    have hb : k.val + 1 - (L - q + m) + m = m + 1 := by omega
                    have hstep := hadj ⟨m, by omega⟩
                    have hc : cSucc (⟨m, by omega⟩ : Fin L) = ⟨m + 1, by omega⟩ :=
                      Fin.ext (by change (m + 1) % L = m + 1; rw [Nat.mod_eq_of_lt (by omega)])
                    rw [hc] at hstep
                    simpa only [ha, hb] using hstep
                  · by_cases hklast : k.val = L
                    · have hnext : cSucc k = ⟨0, by omega⟩ :=
                        Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                      rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                        dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                        dite_eq_right (by omega : ¬ k.val ≤ L - q + m), dite_eq_left (rfl : (0 : ℕ) = 0)]
                      rw [show (⟨k.val - (L - q + m) + m, by omega⟩ : Fin L) = ⟨q, by omega⟩ from Fin.ext (by simp only; omega)]
                      exact hvq.symm
                    · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                      rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right hk1,
                        dite_eq_right (by omega : ¬ k.val ≤ L - yv), dite_eq_right (by omega : ¬ k.val ≤ L - q),
                        dite_eq_right (by omega : ¬ k.val ≤ L - q + m),
                        dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 = 1),
                        dite_eq_right (by omega : ¬ k.val + 1 ≤ L - yv), dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q),
                        dite_eq_right (by omega : ¬ k.val + 1 ≤ L - q + m)]
                      have hstep := hadj ⟨k.val - (L - q + m) + m, by omega⟩
                      have hc : cSucc (⟨k.val - (L - q + m) + m, by omega⟩ : Fin L) = ⟨k.val + 1 - (L - q + m) + m, by omega⟩ :=
                        Fin.ext (by change (k.val - (L - q + m) + m + 1) % L = k.val + 1 - (L - q + m) + m; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                      rwa [hc] at hstep
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Case 3 (`yv + 1 < q < L`):** `y⁺` cannot be adjacent to `uₜ = cSucc q`!
Explicit `(L+1)`-cycle: `[h, (m+1)..yv, segPto1(0..m-1), 0, (L-1)..(q+1), (yv+1)..q]`. -/
private lemma no_edge_ysucc_u_gt {G : SimpleGraph V} {L m p yv q : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 3 ≤ m) (hp2 : 2 ≤ p) (hpm : p < m)
    (hyv_gt : m + 1 < yv) (hq_gt : yv + 1 < q) (hq_lt : q < L)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, by omega⟩))
    (hvq : G.Adj h (cyc ⟨q, hq_lt⟩))
    (hw1_all : ∀ k : ℕ, 1 ≤ k → (hkm : k < m) → G.Adj (cyc ⟨k, by omega⟩) (cyc ⟨m, by omega⟩))
    (hxy : G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩))
    (hbad : G.Adj (cyc ⟨yv + 1, by omega⟩) (cyc (cSucc ⟨q, hq_lt⟩))) :
    False := by
  obtain ⟨hL, hinj, hadj⟩ := hmax.1
  -- Special case `q = L - 1` (`cSucc q = 0`) cannot happen since `h` is adj to both `0` and `L - 1`.
  have hq_not_last : q + 1 < L := by
    by_contra hge
    have hq_eq : cSucc ⟨q, hq_lt⟩ = ⟨0, by omega⟩ := Fin.ext (by
      change (q + 1) % L = 0; rw [show q + 1 = L by omega, Nat.mod_self])
    exact no_consec_attach_of_longest hmax hh_out hvq (hq_eq ▸ hv1)
  have hbad' : G.Adj (cyc ⟨yv + 1, by omega⟩) (cyc ⟨q + 1, hq_not_last⟩) := by
    have hc : cSucc ⟨q, hq_lt⟩ = ⟨q + 1, hq_not_last⟩ := Fin.ext (Nat.mod_eq_of_lt hq_not_last)
    rwa [hc] at hbad
  let cyc' : Fin (L + 1) → V := fun k =>
    if hk0 : k.val = 0 then h
    else if hk1 : k.val ≤ yv - m then cyc ⟨m + k.val, by omega⟩
    else if hk2 : k.val ≤ yv then
      cyc ⟨segPto1 m p (k.val - (yv - m + 1)), by
        have := segPto1_bounds hp2 hpm (by omega : k.val - (yv - m + 1) < m); omega⟩
    else if hk3 : k.val = yv + 1 then cyc ⟨0, by omega⟩
    else if hk4 : k.val ≤ yv + L - q then cyc ⟨L + yv + 1 - k.val, by omega⟩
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
      split_ifs at hab <;> (
        try have hba := segPto1_bounds hp2 hpm (by omega : a.val - (yv - m + 1) < m)
        try have hbb := segPto1_bounds hp2 hpm (by omega : b.val - (yv - m + 1) < m)
        have := congrArg Fin.val (hinj hab); simp at this
        try have := segPto1_inj hp2 hpm (by omega) (by omega) this
        first | exact Fin.ext (by omega) | omega)
  have hcyc'_adj : ∀ k : Fin (L + 1), G.Adj (cyc' k) (cyc' (cSucc k)) := by
    intro k; have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have hnext : cSucc k = ⟨1, by omega⟩ :=
        Fin.ext (by change (k.val + 1) % (L + 1) = 1; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hnext]; simp only [cyc', dite_eq_left hk0, dite_eq_right (by omega : ¬ (1 : ℕ) = 0),
        dite_eq_left (by omega : 1 ≤ yv - m)]
      exact hv2
    · by_cases hk1_lt : k.val < yv - m
      · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_left (by omega : k.val ≤ yv - m),
          dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_left (by omega : k.val + 1 ≤ yv - m)]
        have hstep := hadj ⟨m + k.val, by omega⟩
        have hc : cSucc (⟨m + k.val, by omega⟩ : Fin L) = ⟨m + (k.val + 1), by omega⟩ :=
          Fin.ext (by change (m + k.val + 1) % L = m + (k.val + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rwa [hc] at hstep
      · by_cases hk1_eq : k.val = yv - m
        · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_left (by omega : k.val ≤ yv - m),
            dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m),
            dite_eq_left (by omega : k.val + 1 ≤ yv)]
          have ha : m + k.val = yv := by omega
          have hb : segPto1 m p (k.val + 1 - (yv - m + 1)) = p := by
            rw [show k.val + 1 - (yv - m + 1) = 0 by omega]; exact segPto1_zero hpm
          simpa only [ha, hb] using hxy.symm
        · by_cases hk2_lt : k.val < yv
          · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
              dite_eq_left (by omega : k.val ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
              dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m), dite_eq_left (by omega : k.val + 1 ≤ yv)]
            have hstep := segPto1_adj hmax.1 (by omega) hp2 hpm hw1_all
              (by omega : k.val - (yv - m + 1) + 1 < m)
            simpa only [show k.val - (yv - m + 1) + 1 = k.val + 1 - (yv - m + 1) by omega] using hstep
          · by_cases hk2_eq : k.val = yv
            · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                dite_eq_left (by omega : k.val ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = 0),
                dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv),
                dite_eq_left (by omega : k.val + 1 = yv + 1)]
              have ha : segPto1 m p (k.val - (yv - m + 1)) = 1 := by
                rw [show k.val - (yv - m + 1) = m - 1 by omega]; exact segPto1_last hp2 hpm
              have hstep := hadj ⟨0, by omega⟩
              have hc : cSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
                Fin.ext (by change (0 + 1) % L = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
              rw [hc] at hstep
              simpa only [ha] using hstep.symm
            · by_cases hk3_eq : k.val = yv + 1
              · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                  dite_eq_right (by omega : ¬ k.val ≤ yv), dite_eq_left hk3_eq,
                  dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m),
                  dite_eq_right (by omega : ¬ k.val + 1 ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = yv + 1),
                  dite_eq_left (by omega : k.val + 1 ≤ yv + L - q)]
                have hstep := hadj ⟨L - 1, by omega⟩
                have hc : cSucc (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
                  Fin.ext (by change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
                rw [hc] at hstep
                rw [show (⟨L + yv + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by simp only; omega)]
                exact hstep.symm
              · by_cases hk4_lt : k.val < yv + L - q
                · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                    dite_eq_right (by omega : ¬ k.val ≤ yv), dite_eq_right hk3_eq,
                    dite_eq_left (by omega : k.val ≤ yv + L - q),
                    dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m),
                    dite_eq_right (by omega : ¬ k.val + 1 ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = yv + 1),
                    dite_eq_left (by omega : k.val + 1 ≤ yv + L - q)]
                  have hstep := hadj ⟨L + yv + 1 - (k.val + 1), by omega⟩
                  have hc : cSucc (⟨L + yv + 1 - (k.val + 1), by omega⟩ : Fin L) = ⟨L + yv + 1 - k.val, by omega⟩ :=
                    Fin.ext (by change (L + yv + 1 - (k.val + 1) + 1) % L = L + yv + 1 - k.val; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [hc] at hstep; exact hstep.symm
                · by_cases hk4_eq : k.val = yv + L - q
                  · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                    rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                      dite_eq_right (by omega : ¬ k.val ≤ yv), dite_eq_right hk3_eq,
                      dite_eq_left (by omega : k.val ≤ yv + L - q),
                      dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m),
                      dite_eq_right (by omega : ¬ k.val + 1 ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = yv + 1),
                      dite_eq_right (by omega : ¬ k.val + 1 ≤ yv + L - q)]
                    have ha : L + yv + 1 - k.val = q + 1 := by omega
                    have hb : k.val + 1 - (L - q) = yv + 1 := by omega
                    simpa only [ha, hb] using hbad'.symm
                  · by_cases hklast : k.val = L
                    · have hnext : cSucc k = ⟨0, by omega⟩ :=
                        Fin.ext (by change (k.val + 1) % (L + 1) = 0; rw [hklast, Nat.mod_self])
                      rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                        dite_eq_right (by omega : ¬ k.val ≤ yv), dite_eq_right hk3_eq,
                        dite_eq_right (by omega : ¬ k.val ≤ yv + L - q), dite_eq_left (rfl : (0 : ℕ) = 0)]
                      rw [show (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨q, hq_lt⟩ from Fin.ext (by simp only; omega)]
                      exact hvq.symm
                    · have hnext : cSucc k = ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                      rw [hnext]; simp only [cyc', dite_eq_right hk0, dite_eq_right (by omega : ¬ k.val ≤ yv - m),
                        dite_eq_right (by omega : ¬ k.val ≤ yv), dite_eq_right hk3_eq,
                        dite_eq_right (by omega : ¬ k.val ≤ yv + L - q),
                        dite_eq_right (by omega : ¬ k.val + 1 = 0), dite_eq_right (by omega : ¬ k.val + 1 ≤ yv - m),
                        dite_eq_right (by omega : ¬ k.val + 1 ≤ yv), dite_eq_right (by omega : ¬ k.val + 1 = yv + 1),
                        dite_eq_right (by omega : ¬ k.val + 1 ≤ yv + L - q)]
                      have hstep := hadj ⟨k.val - (L - q), by omega⟩
                      have hc : cSucc (⟨k.val - (L - q), by omega⟩ : Fin L) = ⟨k.val + 1 - (L - q), by omega⟩ :=
                        Fin.ext (by change (k.val - (L - q) + 1) % L = k.val + 1 - (L - q); rw [Nat.mod_eq_of_lt (by omega)]; omega)
                      rwa [hc] at hstep
  have hle := hmax.2 (L + 1) cyc' ⟨by omega, hcyc'_inj, hcyc'_adj⟩
  omega

/-- **Bigalke–Jung (1979) Lemma 4(6) (Unconditional, Edge Version):**
Under the Lemma 4 hypotheses (`u₁ ~ w₁`, `α(G) ≤ |V_att| + 1`), NO inner vertex
`cyc p` (`2 ≤ p < m`) is adjacent to any vertex `cyc yv` (`m + 1 < yv`, `yv + 1 < L`)
with `yv, yv + 1 ∉ V_att` (i.e., `y ∈ ⋃_{j≥2} Lⱼ \ W`)! -/
theorem no_edge_inner_to_other_L [DecidableEq V] {G : SimpleGraph V} {L m p yv : ℕ}
    {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc)
    {h : V} (hh_out : ∀ k : Fin L, cyc k ≠ h)
    (hm_ge : 3 ≤ m) (hm_lt : m + 1 < L)
    (hp2 : 2 ≤ p) (hpm : p < m)
    (hyv_gt : m + 1 < yv) (hyv_lt : yv + 1 < L)
    (V_att : Finset (Fin L))
    (hV_att : ∀ k : Fin L, k ∈ V_att ↔ G.Adj h (cyc k))
    (halpha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ V_att.card + 1)
    (hv1 : G.Adj h (cyc ⟨0, by omega⟩))
    (hv2 : G.Adj h (cyc ⟨m + 1, hm_lt⟩))
    (hnone : ∀ k : Fin L, 1 ≤ k.val → k.val ≤ m → ¬ G.Adj h (cyc k))
    (hu1w1 : G.Adj (cyc ⟨1, by omega⟩) (cyc ⟨m, by omega⟩))
    (hy_not : ¬ G.Adj h (cyc ⟨yv, by omega⟩))
    (hy1_not : ¬ G.Adj h (cyc ⟨yv + 1, hyv_lt⟩)) :
    ¬ G.Adj (cyc ⟨p, by omega⟩) (cyc ⟨yv, by omega⟩) := by
  intro hxy
  have hw1_all := adj_w1_of_u1_adj_w1 hmax hh_out (by omega) hm_lt V_att hV_att halpha hv1 hv2 hnone hu1w1
  have hu1_all := adj_u1_of_u1_adj_w1 hmax hh_out (by omega) hm_lt V_att hV_att halpha hv1 hv2 hnone hu1w1
  have hclique : ∀ {i j : ℕ}, 2 ≤ i → (hi : i < m) → 2 ≤ j → (hj : j < m) → i ≠ j →
      G.Adj (cyc ⟨i, by omega⟩) (cyc ⟨j, by omega⟩) :=
    fun hi2 him hj2 hjm hij =>
      inner_is_clique_of_u1_adj_w1 hmax hh_out (by omega) hm_lt V_att hV_att halpha hv1 hv2 hnone hu1w1
        hi2 him hj2 hjm hij
  let U := V_att.image (fun k => cyc (cSucc k))
  obtain ⟨hU_ind, hU_card⟩ := indep_insert_h_U hmax hh_out V_att hV_att
  let z := cyc ⟨yv + 1, hyv_lt⟩
  have hz_not : z ∉ insert h U := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hzU
    · exact hh_out _ heq
    · obtain ⟨q, hqV, hqeq⟩ := Finset.mem_image.mp hzU
      have hc : cSucc q = ⟨yv + 1, hyv_lt⟩ := hmax.1.2.1 hqeq
      have hq_eq : q = ⟨yv, by omega⟩ := by
        have := congrArg cPred hc; rw [cPred_cSucc] at this; rw [this]
        exact Fin.ext (by
          change (yv + 1 + L - 1) % L = yv
          rw [show yv + 1 + L - 1 = yv + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      exact hy_not (hq_eq ▸ (hV_att q).mp hqV)
  have hno_zU : ∀ u ∈ U, ¬ G.Adj z u := by
    intro u hu hzu
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_image.mp hu
    have hq_adj : G.Adj h (cyc q) := (hV_att q).mp hqV
    have hqL := q.isLt
    by_cases hq0 : q.val = 0
    · have hc : cSucc q = ⟨1, by omega⟩ := Fin.ext (by
        change (q.val + 1) % L = 1; rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hc] at hzu
      exact no_edge_ysucc_u1 hmax hh_out hm_ge hp2 hpm hyv_gt hyv_lt hv1 hv2 hw1_all hclique hxy hzu
    · have hq_ge : m + 1 ≤ q.val := by
        by_contra hlt; exact hnone q (by omega) (by omega) hq_adj
      by_cases hq_lt : q.val < yv
      · have hq_ne : q.val + 1 < L := by omega
        have hc : cSucc q = ⟨q.val + 1, hq_ne⟩ := Fin.ext (Nat.mod_eq_of_lt hq_ne)
        rw [hc] at hzu
        exact no_edge_ysucc_u_lt hmax hh_out hm_ge hp2 hpm hq_ge hq_lt hyv_lt hv1 hq_adj hu1_all hxy hzu
      · have hq_gt : yv + 1 < q.val := by
          by_contra hle
          have : q = ⟨yv, by omega⟩ ∨ q = ⟨yv + 1, hyv_lt⟩ := by
            by_cases he : q.val = yv
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (Fin.ext (by simp only; omega))
          rcases this with heq | heq
          · exact hy_not (heq ▸ hq_adj)
          · exact hy1_not (heq ▸ hq_adj)
        have hq_not_last : q.val + 1 < L := by
          by_contra hge
          have hc : cSucc q = ⟨0, by omega⟩ := Fin.ext (by
            change (q.val + 1) % L = 0; rw [show q.val + 1 = L by omega, Nat.mod_self])
          exact no_consec_attach_of_longest hmax hh_out hq_adj (hc ▸ hv1)
        exact no_edge_ysucc_u_gt hmax hh_out hm_ge hp2 hpm hyv_gt hq_gt hqL hv1 hv2 hq_adj hw1_all hxy hzu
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

end ProofGen.Conjecture199.BJLemma4_6