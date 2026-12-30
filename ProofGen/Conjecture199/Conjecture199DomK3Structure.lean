import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import ProofGen.Conjecture199.Conjecture199DomK3F

/-!
# WOWII Conjecture 199 — `DomK3` Structural Lemmas (`F1a`, `F1b`, `F3'`, `F4`)

Self-contained Lean 4 formalization of the proved structural lemmas from
`W19-DomK3-FU` (`c199_w19_domk3_report.md`) extending `Conjecture199DomK3F`:

1. **`card_K_le_s` (`W19` Corollary F1a, part 1):** `K.card ≤ cfg.s`.
2. **`card_K_eq_s_iff_all_private` (`W19` Corollary F1a, part 2):**
   `cfg.K.card = cfg.s ↔ ∀ j : Fin cfg.s, ∃! k, k ∈ cfg.K ∧ cfg.priv k = j`.
3. **`shared_block_of_card_lt` (`W19` Corollary F1b):**
   If `cfg.K.card < cfg.s`, there is a non-private block `j : Fin cfg.s`.
4. **`lemma_F3_prime` (`W19` Lemma F3', Complete Touch):**
   If `K` dominates every `C_i` (`∀ i, ∀ c ∈ C i, ∃ k ∈ K, G.Adj k c`), then
   whenever `k ∈ K` touches block `i` (`∃ a ∈ C i, G.Adj k a`), `k` is
   *complete* to `C_i` (`∀ c ∈ C i, G.Adj k c`)!
5. **`lemma_F4` (`W19` Lemma F4, `P_5` Support Condition):**
   If `k ∈ K` touches two distinct blocks `i ≠ j`, then for every third block
   `l ∉ {i, j}`, either `G.Adj k (v l)` or `(G.Adj k (v i) ∧ G.Adj k (v j))`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.DomK3Structure

open ProofGen.Conjecture199.DomK3F

variable {V : Type*} {G : SimpleGraph V}

/-- `k` *touches* leaf block `i` if `k` has at least one neighbor in `C i`. -/
def Touches (cfg : StarConfig G) (k : V) (i : Fin cfg.s) : Prop :=
  ∃ a ∈ cfg.C i, G.Adj k a

/-- **`W19` Corollary F1a (part 1):** `|K| ≤ s` from injectivity of private blocks. -/
theorem card_K_le_s (cfg : StarConfig G) : cfg.K.card ≤ cfg.s := by
  classical
  have hinj : Set.InjOn cfg.priv (cfg.K : Set V) :=
    fun _ hk₁ _ hk₂ h => cfg.priv_injOn hk₁ hk₂ h
  have h1 : (Finset.image cfg.priv cfg.K).card = cfg.K.card :=
    Finset.card_image_of_injOn hinj
  have h2 : (Finset.image cfg.priv cfg.K).card ≤ (Finset.univ : Finset (Fin cfg.s)).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **`W19` Corollary F1a (part 2):** `|K| = s` iff every leaf block is private
to a unique vertex of `K`. -/
theorem card_K_eq_s_iff_all_private (cfg : StarConfig G) :
    cfg.K.card = cfg.s ↔ ∀ j : Fin cfg.s, ∃! k, k ∈ cfg.K ∧ cfg.priv k = j := by
  classical
  have hinj : Set.InjOn cfg.priv (cfg.K : Set V) :=
    fun _ hk₁ _ hk₂ h => cfg.priv_injOn hk₁ hk₂ h
  have hcard_img : (Finset.image cfg.priv cfg.K).card = cfg.K.card :=
    Finset.card_image_of_injOn hinj
  constructor
  · intro heq j
    have hfull : Finset.image cfg.priv cfg.K = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard_img, Fintype.card_fin]
      exact heq
    have hj_img : j ∈ Finset.image cfg.priv cfg.K := hfull ▸ Finset.mem_univ j
    obtain ⟨k, hk, hpk⟩ := Finset.mem_image.mp hj_img
    exact ⟨k, ⟨hk, hpk⟩, fun k' ⟨hk', hpk'⟩ => cfg.priv_injOn hk' hk (hpk'.trans hpk.symm)⟩
  · intro hall
    have hfull : Finset.image cfg.priv cfg.K = Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨k, ⟨hk, hpk⟩, _⟩ := hall j
      exact ⟨k, hk, hpk⟩
    have := congrArg Finset.card hfull
    rw [hcard_img, Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- **`W19` Corollary F1b:** If `|K| < s`, there exists a non-private leaf block. -/
theorem non_private_exists_of_card_lt (cfg : StarConfig G) (hlt : cfg.K.card < cfg.s) :
    ∃ j : Fin cfg.s, ¬ cfg.IsPrivate j := by
  by_contra hall
  push Not at hall
  have hiff : ∀ j : Fin cfg.s, ∃! k, k ∈ cfg.K ∧ cfg.priv k = j := by
    intro j
    obtain ⟨k, hk, hpk⟩ := hall j
    exact ⟨k, ⟨hk, hpk⟩, fun k' ⟨hk', hpk'⟩ => cfg.priv_injOn hk' hk (hpk'.trans hpk.symm)⟩
  have heq := (card_K_eq_s_iff_all_private cfg).mpr hiff
  omega

/-- **`W19` Lemma F3' (Complete Touch):**
If `K` dominates every leaf clique `C_i`, then every toucher `k ∈ S_i` is
complete to `C_i`. -/
theorem lemma_F3_prime (cfg : StarConfig G) (hT5 : T5Free G)
    (hdom : ∀ i : Fin cfg.s, ∀ c ∈ cfg.C i, ∃ k ∈ cfg.K, G.Adj k c)
    {k : V} (hk : k ∈ cfg.K) {i : Fin cfg.s} (htouch : Touches cfg k i)
    {c : V} (hc : c ∈ cfg.C i) : G.Adj k c := by
  obtain ⟨k', hk', hk'c⟩ := hdom i c hc
  by_cases hkk' : k = k'
  · exact hkk' ▸ hk'c
  · by_contra hnot_kc
    -- `k'` touches `i` (at `c`), and `k` also touches `i` (at some `a`).
    have hpk'_ne_i : cfg.priv k' ≠ i := by
      intro heq
      obtain ⟨a, ha, hka⟩ := htouch
      exact cfg.priv_only k' hk' k hk hkk' a (heq ▸ ha) hka
    have hpk_ne_i : cfg.priv k ≠ i := by
      intro heq
      exact cfg.priv_only k hk k' hk' (Ne.symm hkk') c (heq ▸ hc) hk'c
    have hpk_ne_pk' : cfg.priv k ≠ cfg.priv k' :=
      fun h => hkk' (cfg.priv_injOn hk hk' h)
    obtain ⟨a', ha', hk'a'⟩ := cfg.priv_adj k' hk'
    obtain ⟨ap, hap, hkap⟩ := cfg.priv_adj k hk
    -- Distinctness of `{k', a', c, k, ap}`
    have h_k'a' : k' ≠ a' := fun h => cfg.hC_not_K _ a' ha' (h ▸ hk')
    have h_k'c : k' ≠ c := fun h => cfg.hC_not_K _ c hc (h ▸ hk')
    have h_k'k : k' ≠ k := Ne.symm hkk'
    have h_a'c : a' ≠ c := fun h => cfg.hC_disj _ _ hpk'_ne_i a' ha' (h ▸ hc)
    have h_a'k : a' ≠ k := fun h => cfg.hC_not_K _ a' ha' (h ▸ hk)
    have h_ck : c ≠ k := fun h => cfg.hC_not_K _ c hc (h ▸ hk)
    have h_k'ap : k' ≠ ap := fun h => cfg.hC_not_K _ ap hap (h ▸ hk')
    have h_a'ap : a' ≠ ap := fun h => cfg.hC_disj _ _ hpk_ne_pk'.symm a' ha' (h ▸ hap)
    have h_cap : c ≠ ap := fun h => cfg.hC_disj _ _ hpk_ne_i.symm c hc (h ▸ hap)
    have h_kap : k ≠ ap := fun h => cfg.hC_not_K _ ap hap (h ▸ hk)
    -- Induced `T_5` with center `k'`, leaves `a', c`, arm `k - ap`.
    exact hT5 k' a' c k ap
      h_k'a' h_k'c h_k'k h_k'ap
      h_a'c h_a'k h_a'ap
      h_ck h_cap h_kap
      hk'a' hk'c (cfg.hK_clique hk' hk h_k'k) hkap
      (cfg.hC_no_edge _ _ hpk'_ne_i a' ha' c hc)
      (fun h => cfg.priv_only k' hk' k hk hkk' a' ha' h.symm)
      (cfg.hC_no_edge _ _ hpk_ne_pk'.symm a' ha' ap hap)
      (fun h => hnot_kc h.symm)
      (cfg.hC_no_edge _ _ hpk_ne_i.symm c hc ap hap)
      (cfg.priv_only k hk k' hk' h_k'k ap hap)

/-- **`W19` Lemma F4 (`P_5` Support Condition):**
If `k ∈ K` touches two distinct leaf blocks `i ≠ j`, then for every third block
`l ∉ {i, j}`, either `k ~ v l` or `(k ~ v i ∧ k ~ v j)`. -/
theorem lemma_F4 (cfg : StarConfig G) (hP5 : P5Free G)
    {k : V} (hk : k ∈ cfg.K) {i j l : Fin cfg.s}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hti : Touches cfg k i) (htj : Touches cfg k j) :
    G.Adj k (cfg.v l) ∨ (G.Adj k (cfg.v i) ∧ G.Adj k (cfg.v j)) := by
  by_contra h
  push Not at h
  obtain ⟨hkl, hdisj⟩ := h
  obtain ⟨a, ha, hka⟩ := hti
  obtain ⟨b, hb, hkb⟩ := htj
  have hside : ∀ {x y : Fin cfg.s} {ax ay : V},
      x ≠ y → l ≠ x → l ≠ y →
      ax ∈ cfg.C x → G.Adj k ax →
      ay ∈ cfg.C y → G.Adj k ay →
      G.Adj k (cfg.v x) := by
    intro x y ax ay hxy hlx hly hax hkax hay hkay
    by_contra hkx
    have h_ayk : ay ≠ k := fun h => cfg.hC_not_K _ ay hay (h ▸ hk)
    have h_ayax : ay ≠ ax := fun h => cfg.hC_disj _ _ hxy.symm ay hay (h ▸ hax)
    have h_ayvx : ay ≠ cfg.v x := fun h => cfg.hv_not_C _ _ (h ▸ hay)
    have h_ayvl : ay ≠ cfg.v l := fun h => cfg.hv_not_C _ _ (h ▸ hay)
    have h_kax : k ≠ ax := fun h => cfg.hC_not_K _ ax hax (h ▸ hk)
    have h_kvx : k ≠ cfg.v x := fun h => cfg.hv_not_K _ (h ▸ hk)
    have h_kvl : k ≠ cfg.v l := fun h => cfg.hv_not_K _ (h ▸ hk)
    have h_axvx : ax ≠ cfg.v x := fun h => cfg.hv_not_C _ _ (h ▸ hax)
    have h_axvl : ax ≠ cfg.v l := fun h => cfg.hv_not_C _ _ (h ▸ hax)
    have h_vxvl : cfg.v x ≠ cfg.v l := fun h => hlx (cfg.hv_inj h.symm)
    -- Induced `P_5`: `ay - k - ax - v x - v l`
    exact hP5 ay k ax (cfg.v x) (cfg.v l)
      h_ayk h_ayax h_ayvx h_ayvl
      h_kax h_kvx h_kvl
      h_axvx h_axvl h_vxvl
      hkay.symm hkax (cfg.hB_complete x ax hax).symm (cfg.hv_clique x l hlx.symm)
      (cfg.hC_no_edge _ _ hxy.symm ay hay ax hax)
      (cfg.hC_v_no_edge _ _ hxy.symm ay hay)
      (cfg.hC_v_no_edge _ _ hly.symm ay hay)
      hkx hkl
      (cfg.hC_v_no_edge _ _ hlx.symm ax hax)
  have hki : G.Adj k (cfg.v i) := hside hij hli hlj ha hka hb hkb
  have hkj : G.Adj k (cfg.v j) := hside hij.symm hlj hli hb hkb ha hka
  exact hdisj hki hkj

end ProofGen.Conjecture199.DomK3Structure
