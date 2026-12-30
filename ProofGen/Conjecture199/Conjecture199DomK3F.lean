import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
# WOWII Conjecture 199 — Unconditional Closure of `DomK3 (F)` (`s = |K|`, `|T_k| = 1`)

Self-contained Lean 4 formalization of the `DomK3 (F)` proof from
`c199_domk3_F_closed_report.md`:

In a `{P_5, T_5}`-free graph with a dominating clique `K` of size `|K| ≥ 3` and
`s` clique leaf blocks `B_i = C_i ∪ {v_i}` whose distinct cut vertices `{v_i}`
form a clique, if every `k ∈ K` has a private block (`T2-A` / `F1`) and every
leaf block touches `K` (`Lemma 5.1`), then:

1. **Shared-Block Collapse (`shared_block_collapse`):** Any non-private block `j`
   has a single vertex `b ∈ C_j` adjacent to *every* `k ∈ K` (via `T_5`-freeness).
2. **Claim 3a (`not_adj_cut_other`):** For distinct `k_α, k_β ∈ K` with private
   blocks `p_α, p_β`, `¬ G.Adj k_α (v p_β)` (via `T_5`-freeness).
3. **Claim 3b (`adj_cut_self`):** `G.Adj k_2 (v p_2)` (via `P_5`-freeness).
4. **Claim 3c (`no_non_private_block`):** Induced `P_5` `k_1 - k_2 - v p_2 - v p_3 - a_3`
   contradicts `P_5`-freeness.
5. **Main theorem (`domK3_F_closed`):** Every block `j : Fin s` is private to a
   unique `k ∈ K`, and `s = K.card`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.DomK3F

variable {V : Type*}

/-- `G` contains no induced `P_5` (`a - b - c - d - e`). -/
def P5Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d e : V,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj a e →
    ¬ G.Adj b d → ¬ G.Adj b e → ¬ G.Adj c e →
    False

/-- `G` contains no induced fork `T_5`: center `c` adjacent to leaves `l1, l2`
and internal vertex `u`, with `u` adjacent to leaf `w`, and no other edges. -/
def T5Free (G : SimpleGraph V) : Prop :=
  ∀ c l1 l2 u w : V,
    c ≠ l1 → c ≠ l2 → c ≠ u → c ≠ w →
    l1 ≠ l2 → l1 ≠ u → l1 ≠ w →
    l2 ≠ u → l2 ≠ w → u ≠ w →
    G.Adj c l1 → G.Adj c l2 → G.Adj c u → G.Adj u w →
    ¬ G.Adj l1 l2 → ¬ G.Adj l1 u → ¬ G.Adj l1 w →
    ¬ G.Adj l2 u → ¬ G.Adj l2 w → ¬ G.Adj c w →
    False

/-- Structural configuration of the `DomK3 (F)` Star Theorem setting. -/
structure StarConfig (G : SimpleGraph V) where
  K : Finset V
  hK_clique : G.IsClique (K : Set V)
  s : ℕ
  C : Fin s → Finset V
  v : Fin s → V
  hC_disj : ∀ i j : Fin s, i ≠ j → ∀ x ∈ C i, x ∉ C j
  hC_no_edge : ∀ i j : Fin s, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y
  hC_v_no_edge : ∀ i j : Fin s, i ≠ j → ∀ x ∈ C i, ¬ G.Adj x (v j)
  hC_not_K : ∀ i : Fin s, ∀ x ∈ C i, x ∉ K
  hv_not_K : ∀ i : Fin s, v i ∉ K
  hv_not_C : ∀ i j : Fin s, v i ∉ C j
  hv_inj : Function.Injective v
  hv_clique : ∀ i j : Fin s, i ≠ j → G.Adj (v i) (v j)
  hB_complete : ∀ i : Fin s, ∀ x ∈ C i, G.Adj (v i) x
  hS_nonempty : ∀ j : Fin s, ∃ k ∈ K, ∃ b ∈ C j, G.Adj k b
  /-- Private block witness map `p(k)` for each `k ∈ K` (`T2-A` / `F1`). -/
  priv : V → Fin s
  priv_adj : ∀ k ∈ K, ∃ a ∈ C (priv k), G.Adj k a
  priv_only : ∀ k ∈ K, ∀ k' ∈ K, k' ≠ k → ∀ a ∈ C (priv k), ¬ G.Adj k' a

namespace StarConfig

variable {G : SimpleGraph V} (cfg : StarConfig G)

/-- A block `j` is *private* if `j = cfg.priv k` for some `k ∈ cfg.K`. -/
def IsPrivate (j : Fin cfg.s) : Prop :=
  ∃ k ∈ cfg.K, cfg.priv k = j

/-- Injectivity of `cfg.priv` on `cfg.K`. -/
lemma priv_injOn {k₁ k₂ : V} (hk₁ : k₁ ∈ cfg.K) (hk₂ : k₂ ∈ cfg.K)
    (heq : cfg.priv k₁ = cfg.priv k₂) : k₁ = k₂ := by
  by_contra hne
  obtain ⟨a, ha, hadj⟩ := cfg.priv_adj k₂ hk₂
  have hno := cfg.priv_only k₁ hk₁ k₂ hk₂ (Ne.symm hne) a (heq ▸ ha)
  exact hno hadj

/-- **Step 2 (Shared-Block Collapse):** If `j` is not private, then there is a
single vertex `b ∈ C j` adjacent to *every* `k ∈ K`. -/
lemma shared_block_collapse (hT5 : T5Free G) (j : Fin cfg.s)
    (hj : ¬ cfg.IsPrivate j) :
    ∃ b ∈ cfg.C j, ∀ k ∈ cfg.K, G.Adj k b := by
  obtain ⟨k₁, hk₁, b, hb, hk₁b⟩ := cfg.hS_nonempty j
  refine ⟨b, hb, fun k₂ hk₂ => ?_⟩
  by_cases heq : k₂ = k₁
  · exact heq ▸ hk₁b
  · by_contra hk₂b
    have hp₁j : cfg.priv k₁ ≠ j := fun h => hj ⟨k₁, hk₁, h⟩
    have hp₂j : cfg.priv k₂ ≠ j := fun h => hj ⟨k₂, hk₂, h⟩
    have hp₁₂ : cfg.priv k₁ ≠ cfg.priv k₂ :=
      fun h => heq (cfg.priv_injOn hk₁ hk₂ h).symm
    obtain ⟨a₁, ha₁, hk₁a₁⟩ := cfg.priv_adj k₁ hk₁
    obtain ⟨a₂, ha₂, hk₂a₂⟩ := cfg.priv_adj k₂ hk₂
    -- Distinctness of `{k₁, a₁, b, k₂, a₂}`
    have h_k₁a₁ : k₁ ≠ a₁ := fun h => cfg.hC_not_K _ a₁ ha₁ (h ▸ hk₁)
    have h_k₁b : k₁ ≠ b := fun h => cfg.hC_not_K _ b hb (h ▸ hk₁)
    have h_k₁k₂ : k₁ ≠ k₂ := Ne.symm heq
    have h_k₁a₂ : k₁ ≠ a₂ := fun h => cfg.hC_not_K _ a₂ ha₂ (h ▸ hk₁)
    have h_a₁b : a₁ ≠ b := fun h => cfg.hC_disj _ _ hp₁j a₁ ha₁ (h ▸ hb)
    have h_a₁k₂ : a₁ ≠ k₂ := fun h => cfg.hC_not_K _ a₁ ha₁ (h ▸ hk₂)
    have h_a₁a₂ : a₁ ≠ a₂ := fun h => cfg.hC_disj _ _ hp₁₂ a₁ ha₁ (h ▸ ha₂)
    have h_bk₂ : b ≠ k₂ := fun h => cfg.hC_not_K _ b hb (h ▸ hk₂)
    have h_ba₂ : b ≠ a₂ := fun h => cfg.hC_disj _ _ hp₂j.symm b hb (h ▸ ha₂)
    have h_k₂a₂ : k₂ ≠ a₂ := fun h => cfg.hC_not_K _ a₂ ha₂ (h ▸ hk₂)
    -- Induced `T_5` with center `k₁`, leaves `a₁, b`, arm `k₂ - a₂`.
    exact hT5 k₁ a₁ b k₂ a₂
      h_k₁a₁ h_k₁b h_k₁k₂ h_k₁a₂
      h_a₁b h_a₁k₂ h_a₁a₂
      h_bk₂ h_ba₂ h_k₂a₂
      hk₁a₁ hk₁b (cfg.hK_clique hk₁ hk₂ h_k₁k₂) hk₂a₂
      (cfg.hC_no_edge _ _ hp₁j a₁ ha₁ b hb)
      (fun h => cfg.priv_only k₁ hk₁ k₂ hk₂ heq a₁ ha₁ h.symm)
      (cfg.hC_no_edge _ _ hp₁₂ a₁ ha₁ a₂ ha₂)
      (fun h => hk₂b h.symm)
      (cfg.hC_no_edge _ _ hp₂j.symm b hb a₂ ha₂)
      (cfg.priv_only k₂ hk₂ k₁ hk₁ h_k₁k₂ a₂ ha₂)

/-- **Claim 3a:** If `j` is non-private and `b ∈ C j` is complete to `K`, then
for any distinct `k_α, k_β ∈ K`, `¬ G.Adj k_α (v (priv k_β))`. -/
lemma not_adj_cut_other (hT5 : T5Free G) {j : Fin cfg.s} {b : V}
    (hb : b ∈ cfg.C j) (hj : ¬ cfg.IsPrivate j)
    (hbK : ∀ k ∈ cfg.K, G.Adj k b)
    {kα kβ : V} (hα : kα ∈ cfg.K) (hβ : kβ ∈ cfg.K) (hαβ : kα ≠ kβ) :
    ¬ G.Adj kα (cfg.v (cfg.priv kβ)) := by
  intro hadj
  have hpαj : cfg.priv kα ≠ j := fun h => hj ⟨kα, hα, h⟩
  have hpβj : cfg.priv kβ ≠ j := fun h => hj ⟨kβ, hβ, h⟩
  have hpαβ : cfg.priv kα ≠ cfg.priv kβ :=
    fun h => hαβ (cfg.priv_injOn hα hβ h)
  obtain ⟨aα, haα, hkαaα⟩ := cfg.priv_adj kα hα
  obtain ⟨aβ, haβ, _⟩ := cfg.priv_adj kβ hβ
  -- Distinctness of `{kα, aα, b, v (priv kβ), aβ}`
  have h_kαaα : kα ≠ aα := fun h => cfg.hC_not_K _ aα haα (h ▸ hα)
  have h_kαb : kα ≠ b := fun h => cfg.hC_not_K _ b hb (h ▸ hα)
  have h_kαvβ : kα ≠ cfg.v (cfg.priv kβ) := fun h => cfg.hv_not_K _ (h ▸ hα)
  have h_kαaβ : kα ≠ aβ := fun h => cfg.hC_not_K _ aβ haβ (h ▸ hα)
  have h_aαb : aα ≠ b := fun h => cfg.hC_disj _ _ hpαj aα haα (h ▸ hb)
  have h_aαvβ : aα ≠ cfg.v (cfg.priv kβ) := fun h => cfg.hv_not_C _ _ (h ▸ haα)
  have h_aαaβ : aα ≠ aβ := fun h => cfg.hC_disj _ _ hpαβ aα haα (h ▸ haβ)
  have h_bvβ : b ≠ cfg.v (cfg.priv kβ) := fun h => cfg.hv_not_C _ _ (h ▸ hb)
  have h_baβ : b ≠ aβ := fun h => cfg.hC_disj _ _ hpβj.symm b hb (h ▸ haβ)
  have h_vβaβ : cfg.v (cfg.priv kβ) ≠ aβ := fun h => cfg.hv_not_C _ _ (h ▸ haβ)
  -- Induced `T_5` with center `kα`, leaves `aα, b`, arm `v(priv kβ) - aβ`.
  exact hT5 kα aα b (cfg.v (cfg.priv kβ)) aβ
    h_kαaα h_kαb h_kαvβ h_kαaβ
    h_aαb h_aαvβ h_aαaβ
    h_bvβ h_baβ h_vβaβ
    hkαaα (hbK kα hα) hadj (cfg.hB_complete _ aβ haβ)
    (cfg.hC_no_edge _ _ hpαj aα haα b hb)
    (cfg.hC_v_no_edge _ _ hpαβ aα haα)
    (cfg.hC_no_edge _ _ hpαβ aα haα aβ haβ)
    (cfg.hC_v_no_edge _ _ hpβj.symm b hb)
    (cfg.hC_no_edge _ _ hpβj.symm b hb aβ haβ)
    (cfg.priv_only kβ hβ kα hα hαβ aβ haβ)

/-- **Claim 3b:** In the presence of a non-private block `j`, `G.Adj k₂ (v (priv k₂))`. -/
lemma adj_cut_self (hP5 : P5Free G) (hT5 : T5Free G) {j : Fin cfg.s} {b : V}
    (hb : b ∈ cfg.C j) (hj : ¬ cfg.IsPrivate j)
    (hbK : ∀ k ∈ cfg.K, G.Adj k b)
    {k₁ k₂ : V} (h₁ : k₁ ∈ cfg.K) (h₂ : k₂ ∈ cfg.K) (h₁₂ : k₁ ≠ k₂) :
    G.Adj k₂ (cfg.v (cfg.priv k₂)) := by
  by_contra hk₂v₂
  have hp₁j : cfg.priv k₁ ≠ j := fun h => hj ⟨k₁, h₁, h⟩
  have hp₂j : cfg.priv k₂ ≠ j := fun h => hj ⟨k₂, h₂, h⟩
  have hp₁₂ : cfg.priv k₁ ≠ cfg.priv k₂ :=
    fun h => h₁₂ (cfg.priv_injOn h₁ h₂ h)
  obtain ⟨a₂, ha₂, hk₂a₂⟩ := cfg.priv_adj k₂ h₂
  -- Distinctness of `{b, k₂, a₂, v₂, v₁}`
  have h_bk₂ : b ≠ k₂ := fun h => cfg.hC_not_K _ b hb (h ▸ h₂)
  have h_ba₂ : b ≠ a₂ := fun h => cfg.hC_disj _ _ hp₂j.symm b hb (h ▸ ha₂)
  have h_bv₂ : b ≠ cfg.v (cfg.priv k₂) := fun h => cfg.hv_not_C _ _ (h ▸ hb)
  have h_bv₁ : b ≠ cfg.v (cfg.priv k₁) := fun h => cfg.hv_not_C _ _ (h ▸ hb)
  have h_k₂a₂ : k₂ ≠ a₂ := fun h => cfg.hC_not_K _ a₂ ha₂ (h ▸ h₂)
  have h_k₂v₂ : k₂ ≠ cfg.v (cfg.priv k₂) := fun h => cfg.hv_not_K _ (h ▸ h₂)
  have h_k₂v₁ : k₂ ≠ cfg.v (cfg.priv k₁) := fun h => cfg.hv_not_K _ (h ▸ h₂)
  have h_a₂v₂ : a₂ ≠ cfg.v (cfg.priv k₂) := fun h => cfg.hv_not_C _ _ (h ▸ ha₂)
  have h_a₂v₁ : a₂ ≠ cfg.v (cfg.priv k₁) := fun h => cfg.hv_not_C _ _ (h ▸ ha₂)
  have h_v₂v₁ : cfg.v (cfg.priv k₂) ≠ cfg.v (cfg.priv k₁) :=
    fun h => hp₁₂ (cfg.hv_inj h.symm)
  -- Induced `P_5`: `b - k₂ - a₂ - v₂ - v₁`
  exact hP5 b k₂ a₂ (cfg.v (cfg.priv k₂)) (cfg.v (cfg.priv k₁))
    h_bk₂ h_ba₂ h_bv₂ h_bv₁
    h_k₂a₂ h_k₂v₂ h_k₂v₁
    h_a₂v₂ h_a₂v₁ h_v₂v₁
    (hbK k₂ h₂).symm hk₂a₂ (cfg.hB_complete _ a₂ ha₂).symm
    (cfg.hv_clique _ _ hp₁₂.symm)
    (cfg.hC_no_edge _ _ hp₂j.symm b hb a₂ ha₂)
    (cfg.hC_v_no_edge _ _ hp₂j.symm b hb)
    (cfg.hC_v_no_edge _ _ hp₁j.symm b hb)
    hk₂v₂
    (cfg.not_adj_cut_other hT5 hb hj hbK h₂ h₁ h₁₂.symm)
    (cfg.hC_v_no_edge _ _ hp₁₂.symm a₂ ha₂)

/-- **Claim 3c:** When `|K| ≥ 3`, no non-private leaf block exists. -/
lemma no_non_private_block (hP5 : P5Free G) (hT5 : T5Free G)
    (hK3 : 3 ≤ cfg.K.card) (j : Fin cfg.s) : cfg.IsPrivate j := by
  classical
  by_contra hj
  obtain ⟨b, hb, hbK⟩ := cfg.shared_block_collapse hT5 j hj
  -- Extract three distinct vertices `k₁, k₂, k₃ ∈ K`
  obtain ⟨k₁, h₁⟩ := Finset.card_pos.mp (by omega : 0 < cfg.K.card)
  have hc₁ : 2 ≤ (cfg.K.erase k₁).card := by
    rw [Finset.card_erase_of_mem h₁]; omega
  obtain ⟨k₂, h₂'⟩ := Finset.card_pos.mp (by omega : 0 < (cfg.K.erase k₁).card)
  have h₁₂ : k₁ ≠ k₂ := (Finset.ne_of_mem_erase h₂').symm
  have h₂ : k₂ ∈ cfg.K := Finset.mem_of_mem_erase h₂'
  have hc₂ : 1 ≤ ((cfg.K.erase k₁).erase k₂).card := by
    rw [Finset.card_erase_of_mem h₂']; omega
  obtain ⟨k₃, h₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((cfg.K.erase k₁).erase k₂).card)
  have h₂₃ : k₂ ≠ k₃ := (Finset.ne_of_mem_erase h₃').symm
  have h₃'' : k₃ ∈ cfg.K.erase k₁ := Finset.mem_of_mem_erase h₃'
  have h₁₃ : k₁ ≠ k₃ := (Finset.ne_of_mem_erase h₃'').symm
  have h₃ : k₃ ∈ cfg.K := Finset.mem_of_mem_erase h₃''
  have hp₂₃ : cfg.priv k₂ ≠ cfg.priv k₃ :=
    fun h => h₂₃ (cfg.priv_injOn h₂ h₃ h)
  obtain ⟨a₃, ha₃, _⟩ := cfg.priv_adj k₃ h₃
  -- Distinctness of `{k₁, k₂, v₂, v₃, a₃}`
  have h_k₁v₂ : k₁ ≠ cfg.v (cfg.priv k₂) := fun h => cfg.hv_not_K _ (h ▸ h₁)
  have h_k₁v₃ : k₁ ≠ cfg.v (cfg.priv k₃) := fun h => cfg.hv_not_K _ (h ▸ h₁)
  have h_k₁a₃ : k₁ ≠ a₃ := fun h => cfg.hC_not_K _ a₃ ha₃ (h ▸ h₁)
  have h_k₂v₂ : k₂ ≠ cfg.v (cfg.priv k₂) := fun h => cfg.hv_not_K _ (h ▸ h₂)
  have h_k₂v₃ : k₂ ≠ cfg.v (cfg.priv k₃) := fun h => cfg.hv_not_K _ (h ▸ h₂)
  have h_k₂a₃ : k₂ ≠ a₃ := fun h => cfg.hC_not_K _ a₃ ha₃ (h ▸ h₂)
  have h_v₂v₃ : cfg.v (cfg.priv k₂) ≠ cfg.v (cfg.priv k₃) :=
    fun h => hp₂₃ (cfg.hv_inj h)
  have h_v₂a₃ : cfg.v (cfg.priv k₂) ≠ a₃ := fun h => cfg.hv_not_C _ _ (h ▸ ha₃)
  have h_v₃a₃ : cfg.v (cfg.priv k₃) ≠ a₃ := fun h => cfg.hv_not_C _ _ (h ▸ ha₃)
  -- Induced `P_5`: `k₁ - k₂ - v₂ - v₃ - a₃`
  exact hP5 k₁ k₂ (cfg.v (cfg.priv k₂)) (cfg.v (cfg.priv k₃)) a₃
    h₁₂ h_k₁v₂ h_k₁v₃ h_k₁a₃
    h_k₂v₂ h_k₂v₃ h_k₂a₃
    h_v₂v₃ h_v₂a₃ h_v₃a₃
    (cfg.hK_clique h₁ h₂ h₁₂)
    (cfg.adj_cut_self hP5 hT5 hb hj hbK h₁ h₂ h₁₂)
    (cfg.hv_clique _ _ hp₂₃)
    (cfg.hB_complete _ a₃ ha₃)
    (cfg.not_adj_cut_other hT5 hb hj hbK h₁ h₂ h₁₂)
    (cfg.not_adj_cut_other hT5 hb hj hbK h₁ h₃ h₁₃)
    (cfg.priv_only k₃ h₃ k₁ h₁ h₁₃ a₃ ha₃)
    (cfg.not_adj_cut_other hT5 hb hj hbK h₂ h₃ h₂₃)
    (cfg.priv_only k₃ h₃ k₂ h₂ h₂₃ a₃ ha₃)
    (fun h => cfg.hC_v_no_edge _ _ hp₂₃.symm a₃ ha₃ h.symm)

/-- **`DomK3 (F)` Closed Unconditionally (`s = |K|`, every block private singleton).** -/
theorem domK3_F_closed (hP5 : P5Free G) (hT5 : T5Free G) (hK3 : 3 ≤ cfg.K.card) :
    (∀ j : Fin cfg.s, ∃! k, k ∈ cfg.K ∧ cfg.priv k = j) ∧
    cfg.s = cfg.K.card := by
  have hpriv : ∀ j : Fin cfg.s, ∃! k, k ∈ cfg.K ∧ cfg.priv k = j := by
    intro j
    obtain ⟨k, hk, hpk⟩ := cfg.no_non_private_block hP5 hT5 hK3 j
    refine ⟨k, ⟨hk, hpk⟩, fun k' ⟨hk', hpk'⟩ => ?_⟩
    exact cfg.priv_injOn hk' hk (hpk'.trans hpk.symm)
  have hcard : cfg.s = cfg.K.card := by
    classical
    have hbij : Finset.image cfg.priv cfg.K = Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact cfg.no_non_private_block hP5 hT5 hK3 j
    have hinj : Set.InjOn cfg.priv (cfg.K : Set V) :=
      fun _ hk₁ _ hk₂ h => cfg.priv_injOn hk₁ hk₂ h
    have := Finset.card_image_of_injOn hinj
    rw [hbij, Finset.card_univ, Fintype.card_fin] at this
    exact this
  exact ⟨hpriv, hcard⟩

end StarConfig

end ProofGen.Conjecture199.DomK3F
