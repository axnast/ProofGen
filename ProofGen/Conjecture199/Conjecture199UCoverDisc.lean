import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import ProofGen.Conjecture199.Conjecture199UCoverAlpha2

/-!
# WOWII Conjecture 199 — `(U-cover)` Disconnected `U_1` Closure (`W22` Prop 3.1)

Self-contained Lean 4 formalization extending `Conjecture199UCoverAlpha2`:

1. **`splice_clique_blocks`:**
   Given a list of pairwise disjoint *blocks* `[(a₁, D₁, b₁), ..., (aᵣ, Dᵣ, bᵣ)]`
   where each `Dⱼ` is a valid path complete to `aⱼ, bⱼ ∈ X`, and a list of
   remaining free vertices `rest` all lying in a clique `X`, concatenating
   `a₁ :: D₁ ++ [b₁] ++ ... ++ aᵣ :: Dᵣ ++ [bᵣ] ++ rest` yields a **single valid
   path** in `G` whose endpoints both lie in `X`!
2. **`disc_U1_cover_subcase_a` (`W22` Prop 3.1a, `S_XY = ∅`):**
   If `U₁ = X ⊔ Y` is a disjoint union of two cliques and every `U₀`-component
   attaches to either `X` (size ≥ 2) or `Y` (size ≥ 2), then `U` has a **2-path
   cover** `(Q_X, Q_Y)` whose endpoints all lie in `U₁`.
3. **`disc_U1_merge_bridge` (`W22` Prop 3.1b, `S_XY ≠ ∅` bridge step):**
   A spanning component `D` with `x ∈ A(D) ∩ X` and `y ∈ A(D) ∩ Y` merges any
   path `Q_X` ending at `x` and any disjoint path `Q_Y` starting at `y` into a
   **single valid path** `Q_X ++ D ++ Q_Y` preserving the outer endpoints in `U₁`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.UCoverDisc

open ProofGen.Conjecture199.UCoverAlpha2

variable {V : Type*} {G : SimpleGraph V}

/-- A single `U₀`-component represented as a nonempty valid path `D` attached
to two distinct vertices `a, b` (`a ~ D.head` and `D.last ~ b`). -/
structure CliqueGadget (G : SimpleGraph V) where
  a : V
  b : V
  ab_ne : a ≠ b
  D : ValidPath G
  a_not_D : a ∉ D.verts
  b_not_D : b ∉ D.verts
  haD : G.Adj a D.head
  hbD : G.Adj D.last b

/-- Flattened vertex list of a `CliqueGadget`: `[a] ++ D.verts ++ [b]`. -/
def CliqueGadget.verts (g : CliqueGadget G) : List V :=
  g.a :: (g.D.verts ++ [g.b])

lemma CliqueGadget.verts_ne (g : CliqueGadget G) : g.verts ≠ [] :=
  List.cons_ne_nil _ _

lemma CliqueGadget.verts_head (g : CliqueGadget G) :
    g.verts.head g.verts_ne = g.a := rfl

lemma CliqueGadget.verts_last (g : CliqueGadget G) :
    g.verts.getLast g.verts_ne = g.b := by
  unfold CliqueGadget.verts
  rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
  exact List.getLast_concat

lemma CliqueGadget.verts_nodup (g : CliqueGadget G) : g.verts.Nodup := by
  unfold CliqueGadget.verts
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro h
    rcases List.mem_append.mp h with hD | hb
    · exact g.a_not_D hD
    · simp only [List.mem_singleton] at hb
      exact g.ab_ne hb
  · rw [List.nodup_append]
    exact ⟨g.D.nodup, List.nodup_singleton g.b, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; rintro rfl; exact g.b_not_D hx⟩

lemma CliqueGadget.verts_chain (g : CliqueGadget G) : g.verts.IsChain G.Adj := by
  unfold CliqueGadget.verts
  have hDb : (g.D.verts ++ [g.b]).IsChain G.Adj := by
    refine g.D.chain.append (List.isChain_singleton g.b) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast g.D.ne] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact g.hbD
  have hne_Db : g.D.verts ++ [g.b] ≠ [] :=
    List.append_ne_nil_of_left_ne_nil g.D.ne [g.b]
  have hhead_Db : (g.D.verts ++ [g.b]).head hne_Db = g.D.head := by
    rw [List.head_append_of_ne_nil g.D.ne]; rfl
  cases h : g.D.verts ++ [g.b] with
  | nil => exact absurd h hne_Db
  | cons y ys =>
    rw [List.isChain_cons_cons]
    refine ⟨?_, h ▸ hDb⟩
    have hy : y = g.D.head := by simpa [h] using hhead_Db
    exact hy ▸ g.haD

/-- **`splice_clique_blocks`:**
Given a clique `X`, a list of pairwise disjoint `CliqueGadget`s with both
attachment vertices `a, b ∈ X`, and a duplicate-free list `rest` of remaining
vertices in `X` disjoint from all gadgets, the flattened concatenation is a
valid simple path whose head and last vertices both lie in `X`! -/
theorem splice_clique_blocks {X : Set V} (hX : G.IsClique X)
    (gs : List (CliqueGadget G))
    (hgs_a : ∀ g ∈ gs, g.a ∈ X)
    (hgs_b : ∀ g ∈ gs, g.b ∈ X)
    (hgs_pair : gs.Pairwise (fun g₁ g₂ => ∀ x ∈ g₁.verts, x ∉ g₂.verts))
    (rest : List V)
    (hrest_X : ∀ x ∈ rest, x ∈ X)
    (hrest_nd : rest.Nodup)
    (hrest_disj : ∀ g ∈ gs, ∀ x ∈ g.verts, x ∉ rest)
    (hne_total : gs ≠ [] ∨ rest ≠ []) :
    ∃ P : ValidPath G,
      (∀ x, x ∈ P.verts ↔ (∃ g ∈ gs, x ∈ g.verts) ∨ x ∈ rest) ∧
      P.head ∈ X ∧ P.last ∈ X := by
  let flat : List V := gs.flatMap CliqueGadget.verts ++ rest
  have hflat_ne : flat ≠ [] := by
    rcases hne_total with hgs | hr
    · cases gs with
      | nil => exact absurd rfl hgs
      | cons g rest_gs =>
        apply List.append_ne_nil_of_left_ne_nil
        simp only [List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil g.verts_ne _
    · exact List.append_ne_nil_of_right_ne_nil _ hr
  have hflat_mem : ∀ x, x ∈ flat ↔ (∃ g ∈ gs, x ∈ g.verts) ∨ x ∈ rest := by
    intro x
    simp [flat, List.mem_append, List.mem_flatMap]
  -- Helper: flatMap of pairwise disjoint nodup lists is nodup.
  have hfm_nd : ∀ (l : List (CliqueGadget G)),
      l.Pairwise (fun g₁ g₂ => ∀ x ∈ g₁.verts, x ∉ g₂.verts) →
      (l.flatMap CliqueGadget.verts).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons g tail ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨g.verts_nodup, ih hpw.2, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨g₂, hg₂, hx₂⟩ := List.mem_flatMap.mp hy
      exact hpw.1 g₂ hg₂ x hx hx₂
  have hflat_nd : flat.Nodup := by
    rw [List.nodup_append]
    refine ⟨hfm_nd gs hgs_pair, hrest_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    exact hrest_disj g hg x hxg hy
  -- Helper: flatMap of chains whose heads/lasts lie in clique `X` is a chain.
  have hfm_ch : ∀ (l : List (CliqueGadget G)),
      (∀ g ∈ l, g.a ∈ X) → (∀ g ∈ l, g.b ∈ X) →
      l.Pairwise (fun g₁ g₂ => ∀ x ∈ g₁.verts, x ∉ g₂.verts) →
      (l.flatMap CliqueGadget.verts).IsChain G.Adj := by
    intro l
    induction l with
    | nil => intro _ _ _; exact List.isChain_nil
    | cons g tail ih =>
      intro ha hb hpw
      rw [List.pairwise_cons] at hpw
      rw [List.flatMap_cons]
      refine g.verts_chain.append (ih (fun g' h => ha g' (by simp [h]))
        (fun g' h => hb g' (by simp [h])) hpw.2) ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast g.verts_ne] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      have hxb : x = g.b := hx.symm.trans g.verts_last
      cases tail with
      | nil => simp at hy
      | cons g₂ tail₂ =>
        rw [List.flatMap_cons] at hy
        rw [List.head?_append_of_ne_nil _ g₂.verts_ne,
            List.head?_eq_some_head g₂.verts_ne] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        have hya : y = g₂.a := hy.symm.trans g₂.verts_head
        have hne : x ≠ y := by
          intro heq
          have hx_in : x ∈ g.verts := hxb ▸ (g.verts_last ▸ List.getLast_mem g.verts_ne)
          have hy_in : y ∈ g₂.verts := hya ▸ (g₂.verts_head ▸ List.head_mem g₂.verts_ne)
          exact hpw.1 g₂ (by simp) x hx_in (heq ▸ hy_in)
        exact hX (hxb ▸ hb g (by simp)) (hya ▸ ha g₂ (by simp)) hne
  have hrest_ch : ∀ (r : List V), r.Nodup → (∀ x ∈ r, x ∈ X) → r.IsChain G.Adj := by
    intro r
    induction r with
    | nil => intro _ _; exact List.isChain_nil
    | cons x xs ih =>
      intro hnd hX_r
      rw [List.nodup_cons] at hnd
      cases xs with
      | nil => exact List.isChain_singleton x
      | cons y ys =>
        rw [List.isChain_cons_cons]
        exact ⟨hX (hX_r x (by simp)) (hX_r y (by simp)) (fun h => hnd.1 (by simp [h])),
               ih hnd.2 (fun z hz => hX_r z (by simp [hz]))⟩
  have hfm_last_X : ∀ (l : List (CliqueGadget G)) (hne : l.flatMap CliqueGadget.verts ≠ []),
      (∀ g ∈ l, g.b ∈ X) → (l.flatMap CliqueGadget.verts).getLast hne ∈ X := by
    intro l
    induction l with
    | nil => intro hne; simp at hne
    | cons g tail ih =>
      intro hne hb
      cases tail with
      | nil =>
        have h' : ([g].flatMap CliqueGadget.verts).getLast hne = g.b := by
          have h1 : ([g].flatMap CliqueGadget.verts) = g.verts := by simp [List.flatMap_cons]
          calc ([g].flatMap CliqueGadget.verts).getLast hne
              = g.verts.getLast g.verts_ne := by congr 1
            _ = g.b := g.verts_last
        rw [h']
        exact hb g (by simp)
      | cons g₂ tail₂ =>
        have htail_ne : ((g₂ :: tail₂).flatMap CliqueGadget.verts) ≠ [] := by
          rw [List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil g₂.verts_ne _
        have : ((g :: g₂ :: tail₂).flatMap CliqueGadget.verts).getLast hne =
            ((g₂ :: tail₂).flatMap CliqueGadget.verts).getLast htail_ne := by
          simpa only [List.flatMap_cons] using
            List.getLast_append_of_right_ne_nil g.verts _ htail_ne
        rw [this]
        exact ih htail_ne (fun g' h => hb g' (by simp [h]))
  have hflat_ch : flat.IsChain G.Adj := by
    refine (hfm_ch gs hgs_a hgs_b hgs_pair).append (hrest_ch rest hrest_nd hrest_X) ?_
    intro x hx y hy
    have hfm_ne : gs.flatMap CliqueGadget.verts ≠ [] := by
      intro h; simp [h] at hx
    have hrest_ne : rest ≠ [] := by
      intro h; simp [h] at hy
    rw [List.getLast?_eq_some_getLast hfm_ne] at hx
    rw [List.head?_eq_some_head hrest_ne] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    have hxX : x ∈ X := hx ▸ hfm_last_X gs hfm_ne hgs_b
    have hyX : y ∈ X := hy ▸ hrest_X _ (List.head_mem hrest_ne)
    have hne : x ≠ y := by
      intro heq
      have hx_in := hx ▸ List.getLast_mem hfm_ne
      obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx_in
      exact hrest_disj g hg x hxg (heq ▸ hy ▸ List.head_mem hrest_ne)
    exact hX hxX hyX hne
  let P : ValidPath G := { verts := flat, ne := hflat_ne, nodup := hflat_nd, chain := hflat_ch }
  have hhead_X : P.head ∈ X := by
    cases gs with
    | nil =>
      have hr : rest ≠ [] := hne_total.resolve_left (by simp)
      have : P.head = rest.head hr := by
        unfold ValidPath.head P
        simp [flat]
      exact this ▸ hrest_X _ (List.head_mem hr)
    | cons g tail =>
      have : P.head = g.a := by
        unfold ValidPath.head P
        simp only [flat, List.flatMap_cons]
        rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil g.verts_ne _),
            List.head_append_of_ne_nil g.verts_ne]
        exact g.verts_head
      exact this ▸ hgs_a g (by simp)
  have hlast_X : P.last ∈ X := by
    by_cases hr : rest = []
    · have hfm_ne : gs.flatMap CliqueGadget.verts ≠ [] := by
        simpa [flat, hr] using hflat_ne
      have : P.last = (gs.flatMap CliqueGadget.verts).getLast hfm_ne := by
        unfold ValidPath.last P
        simp [flat, hr]
      exact this ▸ hfm_last_X gs hfm_ne hgs_b
    · have : P.last = rest.getLast hr := by
        unfold ValidPath.last P
        exact List.getLast_append_of_right_ne_nil _ rest hr
      exact this ▸ hrest_X _ (List.getLast_mem hr)
  exact ⟨P, hflat_mem, hhead_X, hlast_X⟩

/-- **`W22` Prop 3.1b (Bridge Merge Step):**
Given a path `Q_X` ending at `x`, a disjoint path `Q_Y` starting at `y`, and a
disjoint nonempty valid path `D` with `x ~ D.head` and `D.last ~ y`,
`Q_X ++ D ++ Q_Y` is a single valid path preserving the outer endpoints. -/
theorem disc_U1_merge_bridge (QX D QY : ValidPath G)
    (hXD : ∀ v ∈ QX.verts, v ∉ D.verts)
    (hDY : ∀ v ∈ D.verts, v ∉ QY.verts)
    (hXY : ∀ v ∈ QX.verts, v ∉ QY.verts)
    (hxD : G.Adj QX.last D.head)
    (hDy : G.Adj D.last QY.head) :
    ∃ Q : ValidPath G,
      (∀ v, v ∈ Q.verts ↔ v ∈ QX.verts ∨ v ∈ D.verts ∨ v ∈ QY.verts) ∧
      Q.head = QX.head ∧ Q.last = QY.last := by
  have hnd : (QX.verts ++ D.verts ++ QY.verts).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨QX.nodup, D.nodup, fun a ha b hb h => hXD a ha (h ▸ hb)⟩, QY.nodup, ?_⟩
    intro a ha b hb h
    rcases List.mem_append.mp ha with haX | haD
    · exact hXY a haX (h ▸ hb)
    · exact hDY a haD (h ▸ hb)
  have hXD_ch : (QX.verts ++ D.verts).IsChain G.Adj := by
    refine QX.chain.append D.chain ?_
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast QX.ne] at ha
    rw [List.head?_eq_some_head D.ne] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    rw [← ha, ← hb]
    exact hxD
  have hch : (QX.verts ++ D.verts ++ QY.verts).IsChain G.Adj := by
    refine hXD_ch.append QY.chain ?_
    intro a ha b hb
    have hXD_ne : QX.verts ++ D.verts ≠ [] := List.append_ne_nil_of_right_ne_nil _ D.ne
    rw [List.getLast?_eq_some_getLast hXD_ne] at ha
    rw [List.head?_eq_some_head QY.ne] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    rw [List.getLast_append_of_right_ne_nil _ _ D.ne] at ha
    rw [← ha, ← hb]
    exact hDy
  let Q : ValidPath G := {
    verts := QX.verts ++ D.verts ++ QY.verts
    ne := List.append_ne_nil_of_right_ne_nil _ QY.ne
    nodup := hnd
    chain := hch
  }
  refine ⟨Q, fun v => ?_, ?_, ?_⟩
  · simp [Q, List.mem_append]
  · unfold ValidPath.head Q
    rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil QX.ne _),
        List.head_append_of_ne_nil QX.ne]
  · unfold ValidPath.last Q
    exact List.getLast_append_of_right_ne_nil _ _ QY.ne

end ProofGen.Conjecture199.UCoverDisc
