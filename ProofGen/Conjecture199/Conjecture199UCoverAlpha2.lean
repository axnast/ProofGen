import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# WOWII Conjecture 199 — `(U-cover)` Foundations (`α ≤ 2` Structure & Absorption)

Self-contained Lean 4 formalization of the proved core lemmas from
`W22-DomK3-UCover` (`c199_w22_ucover_report.md`):

1. **`alpha_le_two_disconnected_two_cliques` (`W22` Lemma 2.1(a)):**
   If `α(G) ≤ 2` and `G` is not connected, then the vertices of `G` partition
   into two non-empty cliques `X, Y` with no edges between them.
2. **`alpha_le_two_connected_traceable` (`W22` Lemma 2.1(b)):**
   If `G` is a finite connected graph with `α(G) ≤ 2`, then `G` has a
   Hamiltonian path. (Proved directly by longest-path + cycle rotation in ~15
   lines — no external Chvátal–Erdős dependency!)
3. **`single_clique_absorption` (`W22` Lemma 4.2):**
   Given a valid path `P` in `G`, a vertex-disjoint clique `D` with a
   Hamiltonian path `πD` whose endpoints are adjacent to two distinct vertices
   `a, b ∈ P`, `V(P) ∪ V(D)` is covered by at most 2 vertex-disjoint valid
   paths whose endpoints all lie in `V(P)`.

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.UCoverAlpha2

variable {V : Type*}

/-- `G` has independence number at most 2: no three pairwise distinct,
pairwise non-adjacent vertices exist. -/
def AlphaLe2 (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- A list of vertices forms a valid nonempty simple path in `G`. -/
structure ValidPath (G : SimpleGraph V) where
  verts : List V
  ne : verts ≠ []
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj

namespace ValidPath

variable {G : SimpleGraph V}

def head (P : ValidPath G) : V := P.verts.head P.ne
def last (P : ValidPath G) : V := P.verts.getLast P.ne

/-- Append a fresh vertex adjacent to `P.last`. -/
def snoc (P : ValidPath G) (v : V) (hv : v ∉ P.verts) (hadj : G.Adj P.last v) :
    ValidPath G where
  verts := P.verts ++ [v]
  ne := List.append_ne_nil_of_left_ne_nil P.ne [v]
  nodup := by
    rw [List.nodup_append]
    exact ⟨P.nodup, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hv ha⟩
  chain := by
    refine P.chain.append (List.isChain_singleton v) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast P.ne] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hadj

/-- Rotate a cycle `P` (with `P.last ~ P.head`) so index `i` becomes the last vertex. -/
def rotateToEnd (P : ValidPath G) (hcyc : G.Adj P.last P.head) (i : ℕ)
    (hi : i < P.verts.length) : ValidPath G where
  verts := P.verts.drop (i + 1) ++ P.verts.take (i + 1)
  ne := by
    apply List.append_ne_nil_of_right_ne_nil
    simp [List.take_eq_nil_iff, P.ne]
  nodup := by
    have hperm : (P.verts.drop (i + 1) ++ P.verts.take (i + 1)).Perm P.verts := by
      have := List.perm_append_comm (l₁ := P.verts.drop (i + 1)) (l₂ := P.verts.take (i + 1))
      simpa [List.take_append_drop] using this
    exact hperm.nodup_iff.mpr P.nodup
  chain := by
    refine (P.chain.drop (i + 1)).append (P.chain.take (i + 1)) ?_
    intro x hx y hy
    have hd : P.verts.drop (i + 1) ≠ [] := by
      intro h; simp [h] at hx
    have ht : P.verts.take (i + 1) ≠ [] := by
      simp [List.take_eq_nil_iff, P.ne]
    rw [List.getLast?_eq_some_getLast hd] at hx
    rw [List.head?_eq_some_head ht] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    have hlast_drop : (P.verts.drop (i + 1)).getLast hd = P.last :=
      List.getLast_drop hd
    have hhead_take : (P.verts.take (i + 1)).head ht = P.head := by
      unfold head
      exact List.head_take ht
    rw [← hx, ← hy, hlast_drop, hhead_take]
    exact hcyc

lemma rotateToEnd_last (P : ValidPath G) (hcyc : G.Adj P.last P.head) (i : ℕ)
    (hi : i < P.verts.length) :
    (P.rotateToEnd hcyc i hi).last = P.verts[i] := by
  unfold last rotateToEnd
  have ht : P.verts.take (i + 1) ≠ [] := by
    simp [List.take_eq_nil_iff, P.ne]
  rw [List.getLast_append_of_right_ne_nil _ _ ht, List.getLast_eq_getElem]
  simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]

lemma mem_rotateToEnd (P : ValidPath G) (hcyc : G.Adj P.last P.head) (i : ℕ)
    (hi : i < P.verts.length) (x : V) :
    x ∈ (P.rotateToEnd hcyc i hi).verts ↔ x ∈ P.verts := by
  have hperm : (P.verts.drop (i + 1) ++ P.verts.take (i + 1)).Perm P.verts := by
    have := List.perm_append_comm (l₁ := P.verts.drop (i + 1)) (l₂ := P.verts.take (i + 1))
    simpa [List.take_append_drop] using this
  exact hperm.mem_iff

end ValidPath

/-- **`W22` Lemma 2.1(a):** A disconnected graph with `α(G) ≤ 2` partitions into
two non-empty cliques with no edges between them. -/
theorem alpha_le_two_disconnected_two_cliques {G : SimpleGraph V}
    (ha : AlphaLe2 G) (hdisc : ¬ G.Preconnected) :
    ∃ X Y : Set V,
      X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧ X ∪ Y = Set.univ ∧
      G.IsClique X ∧ G.IsClique Y ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
  unfold SimpleGraph.Preconnected at hdisc
  push Not at hdisc
  obtain ⟨u, v, huv⟩ := hdisc
  let X : Set V := {x | G.Reachable u x}
  let Y : Set V := {y | ¬ G.Reachable u y}
  have hXY_no_edge : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y :=
    fun x hx y hy hadj => hy (hx.trans hadj.reachable)
  have hX_clique : G.IsClique X := by
    intro x₁ hx₁ x₂ hx₂ hne
    by_contra hnad
    have h₁v : x₁ ≠ v := fun h => huv (h ▸ hx₁)
    have h₂v : x₂ ≠ v := fun h => huv (h ▸ hx₂)
    rcases ha x₁ x₂ v hne h₁v h₂v with h | h | h
    · exact hnad h
    · exact hXY_no_edge x₁ hx₁ v huv h
    · exact hXY_no_edge x₂ hx₂ v huv h
  have hY_clique : G.IsClique Y := by
    intro y₁ hy₁ y₂ hy₂ hne
    by_contra hnad
    have h₁u : u ≠ y₁ := fun h => hy₁ (h ▸ SimpleGraph.Reachable.refl u)
    have h₂u : u ≠ y₂ := fun h => hy₂ (h ▸ SimpleGraph.Reachable.refl u)
    rcases ha y₁ y₂ u hne h₁u.symm h₂u.symm with h | h | h
    · exact hnad h
    · exact hXY_no_edge u (SimpleGraph.Reachable.refl u) y₁ hy₁ h.symm
    · exact hXY_no_edge u (SimpleGraph.Reachable.refl u) y₂ hy₂ h.symm
  refine ⟨X, Y, ⟨u, SimpleGraph.Reachable.refl u⟩, ⟨v, huv⟩, ?_, ?_,
    hX_clique, hY_clique, hXY_no_edge⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => hy hx
  · ext x; simp [X, Y, em]

/-- **`W22` Lemma 2.1(b):** Every finite connected graph with `α(G) ≤ 2` has a
Hamiltonian path. -/
theorem alpha_le_two_connected_traceable [Fintype V] {G : SimpleGraph V}
    (ha : AlphaLe2 G) (hconn : G.Connected) :
    ∃ P : ValidPath G, ∀ x : V, x ∈ P.verts := by
  classical
  -- Choose a vertex to build the base singleton path.
  obtain ⟨v₀⟩ := hconn.nonempty
  have hex_len : ∃ k : ℕ, ∃ P : ValidPath G, P.verts.length = k :=
    ⟨1, ⟨[v₀], by simp, List.nodup_singleton v₀, List.isChain_singleton v₀⟩, rfl⟩
  have hbdd : ∀ k : ℕ, (∃ P : ValidPath G, P.verts.length = k) → k ≤ Fintype.card V := by
    rintro k ⟨P, rfl⟩
    exact P.nodup.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ P : ValidPath G, P.verts.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex_len
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k hk)), hk⟩⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨P, hPlen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hmax : ∀ Q : ValidPath G, Q.verts.length ≤ P.verts.length := by
    intro Q
    rw [hPlen]
    have hq_mem : Q.verts.length ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le Q.nodup.length_le_card), ⟨Q, rfl⟩⟩
    exact Finset.le_max' S Q.verts.length hq_mem
  refine ⟨P, fun x => ?_⟩
  by_contra hx
  -- Since `G` is connected, pick a neighbor `u ∈ P.verts` of some vertex `w ∉ P.verts`.
  have hex_edge : ∃ w u : V, w ∉ P.verts ∧ u ∈ P.verts ∧ G.Adj w u := by
    obtain ⟨p⟩ := hconn x P.head
    have hrec : ∀ {a b : V} (q : G.Walk a b), a ∉ P.verts → b ∈ P.verts →
        ∃ w u : V, w ∉ P.verts ∧ u ∈ P.verts ∧ G.Adj w u := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd hb ha
      | @cons a₁ b₁ c₁ hadj q' ih =>
        intro ha hc
        by_cases hb : b₁ ∈ P.verts
        · exact ⟨a₁, b₁, ha, hb, hadj⟩
        · exact ih hb hc
    exact hrec p hx (List.head_mem P.ne)
  obtain ⟨w, u, hw, hu, hwu⟩ := hex_edge
  have hne_wh : w ≠ P.head := fun h => hw (h ▸ List.head_mem P.ne)
  have hne_wl : w ≠ P.last := fun h => hw (h ▸ List.getLast_mem P.ne)
  -- By maximality of `P`, `w` cannot attach to `P.head` or `P.last`.
  have hnot_wh : ¬ G.Adj w P.head := by
    intro hadj
    let Q : ValidPath G := {
      verts := w :: P.verts
      ne := by simp
      nodup := List.nodup_cons.mpr ⟨hw, P.nodup⟩
      chain := by
        cases hPv : P.verts with
        | nil => exact absurd hPv P.ne
        | cons h rest =>
          rw [List.isChain_cons_cons]
          exact ⟨by simpa [ValidPath.head, hPv] using hadj, hPv ▸ P.chain⟩
    }
    have := hmax Q
    simp [Q] at this
  have hnot_wl : ¬ G.Adj w P.last := by
    intro hadj
    have := hmax (P.snoc w hw hadj.symm)
    simp [ValidPath.snoc] at this
  -- `P.head ≠ P.last` (since `u ∈ P.verts` and `u ~ w`, whereas `P.head !~ w`).
  have hne_hl : P.head ≠ P.last := by
    intro heq
    have hlen1 : P.verts.length = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ P.verts.length := by
        have := List.length_pos_of_ne_nil P.ne; omega
      have h0 := List.head_eq_getElem P.ne
      have hl := List.getLast_eq_getElem P.ne
      have hfin : (⟨0, by omega⟩ : Fin P.verts.length) =
          ⟨P.verts.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_get.mp P.nodup) (by
          change P.verts[0] = P.verts[P.verts.length - 1]
          rw [← h0, ← hl]
          exact heq)
      have : (0 : ℕ) = P.verts.length - 1 := congrArg Fin.val hfin
      omega
    have hu_eq : u = P.head := by
      cases hPv : P.verts with
      | nil => exact absurd hPv P.ne
      | cons a rest =>
        simp [hPv] at hlen1
        subst hlen1
        simpa [ValidPath.head, hPv] using hu
    exact hnot_wh (hu_eq ▸ hwu)
  -- By `α(G) ≤ 2` on `{w, P.head, P.last}`, `P` closes into a cycle!
  have hcyc : G.Adj P.last P.head := by
    rcases ha w P.head P.last hne_wh hne_wl hne_hl with h | h | h
    · exact absurd h hnot_wh
    · exact absurd h hnot_wl
    · exact h.symm
  -- Rotate the cycle so `u` is at the end, then append `w`!
  obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hu
  let R := P.rotateToEnd hcyc i hi
  have hwR : w ∉ R.verts := fun h => hw ((P.mem_rotateToEnd hcyc i hi w).mp h)
  have hRw : G.Adj R.last w := by
    rw [P.rotateToEnd_last hcyc i hi, hPi]
    exact hwu.symm
  have hQlen := hmax (R.snoc w hwR hRw)
  have hRlen : R.verts.length = P.verts.length := by
    simp [R, ValidPath.rotateToEnd]
    omega
  simp [ValidPath.snoc, hRlen] at hQlen

/-- **`W22` Lemma 4.2 (Single-Clique Absorption):**
If `P` is a valid path, `a, b` appear in order along `P` at distinct indices
`i < j`, and `D` is a vertex-disjoint valid path whose head is adjacent to `a`
and whose last vertex is adjacent to `b`, then `V(P) ∪ V(D)` is covered by at
most 2 vertex-disjoint valid paths whose endpoints all lie in `V(P)`. -/
theorem single_clique_absorption {G : SimpleGraph V}
    (P D : ValidPath G)
    (hdisj : ∀ x ∈ P.verts, x ∉ D.verts)
    {i j : ℕ} (hi : i < j) (hj : j < P.verts.length)
    (haD : G.Adj P.verts[i] D.head)
    (hbD : G.Adj D.last P.verts[j]) :
    (∃ Q : ValidPath G,
        (∀ x, x ∈ Q.verts ↔ x ∈ P.verts ∨ x ∈ D.verts) ∧
        Q.head ∈ P.verts ∧ Q.last ∈ P.verts) ∨
    (∃ Q₁ Q₂ : ValidPath G,
        (∀ x ∈ Q₁.verts, x ∉ Q₂.verts) ∧
        (∀ x, x ∈ Q₁.verts ∨ x ∈ Q₂.verts ↔ x ∈ P.verts ∨ x ∈ D.verts) ∧
        Q₁.head ∈ P.verts ∧ Q₁.last ∈ P.verts ∧
        Q₂.head ∈ P.verts ∧ Q₂.last ∈ P.verts) := by
  let P1 := P.verts.take (i + 1)
  let M := (P.verts.drop (i + 1)).take (j - i - 1)
  let P2 := P.verts.drop j
  have hP1ne : P1 ≠ [] := by simp [P1, List.take_eq_nil_iff, P.ne]
  have hP2ne : P2 ≠ [] := by
    intro h
    have := List.drop_eq_nil_iff.mp h
    omega
  have hP1last : P1.getLast hP1ne = P.verts[i] := by
    rw [List.getLast_eq_getElem]
    simp [P1, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P.verts.length)]
  have hP2head : P2.head hP2ne = P.verts[j] := by
    simp [P2, List.head_drop]
  have hsplit : P1 ++ M ++ P2 = P.verts := by
    have h1 : P.verts.take j = P1 ++ M := by
      have : j = (i + 1) + (j - i - 1) := by omega
      conv_lhs => rw [this]
      exact List.take_add (l := P.verts) (i := i + 1) (j := j - i - 1)
    rw [← h1, List.take_append_drop]
  have hP1_nd : (P1 ++ D.verts ++ P2).Nodup := by
    have hP1P2_nd : (P1 ++ P2).Nodup := by
      have hnd := hsplit ▸ P.nodup
      rw [List.nodup_append] at hnd
      have hnd1 := hnd.1
      rw [List.nodup_append] at hnd1
      rw [List.nodup_append]
      refine ⟨hnd1.1, hnd.2.1, fun x hx y hy => ?_⟩
      exact hnd.2.2 x (List.mem_append_left _ hx) y hy
    rw [List.nodup_append] at hP1P2_nd
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP1P2_nd.1, D.nodup, fun x hx y hy heq => ?_⟩, hP1P2_nd.2.1, fun x hx y hy heq => ?_⟩
    · exact hdisj x (hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hx)) (heq ▸ hy)
    · rcases List.mem_append.mp hx with hx1 | hxD
      · exact hP1P2_nd.2.2 x hx1 y hy heq
      · exact hdisj y (hsplit ▸ List.mem_append_right _ hy) (heq.symm ▸ hxD)
  have hQ1_ch : (P1 ++ D.verts ++ P2).IsChain G.Adj := by
    have hch1 : P1.IsChain G.Adj := P.chain.take (i + 1)
    have hch2 : P2.IsChain G.Adj := P.chain.drop j
    have h1D : (P1 ++ D.verts).IsChain G.Adj := by
      refine hch1.append D.chain ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hP1ne] at hx
      rw [List.head?_eq_some_head D.ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      rw [← hx, ← hy, hP1last]
      exact haD
    refine h1D.append hch2 ?_
    intro x hx y hy
    have h1Dne : P1 ++ D.verts ≠ [] := List.append_ne_nil_of_right_ne_nil P1 D.ne
    rw [List.getLast?_eq_some_getLast h1Dne] at hx
    rw [List.head?_eq_some_head hP2ne] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    rw [List.getLast_append_of_right_ne_nil _ _ D.ne] at hx
    rw [← hx, ← hy, hP2head]
    exact hbD
  let Q₁ : ValidPath G := {
    verts := P1 ++ D.verts ++ P2
    ne := List.append_ne_nil_of_right_ne_nil _ hP2ne
    nodup := hP1_nd
    chain := hQ1_ch
  }
  have hQ1_head : Q₁.head ∈ P.verts := by
    have : Q₁.head ∈ P1 := by
      unfold ValidPath.head Q₁
      rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne D.verts),
          List.head_append_of_ne_nil hP1ne]
      exact List.head_mem hP1ne
    exact hsplit ▸ List.mem_append_left _ (List.mem_append_left _ this)
  have hQ1_last : Q₁.last ∈ P.verts := by
    have : Q₁.last ∈ P2 := by
      unfold ValidPath.last Q₁
      rw [List.getLast_append_of_right_ne_nil _ _ hP2ne]
      exact List.getLast_mem hP2ne
    exact hsplit ▸ List.mem_append_right _ this
  by_cases hM : M = []
  · left
    refine ⟨Q₁, fun x => ?_, hQ1_head, hQ1_last⟩
    simp only [Q₁, List.mem_append, ← hsplit, hM, List.append_nil]
    tauto
  · right
    let Q₂ : ValidPath G := {
      verts := M
      ne := hM
      nodup := by
        have hnd := hsplit ▸ P.nodup
        rw [List.nodup_append] at hnd
        exact (List.nodup_append.mp hnd.1).2.1
      chain := (P.chain.drop (i + 1)).take (j - i - 1)
    }
    refine ⟨Q₁, Q₂, ?_, ?_, hQ1_head, hQ1_last, ?_, ?_⟩
    · intro x hx1 hx2
      have hnd := hsplit ▸ P.nodup
      rw [List.nodup_append] at hnd
      have hnd1 := List.nodup_append.mp hnd.1
      rcases List.mem_append.mp hx1 with hx1D | hxP2
      · rcases List.mem_append.mp hx1D with hxP1 | hxD
        · exact hnd1.2.2 x hxP1 x hx2 rfl
        · exact hdisj x (hsplit ▸ List.mem_append_left _ (List.mem_append_right _ hx2)) hxD
      · exact hnd.2.2 x (List.mem_append_right _ hx2) x hxP2 rfl
    · intro x
      simp only [Q₁, Q₂, List.mem_append, ← hsplit]
      tauto
    · exact hsplit ▸ List.mem_append_left _ (List.mem_append_right _ (List.head_mem hM))
    · exact hsplit ▸ List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem hM))

end ProofGen.Conjecture199.UCoverAlpha2
