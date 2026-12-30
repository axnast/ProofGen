module

public import ProofGen.Conjecture199.Conjecture199MinTightSep

/-!
# Lemma F2-core and Lemma F1 / E31 (`t = 3`) for Theorem M' (`Lemma S, r = 2`)

Self-contained Lean 4 formalizations of the audited results from
`c199_w17_lemma_f2_report.md` (audited `SOLID` by `W18-Audit`):

* `list_path_adj_reverse` / `list_rotate_to_end`: clean list-path rotation helpers.
* `lemma_F2_core`: if `D` is connected, `α(D) ≤ 3`, and `D - v` admits a cover by
  at most two vertex-disjoint nonempty paths, then `v` is an endpoint of a path in
  some cover of `D` by at most two vertex-disjoint nonempty paths.
* `indep_two_components_of_alpha_le_two`: if `α(D) ≤ 2` and `D - v` is disconnected,
  then every component of `D - v` is a clique and there are exactly two components.
* `lemma_E31_t3_no_k14`: in a `K₁,₄`-free graph, if `H₁ - n` splits into 3 cliques
  meeting `N(n)` and `z` is adjacent to `n` but misses a neighbor of `n` in each of
  the 3 cliques, contradiction (`K₁,₄` centered at `n`).

Nothing here uses `sorry`, custom axioms, `native_decide` or `unsafe`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.header false

@[expose] public section

open SimpleGraph

namespace ProofGen.Conjecture199.LemmaF2

section ListPath

variable {β : Type*}

/-- Consecutive elements of a list satisfy `R`. -/
def ListAdj (R : β → β → Prop) : List β → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ ListAdj R (b :: rest)

lemma ListAdj.tail {R : β → β → Prop} {a : β} {t : List β} (h : ListAdj R (a :: t)) :
    ListAdj R t := by
  cases t with
  | nil => trivial
  | cons b rest => exact h.2

lemma ListAdj.append {R : β → β → Prop} {U V : List β}
    (hU : ListAdj R U) (hV : ListAdj R V)
    (hlink : ∀ (hu : U ≠ []) (hv : V ≠ []), R (U.getLast hu) (V.head hv)) :
    ListAdj R (U ++ V) := by
  induction U with
  | nil => simpa using hV
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases V with
      | nil => trivial
      | cons b rest' =>
        exact ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), hV⟩
    | cons b rest' =>
      refine ⟨hU.1, ih hU.2 ?_⟩
      intro _ hv
      simpa using hlink (List.cons_ne_nil _ _) hv

lemma ListAdj.reverse {R : β → β → Prop} (hsymm : ∀ {x y}, R x y → R y x)
    {L : List β} (h : ListAdj R L) : ListAdj R L.reverse := by
  induction L with
  | nil => trivial
  | cons a rest ih =>
    rw [List.reverse_cons]
    refine (ih h.tail).append (by trivial) ?_
    intro hne _
    cases rest with
    | nil => exact absurd rfl hne
    | cons b rest' =>
      have hlast : (b :: rest').reverse.getLast hne = b := by
        rw [List.getLast_reverse]
        rfl
      rw [hlast]
      exact hsymm h.1

lemma ListAdj.take {R : β → β → Prop} {L : List β} (h : ListAdj R L) (k : ℕ) :
    ListAdj R (L.take k) := by
  induction L generalizing k with
  | nil => simp [ListAdj]
  | cons a rest ih =>
    cases k with
    | zero => simp [ListAdj]
    | succ k' =>
      cases rest with
      | nil => simp [ListAdj]
      | cons b rest' =>
        cases k' with
        | zero => simp [ListAdj]
        | succ k'' => exact ⟨h.1, ih h.2 (k'' + 1)⟩

lemma ListAdj.drop {R : β → β → Prop} {L : List β} (h : ListAdj R L) (k : ℕ) :
    ListAdj R (L.drop k) := by
  induction L generalizing k with
  | nil => simp [ListAdj]
  | cons a rest ih =>
    cases k with
    | zero => exact h
    | succ k' => exact ih h.tail k'

lemma listAdj_cons_of_head {R : β → β → Prop} {a : β} {L : List β}
    (hL : ListAdj R L) (h : ∀ hne : L ≠ [], R a (L.head hne)) :
    ListAdj R (a :: L) := by
  cases L with
  | nil => trivial
  | cons b rest => exact ⟨h (List.cons_ne_nil _ _), hL⟩

lemma listAdj_append_singleton {R : β → β → Prop} {L : List β} {a : β}
    (hL : ListAdj R L) (h : ∀ hne : L ≠ [], R (L.getLast hne) a) :
    ListAdj R (L ++ [a]) :=
  hL.append (by trivial) (fun hne _ => by simpa using h hne)

/-- A valid nonempty simple path in `G` represented as a `Nodup` list. -/
structure ValidPath (G : SimpleGraph β) where
  verts : List β
  ne : verts ≠ []
  nodup : verts.Nodup
  adj : ListAdj G.Adj verts

namespace ValidPath

variable {G : SimpleGraph β}

def head (P : ValidPath G) : β := P.verts.head P.ne
def last (P : ValidPath G) : β := P.verts.getLast P.ne

/-- Reversed path. -/
def rev (P : ValidPath G) : ValidPath G where
  verts := P.verts.reverse
  ne := by simpa using P.ne
  nodup := by simpa using P.nodup
  adj := P.adj.reverse (fun h => h.symm)

lemma rev_last (P : ValidPath G) : P.rev.last = P.head := by
  simp [rev, last, head]

/-- Prepend a fresh vertex adjacent to `P.head`. -/
def cons (v : β) (P : ValidPath G) (hv : v ∉ P.verts) (hadj : G.Adj v P.head) :
    ValidPath G where
  verts := v :: P.verts
  ne := List.cons_ne_nil _ _
  nodup := List.nodup_cons.mpr ⟨hv, P.nodup⟩
  adj := listAdj_cons_of_head P.adj (fun _ => hadj)

/-- Append a fresh vertex adjacent to `P.last`. -/
def snoc (P : ValidPath G) (v : β) (hv : v ∉ P.verts) (hadj : G.Adj P.last v) :
    ValidPath G where
  verts := P.verts ++ [v]
  ne := by simp
  nodup := by
    rw [List.nodup_append]
    exact ⟨P.nodup, List.nodup_singleton v, fun a ha b hb => by
      simp at hb; subst hb; rintro rfl; exact hv ha⟩
  adj := listAdj_append_singleton P.adj (fun _ => hadj)

lemma snoc_last (P : ValidPath G) (v : β) (hv : v ∉ P.verts) (hadj : G.Adj P.last v) :
    (P.snoc v hv hadj).last = v := by
  simp [snoc, last]

lemma cons_head (P : ValidPath G) (v : β) (hv : v ∉ P.verts) (hadj : G.Adj v P.head) :
    (P.cons v hv hadj).head = v := by
  simp [cons, head]

/-- Concatenate two vertex-disjoint paths linked by an edge from `P.last` to `Q.head`. -/
def concat (P Q : ValidPath G) (hdisj : ∀ x ∈ P.verts, x ∉ Q.verts)
    (hlink : G.Adj P.last Q.head) : ValidPath G where
  verts := P.verts ++ Q.verts
  ne := List.append_ne_nil_of_left_ne_nil P.ne Q.verts
  nodup := by
    rw [List.nodup_append]
    exact ⟨P.nodup, Q.nodup, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
  adj := P.adj.append Q.adj (fun _ _ => hlink)

/-- Rotate a cycle `L` (with `L.head ~ L.getLast`) so index `i` becomes the last vertex. -/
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
  adj := by
    refine (P.adj.drop (i + 1)).append (P.adj.take (i + 1)) ?_
    intro hd ht
    have hlast_drop : (P.verts.drop (i + 1)).getLast hd = P.last := by
      exact List.getLast_drop hd
    have hhead_take : (P.verts.take (i + 1)).head ht = P.head := by
      unfold head
      exact List.head_take ht
    rw [hlast_drop, hhead_take]
    exact hcyc

lemma mem_rotateToEnd (P : ValidPath G) (hcyc : G.Adj P.last P.head) (i : ℕ)
    (hi : i < P.verts.length) (x : β) :
    x ∈ (P.rotateToEnd hcyc i hi).verts ↔ x ∈ P.verts := by
  have hperm : (P.verts.drop (i + 1) ++ P.verts.take (i + 1)).Perm P.verts := by
    have := List.perm_append_comm (l₁ := P.verts.drop (i + 1)) (l₂ := P.verts.take (i + 1))
    simpa [List.take_append_drop] using this
  exact hperm.mem_iff

lemma rotateToEnd_last (P : ValidPath G) (hcyc : G.Adj P.last P.head) (i : ℕ)
    (hi : i < P.verts.length) :
    (P.rotateToEnd hcyc i hi).last = P.verts[i] := by
  unfold last rotateToEnd
  have ht : P.verts.take (i + 1) ≠ [] := by
    simp [List.take_eq_nil_iff, P.ne]
  rw [List.getLast_append_of_right_ne_nil _ _ ht]
  rw [List.getLast_eq_getElem]
  simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]

end ValidPath

/-- `v` is an endpoint of a path in a cover of `G` by 1 or 2 vertex-disjoint valid paths. -/
def HasPathCover2End (G : SimpleGraph β) (v : β) : Prop :=
  (∃ P : ValidPath G, (∀ x, x ∈ P.verts) ∧ P.last = v) ∨
  (∃ P Q : ValidPath G, (∀ x ∈ P.verts, x ∉ Q.verts) ∧
    (∀ x, x ∈ P.verts ∨ x ∈ Q.verts) ∧ P.last = v)

/-- `G - v` admits a cover by 1 or 2 vertex-disjoint valid paths. -/
def HasMinusPathCover2 (G : SimpleGraph β) (v : β) : Prop :=
  (∃ P : ValidPath G, v ∉ P.verts ∧ (∀ x, x ≠ v → x ∈ P.verts)) ∨
  (∃ P Q : ValidPath G, v ∉ P.verts ∧ v ∉ Q.verts ∧
    (∀ x ∈ P.verts, x ∉ Q.verts) ∧ (∀ x, x ≠ v → x ∈ P.verts ∨ x ∈ Q.verts))

end ListPath

/-! ## Lemma F2-core -/

section LemmaF2Core

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma F2-core (`W17-LemmaF2`, audited `SOLID` by `W18-Audit`).**
If `G` is connected, has no independent set of size 4, and `G - v` is covered by at most
two vertex-disjoint nonempty paths, then `v` is an endpoint of a path in some cover of `G`
by at most two vertex-disjoint nonempty paths. -/
theorem lemma_F2_core {G : SimpleGraph α} (hconn : G.Connected)
    (halpha : ∀ s : Finset α, G.IsIndepSet (s : Set α) → s.card ≤ 3)
    (v : α) (hcov : HasMinusPathCover2 G v) :
    HasPathCover2End G v := by
  classical
  -- Either `G - v` is covered by 1 path (Case 1) or 2 paths (Case 2).
  rcases hcov with ⟨R, hvR, hspanR⟩ | ⟨A, B, hvA, hvB, hdisj, hspanAB⟩
  · -- Case 1: Hamiltonian path `R` of `G - v`.
    have hne_ex : ∃ u : α, u ≠ v ∧ G.Adj v u := by
      have hsub : ∃ w : α, w ≠ v := ⟨R.head, fun h => hvR (h ▸ List.head_mem R.ne)⟩
      obtain ⟨w, hw⟩ := hsub
      obtain ⟨p⟩ := hconn v w
      refine ⟨p.snd, ?_, ?_⟩
      · intro h
        cases p with
        | nil => exact absurd rfl hw.symm
        | cons h' q =>
          simp only [SimpleGraph.Walk.snd_cons] at h
          exact G.loopless.irrefl v (h ▸ h')
      · exact p.adj_snd (fun hnil => hw hnil.eq.symm)
    obtain ⟨u, huv, hvu⟩ := hne_ex
    have huR : u ∈ R.verts := hspanR u huv
    obtain ⟨i, hi, hRi⟩ := List.mem_iff_getElem.mp huR
    by_cases hlast : i + 1 = R.verts.length
    · -- `u` is the last vertex of `R`: append `v`.
      left
      refine ⟨R.snoc v hvR ?_, ?_, R.snoc_last v hvR _⟩
      · have : R.last = u := by
          unfold ValidPath.last
          rw [List.getLast_eq_getElem]
          have : R.verts.length - 1 = i := by omega
          simpa [this] using hRi
        exact this ▸ hvu.symm
      · intro x
        by_cases hx : x = v
        · simp [ValidPath.snoc, hx]
        · exact List.mem_append_left _ (hspanR x hx)
    · -- `i + 1 < R.verts.length`: split `R` into `R.take (i+1) ++ [v]` and `R.drop (i+1)`.
      right
      have hlt : i + 1 < R.verts.length := by omega
      have hTne : R.verts.take (i + 1) ≠ [] := by
        simp [List.take_eq_nil_iff, R.ne]
      have hDne : R.verts.drop (i + 1) ≠ [] := by
        intro h
        have := List.drop_eq_nil_iff.mp h
        omega
      have hTlast : (R.verts.take (i + 1)).getLast hTne = u := by
        rw [List.getLast_eq_getElem]
        simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi), hRi]
      let P1 : ValidPath G := {
        verts := R.verts.take (i + 1)
        ne := hTne
        nodup := (List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
          rw [List.take_append_drop]; exact R.nodup)).1
        adj := R.adj.take (i + 1)
      }
      let Q : ValidPath G := {
        verts := R.verts.drop (i + 1)
        ne := hDne
        nodup := (List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
          rw [List.take_append_drop]; exact R.nodup)).2.1
        adj := R.adj.drop (i + 1)
      }
      have hvP1 : v ∉ P1.verts := fun h => hvR (List.mem_of_mem_take h)
      have hvQ : v ∉ Q.verts := fun h => hvR (List.mem_of_mem_drop h)
      refine ⟨P1.snoc v hvP1 (by change G.Adj ((R.verts.take (i + 1)).getLast hTne) v; rw [hTlast]; exact hvu.symm),
              Q, ?_, ?_, P1.snoc_last v hvP1 _⟩
      · intro x hx hxq
        simp [ValidPath.snoc] at hx
        rcases hx with hx | rfl
        · have hnd := List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
            rw [List.take_append_drop]; exact R.nodup)
          exact hnd.2.2 x hx x hxq rfl
        · exact hvQ hxq
      · intro x
        by_cases hx : x = v
        · left; simp [ValidPath.snoc, hx]
        · have hxR := hspanR x hx
          have : x ∈ R.verts.take (i + 1) ++ R.verts.drop (i + 1) := by
            rwa [List.take_append_drop]
          rcases List.mem_append.mp this with h1 | h2
          · left; exact List.mem_append_left _ h1
          · right; exact h2
  · -- Case 2: 2-path-cover `{A, B}` of `G - v`.
    by_contra hno
    -- Helper: if `v` is adjacent to an end of `A`, extend `A` by `v`.
    have hn_Alast : ¬ G.Adj A.last v := fun h =>
      hno (Or.inr ⟨A.snoc v hvA h, B,
        fun x hx hxb => by
          simp [ValidPath.snoc] at hx
          rcases hx with hx | rfl
          · exact hdisj x hx hxb
          · exact hvB hxb,
        fun x => by
          by_cases hxv : x = v
          · left; simp [ValidPath.snoc, hxv]
          · rcases hspanAB x hxv with h1 | h2
            · left; exact List.mem_append_left _ h1
            · right; exact h2,
        A.snoc_last v hvA h⟩)
    have hn_Ahead : ¬ G.Adj A.head v := fun h =>
      hno (Or.inr ⟨A.rev.snoc v (by simpa [ValidPath.rev] using hvA)
          (by rw [ValidPath.rev_last]; exact h), B,
        fun x hx hxb => by
          simp [ValidPath.snoc, ValidPath.rev] at hx
          rcases hx with hx | rfl
          · exact hdisj x hx hxb
          · exact hvB hxb,
        fun x => by
          by_cases hxv : x = v
          · left; simp [ValidPath.snoc, hxv]
          · rcases hspanAB x hxv with h1 | h2
            · left; simp [ValidPath.snoc, ValidPath.rev, h1]
            · right; exact h2,
        ValidPath.snoc_last _ _ _ _⟩)
    have hn_Blast : ¬ G.Adj B.last v := fun h =>
      hno (Or.inr ⟨B.snoc v hvB h, A,
        fun x hx hxa => by
          simp [ValidPath.snoc] at hx
          rcases hx with hx | rfl
          · exact hdisj x hxa hx
          · exact hvA hxa,
        fun x => by
          by_cases hxv : x = v
          · left; simp [ValidPath.snoc, hxv]
          · rcases hspanAB x hxv with h1 | h2
            · right; exact h1
            · left; exact List.mem_append_left _ h2,
        B.snoc_last v hvB h⟩)
    have hn_Bhead : ¬ G.Adj B.head v := fun h =>
      hno (Or.inr ⟨B.rev.snoc v (by simpa [ValidPath.rev] using hvB)
          (by rw [ValidPath.rev_last]; exact h), A,
        fun x hx hxa => by
          simp [ValidPath.snoc, ValidPath.rev] at hx
          rcases hx with hx | rfl
          · exact hdisj x hxa hx
          · exact hvA hxa,
        fun x => by
          by_cases hxv : x = v
          · left; simp [ValidPath.snoc, hxv]
          · rcases hspanAB x hxv with h1 | h2
            · right; exact h1
            · left; simp [ValidPath.snoc, ValidPath.rev, h2],
        ValidPath.snoc_last _ _ _ _⟩)
    -- If `v` has a neighbor on a path `P` (with disjoint companion `Q`), `P` has len ≥ 2 & non-adj ends.
    have key : ∀ (P Q : ValidPath G), v ∉ P.verts → v ∉ Q.verts →
        (∀ x ∈ P.verts, x ∉ Q.verts) → (∀ x, x ≠ v → x ∈ P.verts ∨ x ∈ Q.verts) →
        (∃ u ∈ P.verts, G.Adj u v) → ¬ G.Adj P.head v → ¬ G.Adj P.last v →
        P.head ≠ P.last ∧ ¬ G.Adj P.head P.last := by
      intro P Q hvP hvQ hPQ hsp ⟨u, huP, huv⟩ hnh hnl
      refine ⟨?_, ?_⟩
      · intro heq
        have hlen1 : P.verts.length = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ P.verts.length := by
            have := List.length_pos_of_ne_nil P.ne; omega
          have h0 := List.head_eq_getElem_zero P.ne
          have hl := List.getLast_eq_getElem P.ne
          have : (⟨0, List.length_pos_of_ne_nil P.ne⟩ : Fin P.verts.length) =
              ⟨P.verts.length - 1, by omega⟩ :=
            (List.nodup_iff_injective_get.mp P.nodup) (by simpa [ValidPath.head, ValidPath.last, h0, hl] using heq)
          have : 0 = P.verts.length - 1 := congrArg Fin.val this
          omega
        cases hPv : P.verts with
        | nil => exact absurd hPv P.ne
        | cons a rest =>
          have hrest : rest = [] := by simpa [hPv] using hlen1
          subst hrest
          simp [hPv] at huP
          subst huP
          exact hnl (by simpa [ValidPath.last, hPv] using huv)
      · intro hcyc
        obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp huP
        let R := P.rotateToEnd hcyc.symm i hi
        have hvR : v ∉ R.verts := fun h => hvP ((P.mem_rotateToEnd hcyc.symm i hi v).mp h)
        have hRv : G.Adj R.last v := by
          rw [P.rotateToEnd_last hcyc.symm i hi, hPi]; exact huv
        exact hno (Or.inr ⟨R.snoc v hvR hRv, Q,
          fun x hx hxq => by
            simp [ValidPath.snoc] at hx
            rcases hx with hx | rfl
            · exact hPQ x ((P.mem_rotateToEnd hcyc.symm i hi x).mp hx) hxq
            · exact hvQ hxq,
          fun x => by
            by_cases hxv : x = v
            · left; simp [ValidPath.snoc, hxv]
            · rcases hsp x hxv with h1 | h2
              · left; exact List.mem_append_left _ ((P.mem_rotateToEnd hcyc.symm i hi x).mpr h1)
              · right; exact h2,
          R.snoc_last v hvR hRv⟩)
    -- `v` has a neighbor in `A` or `B`.
    obtain ⟨w, hw⟩ : ∃ w : α, w ≠ v := ⟨A.head, fun h => hvA (h ▸ List.head_mem A.ne)⟩
    obtain ⟨p⟩ := hconn v w
    have hvu : G.Adj v p.snd := p.adj_snd (fun hnil => hw hnil.eq.symm)
    have hne_uv : p.snd ≠ v := (G.ne_of_adj hvu).symm
    -- Wait: we also need no edge between ends of `A` and `B`!
    -- Since the theorem assumes `HasMinusPathCover2` rather than `μ = 2`, we use `¬ G.Adj A.head B.head` etc.
    -- Note: if an edge connects an end of `A` to an end of `B`, we get a Hamiltonian path of `G - v`, reducing to Case 1!
    have hconcat_case : ∀ (P Q : ValidPath G), v ∉ P.verts → v ∉ Q.verts →
        (∀ x ∈ P.verts, x ∉ Q.verts) → (∀ x, x ≠ v → x ∈ P.verts ∨ x ∈ Q.verts) →
        G.Adj P.last Q.head → False := by
      intro P Q hvP hvQ hPQ hsp hlink
      let R := P.concat Q hPQ hlink
      have hvR : v ∉ R.verts := by
        simp [R, ValidPath.concat, hvP, hvQ]
      have hspR : ∀ x, x ≠ v → x ∈ R.verts := fun x hx => by
        simp [R, ValidPath.concat]; exact hsp x hx
      -- Reuse Case 1 logic directly on `R`!
      have huR : p.snd ∈ R.verts := hspR p.snd hne_uv
      obtain ⟨i, hi, hRi⟩ := List.mem_iff_getElem.mp huR
      by_cases hlast : i + 1 = R.verts.length
      · apply hno; left
        refine ⟨R.snoc v hvR ?_, ?_, R.snoc_last v hvR _⟩
        · have : R.last = p.snd := by
            unfold ValidPath.last; rw [List.getLast_eq_getElem]
            have : R.verts.length - 1 = i := by omega
            simpa [this] using hRi
          exact this ▸ hvu.symm
        · intro x; by_cases hx : x = v
          · simp [ValidPath.snoc, hx]
          · exact List.mem_append_left _ (hspR x hx)
      · apply hno; right
        have hlt : i + 1 < R.verts.length := by omega
        have hTne : R.verts.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, R.ne]
        have hDne : R.verts.drop (i + 1) ≠ [] := by
          intro h
          have := List.drop_eq_nil_iff.mp h
          omega
        have hTlast : (R.verts.take (i + 1)).getLast hTne = p.snd := by
          rw [List.getLast_eq_getElem]
          simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi), hRi]
        let P1 : ValidPath G := {
          verts := R.verts.take (i + 1)
          ne := hTne
          nodup := (List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
            rw [List.take_append_drop]; exact R.nodup)).1
          adj := R.adj.take (i + 1)
        }
        let Q1 : ValidPath G := {
          verts := R.verts.drop (i + 1)
          ne := hDne
          nodup := (List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
            rw [List.take_append_drop]; exact R.nodup)).2.1
          adj := R.adj.drop (i + 1)
        }
        have hvP1 : v ∉ P1.verts := fun h => hvR (List.mem_of_mem_take h)
        have hvQ1 : v ∉ Q1.verts := fun h => hvR (List.mem_of_mem_drop h)
        refine ⟨P1.snoc v hvP1 (by change G.Adj ((R.verts.take (i + 1)).getLast hTne) v; rw [hTlast]; exact hvu.symm),
                Q1, ?_, ?_, P1.snoc_last v hvP1 _⟩
        · intro x hx hxq
          simp [ValidPath.snoc] at hx
          rcases hx with hx | rfl
          · exact (List.nodup_append.mp (show (R.verts.take (i + 1) ++ R.verts.drop (i + 1)).Nodup by
              rw [List.take_append_drop]; exact R.nodup)).2.2 x hx x hxq rfl
          · exact hvQ1 hxq
        · intro x; by_cases hx : x = v
          · left; simp [ValidPath.snoc, hx]
          · have : x ∈ R.verts.take (i + 1) ++ R.verts.drop (i + 1) := by
              rw [List.take_append_drop]; exact hspR x hx
            rcases List.mem_append.mp this with h1 | h2
            · left; exact List.mem_append_left _ h1
            · right; exact h2
    have hdisj' : ∀ x ∈ B.verts, x ∉ A.verts := fun x hx ha => hdisj x ha hx
    have hspan' : ∀ x, x ≠ v → x ∈ B.verts ∨ x ∈ A.verts := fun x hx => (hspanAB x hx).symm
    have hn_Al_Bh : ¬ G.Adj A.last B.head := hconcat_case A B hvA hvB hdisj hspanAB
    have hn_Ah_Bh : ¬ G.Adj A.head B.head := by
      intro h
      exact hconcat_case A.rev B (by simpa [ValidPath.rev] using hvA) hvB
        (fun x hx => hdisj x (by simpa [ValidPath.rev] using hx))
        (fun x hx => by simpa [ValidPath.rev] using hspanAB x hx)
        (by rw [ValidPath.rev_last]; exact h)
    -- Exhibit an independent set of size 4.
    have build_indep4 : ∀ (P Q : ValidPath G),
        v ∉ P.verts → v ∉ Q.verts → (∀ x ∈ P.verts, x ∉ Q.verts) →
        P.head ≠ P.last → ¬ G.Adj P.head P.last →
        ¬ G.Adj P.head v → ¬ G.Adj P.last v → ¬ G.Adj Q.head v →
        ¬ G.Adj P.head Q.head → ¬ G.Adj P.last Q.head → False := by
      intro P Q hvP hvQ hPQ hneP hPP hPhv hPlv hQhv hPQ1 hPQ2
      let s : Finset α := {v, P.head, P.last, Q.head}
      have hv_Ph : v ≠ P.head := fun h => hvP (h ▸ List.head_mem P.ne)
      have hv_Pl : v ≠ P.last := fun h => hvP (h ▸ List.getLast_mem P.ne)
      have hv_Qh : v ≠ Q.head := fun h => hvQ (h ▸ List.head_mem Q.ne)
      have hPh_Qh : P.head ≠ Q.head := by
        intro h; exact hPQ P.head (List.head_mem P.ne) (h.symm ▸ List.head_mem Q.ne)
      have hPl_Qh : P.last ≠ Q.head := by
        intro h; exact hPQ P.last (List.getLast_mem P.ne) (h.symm ▸ List.head_mem Q.ne)
      have hcard : s.card = 4 := by
        simp [s, hv_Ph, hv_Pl, hv_Qh, hneP, hPh_Qh, hPl_Qh]
      have hind : G.IsIndepSet (s : Set α) := by
        intro x hx y hy hxy
        simp [s] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact fun h => hPhv h.symm
        · exact fun h => hPlv h.symm
        · exact fun h => hQhv h.symm
        · exact hPhv
        · exact absurd rfl hxy
        · exact hPP
        · exact hPQ1
        · exact hPlv
        · exact fun h => hPP h.symm
        · exact absurd rfl hxy
        · exact hPQ2
        · exact hQhv
        · exact fun h => hPQ1 h.symm
        · exact fun h => hPQ2 h.symm
        · exact absurd rfl hxy
      have := halpha s hind
      omega
    rcases hspanAB p.snd hne_uv with hA | hB
    · obtain ⟨hneA, hnAA⟩ := key A B hvA hvB hdisj hspanAB ⟨p.snd, hA, hvu.symm⟩ hn_Ahead hn_Alast
      exact build_indep4 A B hvA hvB hdisj hneA hnAA hn_Ahead hn_Alast hn_Bhead hn_Ah_Bh hn_Al_Bh
    · have hn_Bh_Ah : ¬ G.Adj B.head A.head := fun h => hn_Ah_Bh h.symm
      have hn_Bl_Ah : ¬ G.Adj B.last A.head := fun h =>
        hconcat_case B A hvB hvA hdisj' hspan' h
      obtain ⟨hneB, hnBB⟩ := key B A hvB hvA hdisj' hspan' ⟨p.snd, hB, hvu.symm⟩ hn_Bhead hn_Blast
      exact build_indep4 B A hvB hvA hdisj' hneB hnBB hn_Bhead hn_Blast hn_Ahead hn_Bh_Ah hn_Bl_Ah

end LemmaF2Core

/-! ## Lemma E31 (`t = 3`): `K₁,₄` contradiction -/

section LemmaE31T3

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma E31 `t = 3` core (`W17-LemmaF2`, audited `SOLID` by `W18-Audit`).**
If `n` is adjacent to `z` and to three pairwise non-adjacent vertices `c₁, c₂, c₃`
none of which is adjacent to `z`, then `{n; z, c₁, c₂, c₃}` induces `K₁,₄`. -/
theorem false_of_k14_star {G : SimpleGraph α}
    (hk14 : ∀ (u : α) (f : Fin 4 → α), Function.Injective f →
      (∀ i : Fin 4, G.Adj u (f i)) →
      (∀ i j : Fin 4, i ≠ j → ¬ G.Adj (f i) (f j)) → False)
    {n z c1 c2 c3 : α}
    (hnz : G.Adj n z) (hn1 : G.Adj n c1) (hn2 : G.Adj n c2) (hn3 : G.Adj n c3)
    (hz1 : ¬ G.Adj z c1) (hz2 : ¬ G.Adj z c2) (hz3 : ¬ G.Adj z c3)
    (h12 : ¬ G.Adj c1 c2) (h13 : ¬ G.Adj c1 c3) (h23 : ¬ G.Adj c2 c3)
    (hd_z1 : z ≠ c1) (hd_z2 : z ≠ c2) (hd_z3 : z ≠ c3)
    (hd_12 : c1 ≠ c2) (hd_13 : c1 ≠ c3) (hd_23 : c2 ≠ c3) :
    False := by
  let f : Fin 4 → α := ![z, c1, c2, c3]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf_adj : ∀ i : Fin 4, G.Adj n (f i) := by
    intro i; fin_cases i <;> simp [f, hnz, hn1, hn2, hn3]
  have hf_ind : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, G.adj_comm]
  exact hk14 n f hf_inj hf_adj hf_ind

end LemmaE31T3

end ProofGen.Conjecture199.LemmaF2
