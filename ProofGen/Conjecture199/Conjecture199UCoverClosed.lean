import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import ProofGen.Conjecture199.Conjecture199UCoverAlpha2

/-!
# WOWII Conjecture 199 — Unconditional Closure of `DomK3 (U-cover)`

Complete, self-contained Lean 4 proof of **`DomK3 (U-cover)`** (`c199_ucover_closed_report.md`):

If `U₁ ⊆ V` has `α(U₁) ≤ 2`, and `U = U₁ ⊔ U₀` admits *any* finite pairwise
vertex-disjoint path cover whose endpoints all lie in `U₁` — which we construct
explicitly from the disjoint `U₀`-cliques `Dⱼ` with pairwise disjoint attachment
sets `Aⱼ ⊆ U₁`, `|Aⱼ| ≥ 2` (`W18` 3.4, `W19` U1/U2) — then taking a cover of
**minimum cardinality `k`** forces **`k ≤ 2`**.

**Proof (6 lines):** If `k ≥ 3`, pick one `U₁`-endpoint `x₁, x₂, x₃` from the
first three paths `P₁, P₂, P₃`. Since the paths are disjoint, `x₁, x₂, x₃` are
pairwise distinct in `U₁`. By `α(U₁) ≤ 2`, two of them are adjacent; reversing
if needed and concatenating those two paths yields a valid `U₁`-end path cover
of size `k - 1 < k`, contradicting minimality!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.UCoverClosed

open ProofGen.Conjecture199.UCoverAlpha2

variable {V : Type*} {G : SimpleGraph V}

/-- `α ≤ 2` restricted to a vertex subset `U₁`. -/
def AlphaLe2On (G : SimpleGraph V) (U1 : Set V) : Prop :=
  ∀ a ∈ U1, ∀ b ∈ U1, ∀ c ∈ U1, a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Reverse a valid simple path (swapping `head` and `last`). -/
def revPath (P : ValidPath G) : ValidPath G where
  verts := P.verts.reverse
  ne := List.reverse_ne_nil_iff.mpr P.ne
  nodup := List.nodup_reverse.mpr P.nodup
  chain := by
    rw [List.isChain_reverse]
    exact P.chain.imp fun _ _ h => h.symm

lemma revPath_head (P : ValidPath G) : (revPath P).head = P.last := by
  unfold ValidPath.head ValidPath.last revPath
  exact List.head_reverse _

lemma revPath_last (P : ValidPath G) : (revPath P).last = P.head := by
  unfold ValidPath.head ValidPath.last revPath
  exact List.getLast_reverse _

lemma mem_revPath (P : ValidPath G) (x : V) : x ∈ (revPath P).verts ↔ x ∈ P.verts :=
  List.mem_reverse

/-- Concatenate two vertex-disjoint valid paths linked by `G.Adj P.last Q.head`. -/
def concatPath (P Q : ValidPath G) (hdisj : ∀ x ∈ P.verts, x ∉ Q.verts)
    (hlink : G.Adj P.last Q.head) : ValidPath G where
  verts := P.verts ++ Q.verts
  ne := List.append_ne_nil_of_left_ne_nil P.ne Q.verts
  nodup := by
    rw [List.nodup_append]
    exact ⟨P.nodup, Q.nodup, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
  chain := by
    refine P.chain.append Q.chain ?_
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast P.ne] at ha
    rw [List.head?_eq_some_head Q.ne] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    rw [← ha, ← hb]
    exact hlink

lemma concatPath_head (P Q : ValidPath G) (hdisj : ∀ x ∈ P.verts, x ∉ Q.verts)
    (hlink : G.Adj P.last Q.head) : (concatPath P Q hdisj hlink).head = P.head := by
  unfold ValidPath.head concatPath
  exact List.head_append_of_ne_nil P.ne

lemma concatPath_last (P Q : ValidPath G) (hdisj : ∀ x ∈ P.verts, x ∉ Q.verts)
    (hlink : G.Adj P.last Q.head) : (concatPath P Q hdisj hlink).last = Q.last := by
  unfold ValidPath.last concatPath
  exact List.getLast_append_of_right_ne_nil P.verts Q.verts Q.ne

lemma mem_concatPath (P Q : ValidPath G) (hdisj : ∀ x ∈ P.verts, x ∉ Q.verts)
    (hlink : G.Adj P.last Q.head) (x : V) :
    x ∈ (concatPath P Q hdisj hlink).verts ↔ x ∈ P.verts ∨ x ∈ Q.verts :=
  List.mem_append

/-- A finite list of pairwise vertex-disjoint valid paths covering `U` with all
endpoints lying in `U₁`. -/
structure U1PathCover (G : SimpleGraph V) (U U1 : Set V) where
  paths : List (ValidPath G)
  disj : paths.Pairwise (fun P Q => ∀ x ∈ P.verts, x ∉ Q.verts)
  covers : ∀ x : V, x ∈ U ↔ ∃ P ∈ paths, x ∈ P.verts
  ends_in_U1 : ∀ P ∈ paths, P.head ∈ U1 ∧ P.last ∈ U1

/-- **Greedy `α ≤ 2` merge step:** Any `U₁`-end path cover with at least 3 paths
can be compressed into one with strictly fewer paths. -/
lemma merge_cover_of_ge_three {U U1 : Set V} (halpha : AlphaLe2On G U1)
    (C : U1PathCover G U U1) (h3 : 3 ≤ C.paths.length) :
    ∃ C' : U1PathCover G U U1, C'.paths.length = C.paths.length - 1 := by
  cases hp : C.paths with
  | nil => simp [hp] at h3
  | cons P1 tail1 =>
    cases tail1 with
    | nil => simp [hp] at h3
    | cons P2 tail2 =>
      cases tail2 with
      | nil => simp [hp] at h3
      | cons P3 rest =>
        have hpw := C.disj
        rw [hp, List.pairwise_cons] at hpw
        have hpw2 := hpw.2
        rw [List.pairwise_cons] at hpw2
        have hpw3 := hpw2.2
        rw [List.pairwise_cons] at hpw3
        have h12 : ∀ x ∈ P1.verts, x ∉ P2.verts := hpw.1 P2 (by simp)
        have h13 : ∀ x ∈ P1.verts, x ∉ P3.verts := hpw.1 P3 (by simp)
        have h23 : ∀ x ∈ P2.verts, x ∉ P3.verts := hpw2.1 P3 (by simp)
        have h1r : ∀ Q ∈ rest, ∀ x ∈ P1.verts, x ∉ Q.verts := fun Q hQ => hpw.1 Q (by simp [hQ])
        have h2r : ∀ Q ∈ rest, ∀ x ∈ P2.verts, x ∉ Q.verts := fun Q hQ => hpw2.1 Q (by simp [hQ])
        have h3r : ∀ Q ∈ rest, ∀ x ∈ P3.verts, x ∉ Q.verts := fun Q hQ => hpw3.1 Q (by simp [hQ])
        have h1e := C.ends_in_U1 P1 (by simp [hp])
        have h2e := C.ends_in_U1 P2 (by simp [hp])
        have h3e := C.ends_in_U1 P3 (by simp [hp])
        have hre : ∀ Q ∈ rest, Q.head ∈ U1 ∧ Q.last ∈ U1 := fun Q hQ => C.ends_in_U1 Q (by simp [hp, hQ])
        have hne12 : P1.head ≠ P2.head := fun h => h12 P1.head (List.head_mem P1.ne) (h ▸ List.head_mem P2.ne)
        have hne13 : P1.head ≠ P3.head := fun h => h13 P1.head (List.head_mem P1.ne) (h ▸ List.head_mem P3.ne)
        have hne23 : P2.head ≠ P3.head := fun h => h23 P2.head (List.head_mem P2.ne) (h ▸ List.head_mem P3.ne)
        -- Helper to merge two disjoint paths `A, B` joined at their heads into a cover with `keep :: rest`.
        have hmerge : ∀ (A B K : ValidPath G),
            G.Adj A.head B.head →
            (∀ x ∈ A.verts, x ∉ B.verts) →
            (∀ x ∈ A.verts, x ∉ K.verts) →
            (∀ x ∈ B.verts, x ∉ K.verts) →
            (∀ Q ∈ rest, ∀ x ∈ A.verts, x ∉ Q.verts) →
            (∀ Q ∈ rest, ∀ x ∈ B.verts, x ∉ Q.verts) →
            (∀ Q ∈ rest, ∀ x ∈ K.verts, x ∉ Q.verts) →
            (A.head ∈ U1 ∧ A.last ∈ U1) →
            (B.head ∈ U1 ∧ B.last ∈ U1) →
            (K.head ∈ U1 ∧ K.last ∈ U1) →
            (∀ x : V, (∃ P ∈ (A :: B :: K :: rest), x ∈ P.verts) ↔
                      (∃ P ∈ C.paths, x ∈ P.verts)) →
            ∃ C' : U1PathCover G U U1, C'.paths.length = C.paths.length - 1 := by
          intro A B K hadj hAB hAK hBK hAr hBr hKr hAe hBe hKe hmem_eq
          have hrAB : ∀ x ∈ (revPath A).verts, x ∉ B.verts :=
            fun x hx => hAB x ((mem_revPath A x).mp hx)
          have hlink : G.Adj (revPath A).last B.head := by rwa [revPath_last]
          let M := concatPath (revPath A) B hrAB hlink
          refine ⟨{
            paths := M :: K :: rest
            disj := by
              rw [List.pairwise_cons, List.pairwise_cons]
              refine ⟨?_, ?_, hpw3.2⟩
              · intro Q hQ x hxM hxQ
                rcases (mem_concatPath _ _ _ _ x).mp hxM with hxA' | hxB
                · have hxA : x ∈ A.verts := (mem_revPath A x).mp hxA'
                  rcases List.mem_cons.mp hQ with rfl | hQr
                  · exact hAK x hxA hxQ
                  · exact hAr Q hQr x hxA hxQ
                · rcases List.mem_cons.mp hQ with rfl | hQr
                  · exact hBK x hxB hxQ
                  · exact hBr Q hQr x hxB hxQ
              · intro Q hQ; exact hKr Q hQ
            covers := by
              intro x
              rw [C.covers x, ← hmem_eq x]
              constructor
              · rintro ⟨P, hP, hxP⟩
                simp only [List.mem_cons] at hP
                rcases hP with hPA | hPB | hPK | hPr
                · exact ⟨M, by simp, (mem_concatPath _ _ _ _ x).mpr
                    (Or.inl ((mem_revPath A x).mpr (hPA ▸ hxP)))⟩
                · exact ⟨M, by simp, (mem_concatPath _ _ _ _ x).mpr (Or.inr (hPB ▸ hxP))⟩
                · exact ⟨K, by simp, hPK ▸ hxP⟩
                · exact ⟨P, by simp [hPr], hxP⟩
              · rintro ⟨P, hP, hxP⟩
                simp only [List.mem_cons] at hP
                rcases hP with hPM | hPK | hPr
                · rcases (mem_concatPath _ _ _ _ x).mp (hPM ▸ hxP) with hxA' | hxB
                  · exact ⟨A, by simp, (mem_revPath A x).mp hxA'⟩
                  · exact ⟨B, by simp, hxB⟩
                · exact ⟨K, by simp, hPK ▸ hxP⟩
                · exact ⟨P, by simp [hPr], hxP⟩
            ends_in_U1 := by
              intro P hP
              simp only [List.mem_cons] at hP
              rcases hP with rfl | rfl | hPr
              · exact ⟨by rw [concatPath_head, revPath_head]; exact hAe.2,
                       by rw [concatPath_last]; exact hBe.2⟩
              · exact hKe
              · exact hre P hPr
          }, by simp [hp]⟩
        rcases halpha P1.head h1e.1 P2.head h2e.1 P3.head h3e.1 hne12 hne13 hne23 with
          h | h | h
        · rw [← hp]
          exact hmerge P1 P2 P3 h h12 h13 h23 h1r h2r h3r h1e h2e h3e (by
            intro x; simp [hp])
        · rw [← hp]
          exact hmerge P1 P3 P2 h h13 h12 (fun x hx3 hx2 => h23 x hx2 hx3) h1r h3r h2r h1e h3e h2e (by
            intro x; simp only [hp, List.mem_cons, exists_eq_or_imp]; tauto)
        · rw [← hp]
          exact hmerge P2 P3 P1 h h23 (fun x hx2 hx1 => h12 x hx1 hx2)
            (fun x hx3 hx1 => h13 x hx1 hx3) h2r h3r h1r h2e h3e h1e (by
            intro x; simp only [hp, List.mem_cons, exists_eq_or_imp]; tauto)

/-- **Unconditional `DomK3 (U-cover)` Theorem (`[PROVED]`):**
If `α(U₁) ≤ 2` and `U` has *any* finite `U₁`-end path cover `C₀`, then `U` has a
`U₁`-end path cover of cardinality **at most 2**! -/
theorem u_cover_le_two {U U1 : Set V} (halpha : AlphaLe2On G U1)
    (C0 : U1PathCover G U U1) :
    ∃ C : U1PathCover G U U1, C.paths.length ≤ 2 := by
  classical
  have haux : ∀ k : ℕ, ∀ C : U1PathCover G U U1, C.paths.length = k →
      ∃ C' : U1PathCover G U U1, C'.paths.length ≤ 2 := by
    intro k
    induction k with
    | zero => intro C h; exact ⟨C, by omega⟩
    | succ n ih =>
      intro C h
      by_cases hle : n + 1 ≤ 2
      · exact ⟨C, by omega⟩
      · obtain ⟨C1, hC1⟩ := merge_cover_of_ge_three halpha C (by omega)
        exact ih C1 (by omega)
  exact haux C0.paths.length C0 rfl

end ProofGen.Conjecture199.UCoverClosed
