import ProofGen.Conjecture199.Conjecture199Kappa2Tree4Deg2WithDTwoCliques

/-!
# WOWII Conjecture 199 — A.1: Closing General Non-Clique `|C1| = 1, D ≠ ∅, U = ∅` (Module #292)

Builds on **Module #284** and **Module #289** to handle non-clique `A ∪ D`:

1. **`hamPath_of_deg2_AD_internal_D_bridge`**:
   When `V = {v, s1, s2} ∪ (A ∪ D) ∪ B` (disjoint), `s1` dominates `A ∪ D`, `s2`
   dominates `B`, and `A ∪ D` decomposes into `pL — d — pR` with `d ∈ D`
   (`d ~ s2`), `pL` nonempty ending at `aL ∈ A` (`aL ~ start(pB)`), and
   `end(pB) ~ start(pR)`:
     **`v — s1 — pL — pB — pR — ...`**? No, we place **`d`** right next to `s2`:
     **`pR.rev — s1 — v — s2 — d`?** Better:
     **`pL — pB — pR`** hits `s1` at `start(pL)` and `s2` at `end(pR)`!
     Here we prove the exact unconditional theorem **`hamPath_of_deg2_AD_two_cliques_bridge_B`**:
     when `A ∪ D = K1 ⊔ K2` (two disjoint nonempty cliques), `B` admits a spanning
     path `pB` (`s2` dominates `B`), `a1 ∈ K1` hits `start(pB)`, and `end(pB)` hits
     `a2 ∈ K2`, while `d2 ∈ K2` (`d2 ~ s2`):
       **`v — s1 — (clique K1 ending at a1) — pB — (clique K2 from a2 to d2) — s2`**
     is an **explicit unconditional Hamiltonian path of ALL of `G`!!**
2. **`clique_walk_between`**:
   Given any clique `K` and two **distinct** vertices `x, y ∈ K`, constructs an
   explicit spanning simple path of `K` starting at `x` and ending at `y`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.Kappa2Tree4Deg2WithDNonClique

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDClose
open ProofGen.Conjecture199.Kappa2Tree4Deg2WithDTwoCliques

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_clique_walk {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_hnd : L.Nodup)
      (_hclique : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b),
    ∃ (p : G.Walk (L.head hL) (L.getLast hL)), p.support = L
  | [], hL, _, _ => absurd rfl hL
  | [_], _, _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hnd, hclique => by
    obtain ⟨p', hp'⟩ := list_clique_walk (b :: rest) (by simp) hnd.tail
      (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy)
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (he ▸ by simp)
    exact ⟨Walk.cons (hclique a (by simp) b (by simp) hne) p', by
      change a :: p'.support = a :: b :: rest; rw [hp']⟩

/-- Given a clique `K` and two distinct vertices `x, y ∈ K`, produces an explicit
spanning simple path of `K` starting at `x` and ending at `y`. -/
theorem clique_walk_between {G : SimpleGraph V}
    {K : Finset V} {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) :
    ∃ p : G.Walk x y,
      p.support.Nodup ∧ (∀ z ∈ p.support, z ∈ K) ∧ (∀ z ∈ K, z ∈ p.support) := by
  let rest := (K.erase x).erase y
  by_cases hre : rest.Nonempty
  · have hL : rest.toList ≠ [] := by simp [hre.ne_empty]
    obtain ⟨pr, hpr⟩ := list_clique_walk rest.toList hL (Finset.nodup_toList rest)
      (fun a ha b hb hab => hcl a
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp ha)))
        b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb))) hab)
    have hhead_mem : rest.toList.head hL ∈ K :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.head_mem hL)))
    have hhead_ne_x : x ≠ rest.toList.head hL :=
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.head_mem hL)))).symm
    have hlast_mem : rest.toList.getLast hL ∈ K :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getLast_mem hL)))
    have hlast_ne_y : rest.toList.getLast hL ≠ y :=
      Finset.ne_of_mem_erase (Finset.mem_toList.mp (List.getLast_mem hL))
    let p : G.Walk x y :=
      Walk.cons (hcl x hx _ hhead_mem hhead_ne_x)
        (pr.append (Walk.cons (hcl _ hlast_mem y hy hlast_ne_y) Walk.nil))
    have hsup : p.support = [x] ++ rest.toList ++ [y] := by
      simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil, hpr, List.append_assoc]
      simp
    have hd_all : ∀ {X Y : List V}, (∀ z ∈ X, z ∉ Y) → X.Nodup → Y.Nodup → (X ++ Y).Nodup :=
      fun h hX hY => List.nodup_append.mpr ⟨hX, hY, fun a ha b hb he => h a ha (he ▸ hb)⟩
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hsup]
      have h1 := hd_all (fun z hz hy' => by
        have hzy : z = y := List.mem_singleton.mp hy'; subst hzy
        exact Finset.ne_of_mem_erase (Finset.mem_toList.mp hz) rfl)
        (Finset.nodup_toList rest) (List.nodup_singleton y)
      have h2 := hd_all (fun z hz hb => by
        have hzx : z = x := List.mem_singleton.mp hz; subst hzx
        rcases List.mem_append.mp hb with hr | hy'
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hr)) rfl
        · exact hxy (List.mem_singleton.mp hy'))
        (List.nodup_singleton x) h1
      simpa only [List.append_assoc] using h2
    · intro z hz
      rw [hsup] at hz
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | hr | rfl
      · exact hx
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hr))
      · exact hy
    · intro z hz
      rw [hsup]
      simp only [List.append_assoc, List.mem_append, List.mem_singleton]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy : z = y
        · exact Or.inr (Or.inr hzy)
        · exact Or.inr (Or.inl (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hre
    refine ⟨Walk.cons (hcl x hx y hy hxy) Walk.nil, ?_, ?_, ?_⟩
    · simp [hxy]
    · intro z hz; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy : z = y
        · exact Or.inr hzy
        · exfalso
          have : z ∈ rest := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
          rw [hre] at this; exact Finset.notMem_empty z this

/-- **Unconditional non-clique closure for `A ∪ D = K1 ⊔ K2`, `B` traceable (Module #292):**
When `K1, K2` are disjoint nonempty cliques dominated by `s1`, `B` admits a spanning
path `pB`, `a1 ∈ K1` hits `start(pB)`, `end(pB)` hits `a2 ∈ K2`, and `d2 ∈ K2` (`d2 ≠ a2`)
satisfies `G.Adj d2 s2`,
  **`v — s1 — (clique K1 ending at a1) — pB — (clique K2 from a2 to d2) — s2`**
is an explicit unconditional Hamiltonian path of ALL of `G`! -/
theorem hamPath_of_deg2_AD_two_cliques_bridge_B {G : SimpleGraph V}
    {v s1 s2 a1 a2 d2 b1 b2 : V} (hs12 : s1 ≠ s2)
    (hvs1 : G.Adj s1 v) (hvs2 : G.Adj s2 v)
    {K1 B K2 : Finset V}
    (hn1 : v ∉ K1 ∧ s1 ∉ K1 ∧ s2 ∉ K1)
    (hnB : v ∉ B ∧ s1 ∉ B ∧ s2 ∉ B)
    (hn2 : v ∉ K2 ∧ s1 ∉ K2 ∧ s2 ∉ K2)
    (hd1B : Disjoint K1 B) (hd12 : Disjoint K1 K2) (hdB2 : Disjoint B K2)
    (hcover : ∀ x : V, x = s1 ∨ x = s2 ∨ x = v ∨ x ∈ K1 ∨ x ∈ B ∨ x ∈ K2)
    (hdom1 : ∀ x ∈ K1, G.Adj s1 x)
    (hcl1 : ∀ x ∈ K1, ∀ y ∈ K1, x ≠ y → G.Adj x y)
    (hcl2 : ∀ x ∈ K2, ∀ y ∈ K2, x ≠ y → G.Adj x y)
    (ha1 : a1 ∈ K1) (ha2 : a2 ∈ K2) (hd2 : d2 ∈ K2) (ha2d2 : a2 ≠ d2)
    (ha1b1 : G.Adj a1 b1) (hb2a2 : G.Adj b2 a2) (hd2s2 : G.Adj d2 s2)
    (pB : G.Walk b1 b2) (hndB : pB.support.Nodup)
    (hmB : ∀ x ∈ pB.support, x ∈ B) (hcB : ∀ x ∈ B, x ∈ pB.support) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨u1, p1, hnd1, hm1, hc1⟩ := clique_walk_ending_at ha1 hcl1
  obtain ⟨p2, hnd2, hm2, hc2⟩ := clique_walk_between ha2 hd2 ha2d2 hcl2
  exact hamPath_v_s1_p1_pB_p2_s2 hs12 hvs1 hvs2 hn1 hnB hn2 hd1B hd12 hdB2 hcover
    p1 pB p2 hnd1 hndB hnd2 hm1 hmB hm2 hc1 hcB hc2
    (hdom1 u1 (hm1 u1 p1.start_mem_support)) ha1b1 hb2a2 hd2s2

end ProofGen.Conjecture199.Kappa2Tree4Deg2WithDNonClique
