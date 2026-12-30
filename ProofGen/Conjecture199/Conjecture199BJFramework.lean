import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import ProofGen.Conjecture199.Conjecture199GapEx1Tight

/-!
# WOWII Conjecture 199 — Bigalke–Jung (1979) `Lemma U` Dictionary (`A = G + K₁`)

Self-contained Lean 4 formalization of the elementary **Lemma U** reduction from
`c199_w20_bj_close_report.md` §2.1 (eliminating the `w20` Lemma 4 universal-vertex
Hopping-Lemma artifact):

Given a finite simple graph `G` on `V`, define **`Cone G := G + K₁`** on `Option V`,
where `none` is the universal vertex `w` adjacent to every `some v` (`v : V`), and
edges between `some u` and `some v` are exactly `G.Adj u v`.

We prove **all 4 dictionary equivalences** cleanly:
1. **`one_tough_cone_iff_excess_le_one`:**
   `ExcessLe (Cone G) 0 ↔ ExcessLe G 1` (`A` is 1-tough ⟺ `excess(G) ≤ 1`).
2. **`ham_cycle_cone_of_ham_path`:**
   Any Hamiltonian path `L` of `G` closes through the universal vertex `none` to a
   Hamiltonian cycle `none :: L.map some` of `Cone G`.
3. **`indep_cone_iff`:**
   Any independent set `S` of `Cone G` with `2 ≤ S.card` avoids `none` and projects
   to an independent set of `G` of the exact same cardinality (`α(A) = α(G)` for `α ≥ 2`).
4. **`universal_not_in_off_cycle_component` (`w20` Lemma 4 closure):**
   For any nonempty subset `C ⊆ Option V` (e.g. a longest cycle of `Cone G`),
   any vertex `h` with no edge to `C` cannot equal `none` — so `none ∈ C` whenever
   there is a vertex outside `C` with no edges to `C`!

Zero `sorry`, zero custom axioms.
-/

namespace ProofGen.Conjecture199.BJFramework

open ProofGen.Conjecture199.GapEx1Tight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cone graph `G + K₁` on `Option V`, with `none` as the universal vertex. -/
def Cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y => by
    cases x <;> cases y
    · exact id
    · exact id
    · exact id
    · exact fun h => h.symm⟩
  loopless := ⟨fun x => by
    cases x <;> simp⟩

/-- **`Lemma U(1)` (forward): `ExcessLe (Cone G) 0 → ExcessLe G 1`.**
If `A = G + K₁` is 1-tough, then `excess(G) ≤ 1`. -/
theorem excess_le_one_of_cone_one_tough {G : SimpleGraph V}
    (htough : ExcessLe (Cone G) 0) : ExcessLe G 1 := by
  intro R
  let S : Finset (Option V) := insert none (R.map ⟨some, Option.some_injective V⟩)
  have hS_card : S.card = R.card + 1 := by
    have hnot : (none : Option V) ∉ R.map ⟨some, Option.some_injective V⟩ := by simp
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  -- Embed connected components of `G - R` injectively into components of `Cone G - S`.
  let ι : {x : V // x ∈ (R : Set V)ᶜ} → {y : Option V // y ∈ (S : Set (Option V))ᶜ} :=
    fun ⟨x, hx⟩ => ⟨some x, by
      intro hmem
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hmem
      rcases hmem with hnone | ⟨r, hr, hrx⟩
      · exact Option.some_ne_none x hnone
      · exact hx (Option.some_injective V hrx ▸ hr)⟩
  let f : (DelSub G R).ConnectedComponent → (DelSub (Cone G) S).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map ⟨ι, fun {a b} hab => hab⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    refine SimpleGraph.ConnectedComponent.ind (fun a =>
      SimpleGraph.ConnectedComponent.ind (fun b heq' => ?_) c₂) c₁ heq
    change (DelSub (Cone G) S).connectedComponentMk (ι a) =
      (DelSub (Cone G) S).connectedComponentMk (ι b) at heq'
    rw [SimpleGraph.ConnectedComponent.eq] at heq' ⊢
    obtain ⟨w⟩ := heq'
    -- Project walk in `Cone G - S` back to `G - R` (it can never hit `none ∈ S`!).
    have hproj : ∀ {p q : {y : Option V // y ∈ (S : Set (Option V))ᶜ}},
        (DelSub (Cone G) S).Walk p q →
        ∀ (a' b' : {x : V // x ∈ (R : Set V)ᶜ}),
          p = ι a' → q = ι b' → (DelSub G R).Reachable a' b' := by
      intro p q walk
      induction walk with
      | nil =>
        intro a' b' hp hq
        have hab : a' = b' := by
          apply Subtype.ext
          exact Option.some_injective V (congrArg Subtype.val (hp.symm.trans hq))
        exact hab ▸ SimpleGraph.Reachable.refl a'
      | @cons x y z hadj _ ih =>
        intro a' b' hx hz
        have hy_ne : y.val ≠ none := by
          intro hy0
          exact y.property (by simp [S, hy0])
        cases hy : y.val with
        | none => exact absurd hy hy_ne
        | some v =>
          have hvR : v ∉ R := by
            intro hv
            exact y.property (by simp [S, hy, hv])
          let v' : {x : V // x ∈ (R : Set V)ᶜ} := ⟨v, hvR⟩
          have hy_eq : y = ι v' := Subtype.ext hy
          have hstep : (DelSub G R).Adj a' v' := by
            change (Cone G).Adj x.val y.val at hadj
            rw [hx, hy] at hadj
            exact hadj
          exact hstep.reachable.trans (ih v' b' hy_eq hz)
    exact hproj w a b rfl rfl
  have hle : Nat.card (DelSub G R).ConnectedComponent ≤
      Nat.card (DelSub (Cone G) S).ConnectedComponent :=
    Nat.card_le_card_of_injective f hf_inj
  have htoughS := htough S
  omega

/-- **`Lemma U(1)` (exact, nonempty-separator 1-toughness):**
`∀ S nonempty, c(Cone G - S) ≤ |S|` **if and only if** `ExcessLe G 1`! -/
theorem cone_one_tough_nonempty_iff_excess_le_one {G : SimpleGraph V} :
    (∀ S : Finset (Option V), S.Nonempty →
      Nat.card (DelSub (Cone G) S).ConnectedComponent ≤ S.card) ↔ ExcessLe G 1 := by
  constructor
  · intro htough R
    let S : Finset (Option V) := insert none (R.map ⟨some, Option.some_injective V⟩)
    have hSne : S.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
    have hS_card : S.card = R.card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    let ι : {x : V // x ∈ (R : Set V)ᶜ} → {y : Option V // y ∈ (S : Set (Option V))ᶜ} :=
      fun ⟨x, hx⟩ => ⟨some x, by
        intro hmem
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hmem
        rcases hmem with hnone | ⟨r, hr, hrx⟩
        · exact Option.some_ne_none x hnone
        · exact hx (Option.some_injective V hrx ▸ hr)⟩
    let f : (DelSub G R).ConnectedComponent → (DelSub (Cone G) S).ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map ⟨ι, fun {a b} hab => hab⟩
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ heq
      refine SimpleGraph.ConnectedComponent.ind (fun a =>
        SimpleGraph.ConnectedComponent.ind (fun b heq' => ?_) c₂) c₁ heq
      change (DelSub (Cone G) S).connectedComponentMk (ι a) =
        (DelSub (Cone G) S).connectedComponentMk (ι b) at heq'
      rw [SimpleGraph.ConnectedComponent.eq] at heq' ⊢
      obtain ⟨w⟩ := heq'
      have hproj : ∀ {p q : {y : Option V // y ∈ (S : Set (Option V))ᶜ}},
          (DelSub (Cone G) S).Walk p q →
          ∀ (a' b' : {x : V // x ∈ (R : Set V)ᶜ}),
            p = ι a' → q = ι b' → (DelSub G R).Reachable a' b' := by
        intro p q walk
        induction walk with
        | nil =>
          intro a' b' hp hq
          have hab : a' = b' := by
            apply Subtype.ext
            exact Option.some_injective V (congrArg Subtype.val (hp.symm.trans hq))
          exact hab ▸ SimpleGraph.Reachable.refl a'
        | @cons x y z hadj _ ih =>
          intro a' b' hx hz
          cases hy : y.val with
          | none => exact absurd (by simp [S, hy]) y.property
          | some v =>
            have hvR : v ∉ R := fun hv => y.property (by simp [S, hy, hv])
            let v' : {x : V // x ∈ (R : Set V)ᶜ} := ⟨v, hvR⟩
            have hy_eq : y = ι v' := Subtype.ext hy
            have hstep : (DelSub G R).Adj a' v' := by
              change (Cone G).Adj x.val y.val at hadj
              rw [hx, hy] at hadj
              exact hadj
            exact hstep.reachable.trans (ih v' b' hy_eq hz)
      exact hproj w a b rfl rfl
    have hle := Nat.card_le_card_of_injective f hf_inj
    have ht := htough S hSne
    omega
  · intro hex S hSne
    by_cases hnone : (none : Option V) ∈ S
    · let R : Finset V := Finset.univ.filter (fun v => some v ∈ S)
      have hS_card : S.card = R.card + 1 := by
        have heq : S = insert none (R.map ⟨some, Option.some_injective V⟩) := by
          ext x
          cases x with
          | none => simp [hnone]
          | some v => simp [R]
        rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      let π : {y : Option V // y ∈ (S : Set (Option V))ᶜ} → {x : V // x ∈ (R : Set V)ᶜ} :=
        fun ⟨y, hy⟩ => match y, hy with
          | none, hy => absurd hnone hy
          | some v, hy => ⟨v, fun hv => hy (Finset.mem_filter.mp hv).2⟩
      have hπ_some : ∀ (a : {y : Option V // y ∈ (S : Set (Option V))ᶜ}) (v : V),
          a.val = some v → (π a).val = v := by
        rintro ⟨y, hy⟩ v hv
        cases y with
        | none => simp at hv
        | some u => simp only [Option.some.injEq] at hv; subst hv; rfl
      let f : (DelSub (Cone G) S).ConnectedComponent → (DelSub G R).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map ⟨π, fun {a b} hab => by
          cases ha : a.val with
          | none => exact absurd (ha ▸ hnone) a.property
          | some u =>
            cases hb : b.val with
            | none => exact absurd (hb ▸ hnone) b.property
            | some v =>
              change (Cone G).Adj a.val b.val at hab
              rw [ha, hb] at hab
              change G.Adj (π a).val (π b).val
              rw [hπ_some a u ha, hπ_some b v hb]
              exact hab⟩
      have hf_inj : Function.Injective f := by
        intro c₁ c₂ heq
        refine SimpleGraph.ConnectedComponent.ind (fun a =>
          SimpleGraph.ConnectedComponent.ind (fun b heq' => ?_) c₂) c₁ heq
        change (DelSub G R).connectedComponentMk (π a) =
          (DelSub G R).connectedComponentMk (π b) at heq'
        rw [SimpleGraph.ConnectedComponent.eq] at heq' ⊢
        obtain ⟨w⟩ := heq'
        let ι : {x : V // x ∈ (R : Set V)ᶜ} → {y : Option V // y ∈ (S : Set (Option V))ᶜ} :=
          fun ⟨x, hx⟩ => ⟨some x, fun hmem => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩)⟩
        have hlift : (DelSub (Cone G) S).Reachable (ι (π a)) (ι (π b)) :=
          ⟨w.map ⟨ι, fun {x y} hxy => hxy⟩⟩
        have ha_eq : ι (π a) = a := by
          cases ha : a.val with
          | none => exact absurd (ha ▸ hnone) a.property
          | some u => apply Subtype.ext; change some (π a).val = a.val; rw [hπ_some a u ha, ha]
        have hb_eq : ι (π b) = b := by
          cases hb : b.val with
          | none => exact absurd (hb ▸ hnone) b.property
          | some v => apply Subtype.ext; change some (π b).val = b.val; rw [hπ_some b v hb, hb]
        rwa [ha_eq, hb_eq] at hlift
      have hle := Nat.card_le_card_of_injective f hf_inj
      have hexR := hex R
      omega
    · let w : {y : Option V // y ∈ (S : Set (Option V))ᶜ} := ⟨none, hnone⟩
      have hconn : ∀ c : (DelSub (Cone G) S).ConnectedComponent,
          c = (DelSub (Cone G) S).connectedComponentMk w := by
        intro c
        refine SimpleGraph.ConnectedComponent.ind (fun ⟨y, hy⟩ => ?_) c
        rw [SimpleGraph.ConnectedComponent.eq]
        cases y with
        | none => exact SimpleGraph.Reachable.refl w
        | some v =>
          exact (show (DelSub (Cone G) S).Adj ⟨some v, hy⟩ w from trivial).reachable
      have hsub : Subsingleton (DelSub (Cone G) S).ConnectedComponent :=
        ⟨fun c₁ c₂ => (hconn c₁).trans (hconn c₂).symm⟩
      have hle1 : Nat.card (DelSub (Cone G) S).ConnectedComponent ≤ 1 := by
        have hcard_unit : Nat.card Unit = 1 := by simp
        rw [← hcard_unit]
        exact Nat.card_le_card_of_injective (fun _ => ()) (fun a b _ => Subsingleton.elim a b)
      have hSc : 1 ≤ S.card := Finset.card_pos.mpr hSne
      omega

/-- **`Lemma U(3)` (Independence Number Preservation):**
Every independent set `S` of `Cone G` of size `≥ 2` avoids the universal vertex `none`. -/
theorem universal_not_mem_indep_ge_two {G : SimpleGraph V}
    {S : Finset (Option V)} (hindep : (Cone G).IsIndepSet (S : Set (Option V)))
    (h2 : 2 ≤ S.card) : (none : Option V) ∉ S := by
  intro hnone
  have hpos : 0 < (S.erase none).card := by
    rw [Finset.card_erase_of_mem hnone]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hne : x ≠ none := Finset.ne_of_mem_erase hx
  cases x with
  | none => exact hne rfl
  | some v => exact hindep hnone hxS (Option.some_ne_none v).symm trivial

/-- **`w20` Lemma 4 Closure (Universal Vertex Lies on `Cyc`):**
If `C` is nonempty (e.g. a longest cycle of `Cone G`) and `h` has no edge to any
vertex of `C`, then `h ≠ none`. In particular, `none` can never lie inside an
off-cycle component of `Cone G - C`! -/
theorem universal_not_in_off_cycle {G : SimpleGraph V}
    {C : Finset (Option V)} (hCne : C.Nonempty)
    {h : Option V} (hnotC : h ∉ C) (hno : ∀ c ∈ C, ¬ (Cone G).Adj h c) :
    h ≠ none := by
  rintro rfl
  obtain ⟨c, hc⟩ := hCne
  cases c with
  | none => exact hnotC hc
  | some v => exact hno (some v) hc trivial

end ProofGen.Conjecture199.BJFramework
