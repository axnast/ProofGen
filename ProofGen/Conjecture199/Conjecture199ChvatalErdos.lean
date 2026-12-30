module

public import ProofGen.Conjecture199.Conjecture199
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

/-!
# Chvátal–Erdős Hamiltonian Cycle and Path Theorems

Statement: if `G` is a finite connected graph with `α(G) ≤ κ(G)` and `3 ≤ |V|`,
then `G` is Hamiltonian.  Consequently `α(G) ≤ κ(G) + 1` implies `G` has a
Hamiltonian path.

The proof of the cycle form follows the classical Chvátal–Erdős argument:
take a longest cycle `C`; if it does not span, a component `H` of `G - C`
attaches to `C` at a set of vertices with no two cyclically consecutive, and
successors of the attachments together with one vertex of `H` form an
independent set of size `> κ(G) ≥ α(G)`, a contradiction.
-/

open SimpleGraph Classical
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.emptyLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Conjecture199

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Vertex connectivity -/

/-- Any separating set bounds `κ(G)` from above. -/
lemma vertexConnectivity_le_card_of_separator {G : SimpleGraph α} (hconn : G.Connected)
    {S : Finset α} (hS : ¬(G.induce (S : Set α)ᶜ).Connected) :
    ProofGen.Conjecture199.vertexConnectivity G ≤ S.card := by
  unfold ProofGen.Conjecture199.vertexConnectivity
  rw [ite_eq_left hconn]
  exact Nat.sInf_le ⟨S, rfl, Or.inl hS⟩

/-- A set whose deletion leaves a connected graph still bounds `κ` if its card is `|V| - 1`. -/
lemma vertexConnectivity_le_card_of_card_eq {G : SimpleGraph α} (hconn : G.Connected)
    {S : Finset α} (hS : S.card = Fintype.card α - 1) :
    ProofGen.Conjecture199.vertexConnectivity G ≤ S.card := by
  unfold ProofGen.Conjecture199.vertexConnectivity
  rw [ite_eq_left hconn]
  exact Nat.sInf_le ⟨S, rfl, Or.inr hS⟩

lemma vertexConnectivity_le_card_sub_one (G : SimpleGraph α) :
    ProofGen.Conjecture199.vertexConnectivity G ≤ Fintype.card α - 1 := by
  by_cases hconn : G.Connected
  · obtain ⟨x⟩ := hconn.nonempty
    have h := vertexConnectivity_le_card_of_card_eq hconn
      (S := Finset.univ.erase x) (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])
    rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h
  · unfold ProofGen.Conjecture199.vertexConnectivity
    rw [ite_eq_right hconn]
    exact Nat.zero_le _

lemma three_le_card_of_two_le_vertexConnectivity {G : SimpleGraph α}
    (h2 : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) : 3 ≤ Fintype.card α := by
  have := vertexConnectivity_le_card_sub_one G
  omega

/-- A walk from a vertex of `S` to a vertex outside `S` crosses an edge leaving `S`. -/
lemma exists_adj_of_mem_of_notMem {G : SimpleGraph α} {S : Set α} {a z : α}
    (w : G.Walk a z) (ha : a ∈ S) (hz : z ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, y ∈ w.support ∧ G.Adj x y := by
  induction w with
  | nil => exact absurd ha hz
  | @cons u b z h rest ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x, hx, y, hy, hyw, hxy⟩ := ih hb hz
      exact ⟨x, hx, y, hy, List.mem_cons_of_mem _ hyw, hxy⟩
    · exact ⟨u, ha, b, hb, List.mem_cons_of_mem _ rest.start_mem_support, h⟩

/-- `κ(G)` is at most the degree of every vertex. -/
lemma vertexConnectivity_le_degree {G : SimpleGraph α} (hconn : G.Connected) (v : α) :
    ProofGen.Conjecture199.vertexConnectivity G ≤ G.degree v := by
  set S : Finset α := G.neighborFinset v with hSdef
  have hScard : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  by_cases h : G.degree v = Fintype.card α - 1
  · rw [h]
    exact vertexConnectivity_le_card_sub_one G
  · have hex : ∃ u, u ≠ v ∧ ¬G.Adj v u := by
      by_contra hcon
      push Not at hcon
      have hSuniv : S = Finset.univ.erase v := by
        ext w
        rw [hSdef, G.mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun hw => ⟨hw.ne.symm, Finset.mem_univ w⟩, fun hw => hcon w hw.1⟩
      exact h (by rw [← hScard, hSuniv, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])
    obtain ⟨u, huv, hvu⟩ := hex
    refine vertexConnectivity_le_card_of_separator hconn (S := S) ?_
    intro hc
    have hT : ∀ z ∈ (S : Set α)ᶜ, ¬G.Adj v z := by
      intro z hz
      rw [Set.mem_compl_iff, Finset.mem_coe, hSdef, G.mem_neighborFinset] at hz
      exact hz
    have hvT : v ∈ (S : Set α)ᶜ := by
      rw [Set.mem_compl_iff, Finset.mem_coe, hSdef, G.mem_neighborFinset]
      exact G.loopless.irrefl v
    have huT : u ∈ (S : Set α)ᶜ := by
      rw [Set.mem_compl_iff, Finset.mem_coe, hSdef, G.mem_neighborFinset]
      exact hvu
    obtain ⟨p⟩ := hc.preconnected ⟨v, hvT⟩ ⟨u, huT⟩
    let w : G.Walk v u := p.map ⟨Subtype.val, fun {x y} h => (SimpleGraph.induce_adj).mp h⟩
    have hsupp : ∀ y ∈ w.support, y ∈ (S : Set α)ᶜ := by
      intro y hy
      have hw : w.support = p.support.map Subtype.val := Walk.support_map ..
      rw [hw] at hy
      obtain ⟨⟨y', hy'⟩, -, rfl⟩ := List.mem_map.mp hy
      exact hy'
    obtain ⟨x, hx, y, hy, hyw, hxy⟩ :=
      exists_adj_of_mem_of_notMem w (a := v) (z := u) (S := {v})
        (by simp) (by simp [huv])
    have hxv : x = v := by simpa using hx
    subst hxv
    exact hT y (hsupp y hyw) hxy

lemma two_le_degree {G : SimpleGraph α} (hconn : G.Connected)
    (h2 : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) (v : α) : 2 ≤ G.degree v :=
  h2.trans (vertexConnectivity_le_degree hconn v)

/-- If `κ(G) ≥ 2`, deleting any single vertex keeps `G` connected. -/
lemma connected_induce_compl_singleton {G : SimpleGraph α} (hconn : G.Connected)
    (h2 : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) (x : α) :
    (G.induce ({x}ᶜ : Set α)).Connected := by
  have hcard : 3 ≤ Fintype.card α := three_le_card_of_two_le_vertexConnectivity h2
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) x
  refine { preconnected := fun a b => ?_, nonempty := ⟨y, by simpa using hy⟩ }
  by_contra hnab
  have hnc : ¬(G.induce (({x} : Finset α) : Set α)ᶜ).Connected := by
    intro hc
    have hc' := hc
    rw [Finset.coe_singleton] at hc'
    exact hnab (hc'.preconnected a b)
  have hle := vertexConnectivity_le_card_of_separator hconn (S := {x}) hnc
  simp only [Finset.card_singleton] at hle
  omega

/-- A connected graph with `κ(G) ≥ 2` contains a cycle. -/
lemma exists_isCycle_of_two_le_vertexConnectivity {G : SimpleGraph α} (hconn : G.Connected)
    (h2 : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G) :
    ∃ v : α, ∃ C : G.Walk v v, C.IsCycle := by
  have hcard : 3 ≤ Fintype.card α := three_le_card_of_two_le_vertexConnectivity h2
  have hdeg : ∀ v, 2 ≤ G.degree v := two_le_degree hconn h2
  by_contra hcon
  push Not at hcon
  have htree : G.IsTree := ⟨hconn, hcon⟩
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
  have := hdeg v
  omega

/-! ## Cyclic embeddings of cycles -/

/-- Cyclic successor on `Fin m`. -/
def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

@[simp] lemma next_val {m : ℕ} (i : Fin m) : (next i).val = (i.val + 1) % m := rfl

lemma next_val_of_lt {m : ℕ} {i : Fin m} (h : i.val + 1 < m) : (next i).val = i.val + 1 := by
  rw [next_val, Nat.mod_eq_of_lt h]

lemma next_val_of_eq {m : ℕ} {i : Fin m} (h : i.val + 1 = m) : (next i).val = 0 := by
  rw [next_val, h, Nat.mod_self]

lemma next_injective {m : ℕ} : Function.Injective (@next m) := by
  intro i j hij
  have h : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
  have hi : i.val < m := i.isLt
  have hj : j.val < m := j.isLt
  have key : ∀ (k : ℕ), k < m → (k + 1) % m = if k + 1 = m then 0 else k + 1 := by
    intro k hk
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key i.val hi, key j.val hj] at h
  by_cases h1 : i.val + 1 = m <;> by_cases h2 : j.val + 1 = m <;> simp [h1, h2] at h <;> omega

lemma next_iter_val {m : ℕ} (i : Fin m) (t : ℕ) :
    ((next^[t]) i).val = (i.val + t) % m := by
  induction t with
  | zero => rw [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', next_val, ih]
    have hmod : ∀ k : ℕ, (k % m + 1) % m = (k + 1) % m := by
      intro k
      rcases lt_or_ge m 2 with hm | hm
      · interval_cases m <;> simp
      · have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        conv_rhs => rw [Nat.add_mod k 1 m, h1]
    exact hmod _

lemma next_iter_self {m : ℕ} (i : Fin m) : (next^[m]) i = i := by
  apply Fin.ext
  rw [next_iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma next_iter_eq_self_iff {m : ℕ} {i : Fin m} {t : ℕ} (ht : t ≤ m) :
    (next^[t]) i = i ↔ t = 0 ∨ t = m := by
  constructor
  · intro h
    have hv : (i.val + t) % m = i.val := by rw [← next_iter_val]; exact congrArg Fin.val h
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · exact Or.inl ht0
    · right
      rcases lt_or_eq_of_le ht with hlt | heq
      · exfalso
        have hlt2 : i.val + t < 2 * m := by omega
        rcases lt_or_ge (i.val + t) m with hlt' | hge'
        · rw [Nat.mod_eq_of_lt hlt'] at hv
          omega
        · rw [Nat.mod_eq_sub_mod hge'] at hv
          have : i.val + t - m < m := by omega
          rw [Nat.mod_eq_of_lt this] at hv
          omega
      · exact heq
  · rintro (rfl | rfl)
    · simp
    · exact next_iter_self i

lemma next_iter_eq_self_iff_of_lt {m : ℕ} {i : Fin m} {t : ℕ} (ht : t < m) :
    (next^[t]) i = i ↔ t = 0 := by
  rw [next_iter_eq_self_iff (by omega)]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

lemma next_iter_injective {m : ℕ} (t : ℕ) : Function.Injective (fun i : Fin m => (next^[t]) i) :=
  next_injective.iterate t

lemma next_iter_eq_iff {m : ℕ} {i : Fin m} {s t : ℕ} (hs : s < m) (ht : t < m) :
    (next^[s]) i = (next^[t]) i ↔ s = t := by
  have key : ∀ a b : ℕ, a ≤ b → b < m → (next^[a]) i = (next^[b]) i → a = b := by
    intro a b hab hb h
    have h2 : (next^[a]) ((next^[b - a]) i) = (next^[a]) i := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab]
      exact h.symm
    have h3 : (next^[b - a]) i = i := next_iter_injective a h2
    have h4 := (next_iter_eq_self_iff_of_lt (i := i) (t := b - a) (by omega)).mp h3
    omega
  constructor
  · intro h
    rcases le_total s t with hle | hle
    · exact key s t hle ht h
    · exact (key t s hle hs h.symm).symm
  · rintro rfl
    rfl

/-- Forward cyclic distance. -/
def fdist {m : ℕ} (i j : Fin m) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else j.val + m - i.val

lemma fdist_lt {m : ℕ} (i j : Fin m) : fdist i j < m := by
  unfold fdist
  split_ifs with h <;> omega

lemma next_iter_fdist {m : ℕ} (i j : Fin m) : (next^[fdist i j]) i = j := by
  apply Fin.ext
  rw [next_iter_val]
  unfold fdist
  split_ifs with h
  · rw [Nat.add_sub_cancel' h, Nat.mod_eq_of_lt j.isLt]
  · have hsum : i.val + (j.val + m - i.val) = j.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma fdist_eq_zero_iff {m : ℕ} {i j : Fin m} : fdist i j = 0 ↔ i = j := by
  constructor
  · intro h
    have := next_iter_fdist i j
    rw [h, Function.iterate_zero_apply] at this
    exact this
  · rintro rfl
    unfold fdist
    simp

lemma fdist_pos_of_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) : 0 < fdist i j := by
  rw [Nat.pos_iff_ne_zero]
  exact fun h0 => h (fdist_eq_zero_iff.mp h0)

/-- A embedded cycle of length `m` in `G`: an injective cyclic sequence of vertices
with consecutive vertices adjacent. -/
structure CyclicEmb (G : SimpleGraph α) (m : ℕ) where
  hm : 3 ≤ m
  c : Fin m → α
  inj : Function.Injective c
  adj : ∀ i : Fin m, G.Adj (c i) (c (next i))

namespace CyclicEmb

variable {G : SimpleGraph α} {m : ℕ}

/-- `t`-fold successor, defined recursively so that it unfolds definitionally. -/
@[reducible] def iterNext {m : ℕ} (i : Fin m) (t : ℕ) : Fin m := Nat.rec i (fun _ ih => next ih) t

@[simp] lemma iterNext_zero {m : ℕ} (i : Fin m) : iterNext i 0 = i := rfl

@[simp] lemma iterNext_succ {m : ℕ} (i : Fin m) (t : ℕ) :
    iterNext i (t + 1) = next (iterNext i t) := rfl

lemma iterNext_eq_iterate {m : ℕ} (i : Fin m) (t : ℕ) : iterNext i t = next^[t] i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterNext_succ, ih, Function.iterate_succ_apply']

/-- The arc of the embedded cycle starting at `i` and taking `t` steps. -/
def arcWalk (E : CyclicEmb G m) (i : Fin m) :
    (t : ℕ) → G.Walk (E.c i) (E.c (iterNext i t))
  | 0 => Walk.nil
  | t + 1 => (arcWalk E i t).concat (E.adj (iterNext i t))

@[simp] lemma arcWalk_zero (E : CyclicEmb G m) (i : Fin m) : E.arcWalk i 0 = Walk.nil := rfl

@[simp] lemma arcWalk_succ (E : CyclicEmb G m) (i : Fin m) (t : ℕ) :
    E.arcWalk i (t + 1) = (E.arcWalk i t).concat (E.adj (iterNext i t)) := rfl

lemma arcWalk_length (E : CyclicEmb G m) (i : Fin m) :
    ∀ t : ℕ, (E.arcWalk i t).length = t
  | 0 => rfl
  | t + 1 => by rw [arcWalk_succ, Walk.length_concat, arcWalk_length E i t]

lemma arcWalk_support (E : CyclicEmb G m) (i : Fin m) :
    ∀ t : ℕ, (E.arcWalk i t).support = (List.range (t + 1)).map (fun s => E.c (iterNext i s))
  | 0 => by simp
  | t + 1 => by
    rw [arcWalk_succ, Walk.support_concat, arcWalk_support E i t]
    have h : List.range (t + 1 + 1) = List.range (t + 1) ++ [t + 1] := by
      rw [show t + 1 + 1 = (t + 1).succ from rfl, List.range_succ]
    rw [h, List.map_append]
    simp

lemma arcWalk_isPath (E : CyclicEmb G m) (i : Fin m) {t : ℕ} (ht : t < m) :
    (E.arcWalk i t).IsPath := by
  rw [Walk.isPath_def, arcWalk_support, List.nodup_map_iff_inj_on List.nodup_range]
  intro s hs s' hs' h
  rw [List.mem_range] at hs hs'
  rw [iterNext_eq_iterate, iterNext_eq_iterate] at h
  exact next_iter_eq_iff (by omega) (by omega) |>.mp (E.inj h)

end CyclicEmb

/-- `HasCycle G m` : `G` contains a cycle of length `m`. -/
def HasCycle (G : SimpleGraph α) (m : ℕ) : Prop := Nonempty (CyclicEmb G m)

namespace CyclicEmb

variable {G : SimpleGraph α} {v : α} {C : G.Walk v v}

/-- A closed walk that is a cycle gives a cyclic embedding. -/
def ofIsCycle (hC : C.IsCycle) : CyclicEmb G C.length where
  hm := hC.three_le_length
  c i := C.getVert i.val
  inj i j hij := by
    apply Fin.ext
    have hi : (i : ℕ) ≤ C.length - 1 := by have := i.isLt; omega
    have hj : (j : ℕ) ≤ C.length - 1 := by have := j.isLt; omega
    exact hC.getVert_injOn' hi hj hij
  adj i := by
    have hi : i.val < C.length := i.isLt
    have hnext : C.getVert (next i).val = C.getVert (i.val + 1) := by
      rw [next_val]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have h1 : (↑i : ℕ) + 1 = C.length := h
        have h0 : (↑i + 1) % C.length = 0 := by rw [h1, Nat.mod_self]
        rw [h0, h1, C.getVert_zero, C.getVert_length]
    rw [hnext]
    exact C.adj_getVert_succ hi

end CyclicEmb

lemma hasCycle_of_isCycle {G : SimpleGraph α} {v : α} {C : G.Walk v v} (h : C.IsCycle) :
    HasCycle G C.length :=
  ⟨CyclicEmb.ofIsCycle h⟩

/-! ## Vertex set of a cyclic embedding -/

namespace CyclicEmb

variable {G : SimpleGraph α} {m : ℕ}

/-- The vertex set of the embedded cycle. -/
def verts (E : CyclicEmb G m) : Finset α := Finset.univ.image E.c

lemma card_verts (E : CyclicEmb G m) : E.verts.card = m := by
  rw [verts, Finset.card_image_of_injective _ E.inj, Finset.card_univ, Fintype.card_fin]

lemma mem_verts {E : CyclicEmb G m} {z : α} : z ∈ E.verts ↔ ∃ i : Fin m, E.c i = z := by
  simp [verts]

lemma c_mem_verts (E : CyclicEmb G m) (i : Fin m) : E.c i ∈ E.verts := mem_verts.mpr ⟨i, rfl⟩

lemma not_mem_verts_iff {E : CyclicEmb G m} {z : α} : z ∉ E.verts ↔ ∀ i, E.c i ≠ z := by
  simp [mem_verts, eq_comm]

lemma arcWalk_support_subset_verts (E : CyclicEmb G m) (i : Fin m) (t : ℕ) :
    ∀ z ∈ (E.arcWalk i t).support, z ∈ E.verts := by
  intro z hz
  rw [arcWalk_support] at hz
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
  exact E.c_mem_verts _

lemma mem_arcWalk_support_iff {E : CyclicEmb G m} {i : Fin m} {t : ℕ} {z : α} :
    z ∈ (E.arcWalk i t).support ↔ ∃ s ≤ t, E.c (iterNext i s) = z := by
  rw [arcWalk_support]
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact ⟨s, Nat.lt_succ_iff.mp (List.mem_range.mp hs), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩

lemma iterNext_next_sub (i : Fin m) (t : ℕ) (ht : t ≤ m) : iterNext (next^[t] i) (m - t) = i := by
  rw [iterNext_eq_iterate, ← Function.iterate_add_apply, Nat.sub_add_cancel ht, next_iter_self]

lemma next_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : next i ≠ i := by
  intro h
  have := (next_iter_eq_self_iff_of_lt (i := i) (t := 1) (by omega)).mp (by simpa using h)
  omega

lemma iterate_one (i : Fin m) : next^[1] i = next i := by rw [Function.iterate_one]

end CyclicEmb

namespace CyclicEmb

variable {G : SimpleGraph α} {m : ℕ}

lemma fdist_next_eq {i j : Fin m} (hij : i.val < j.val) :
    fdist (next i) j = j.val - i.val - 1 := by
  unfold fdist
  rw [next_val_of_lt (by omega), ite_eq_left (by omega)]
  omega

lemma fdist_next_next_eq {i j : Fin m} (hij : i.val < j.val) :
    fdist (next j) i = i.val + m - j.val - 1 := by
  unfold fdist
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
  · rw [next_val_of_lt hlt, ite_eq_right (by omega)]
    omega
  · rw [next_val_of_eq heq, ite_eq_left (by omega)]
    omega

lemma fdist_next_add_fdist {i j : Fin m} (hij : i.val < j.val) :
    fdist (next i) j + fdist (next j) i = m - 2 := by
  rw [fdist_next_eq hij, fdist_next_next_eq hij]
  omega

lemma next_iter_next_val_left {i j : Fin m} (hij : i.val < j.val) {s : ℕ}
    (hs : s ≤ fdist (next i) j) : ((next^[s]) (next i)).val = i.val + 1 + s := by
  rw [next_iter_val, next_val_of_lt (by omega), Nat.mod_eq_of_lt (by have := fdist_next_eq hij; omega)]

lemma next_iter_next_val_right {i j : Fin m} (hij : i.val < j.val) {s : ℕ}
    (hs : s ≤ fdist (next j) i) :
    ((next^[s]) (next j)).val ≤ i.val ∨ j.val + 1 ≤ ((next^[s]) (next j)).val := by
  rw [next_iter_val]
  have hd := fdist_next_next_eq hij
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
  · rw [next_val_of_lt hlt]
    rcases lt_or_ge (j.val + 1 + s) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]; right; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : j.val + 1 + s - m < m)]
      left; omega
  · rw [next_val_of_eq heq, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    left; omega

end CyclicEmb

/-! ## Extending a longest cycle

If a connected set `H` outside a cycle attaches to the cycle in a way that creates a
"short-circuit", we can splice a path through `H` into the cycle and obtain a strictly
longer cycle.
-/

namespace CyclicEmb

variable {G : SimpleGraph α} {m : ℕ}

/-- If the cycle touches `H` at `c i` and at `c (next i)`, it extends. -/
lemma exists_longer_of_attach_h (E : CyclicEmb G m)
    {H : Finset α} (hHC : Disjoint H E.verts)
    {i : Fin m} {a z : α} {p : G.Walk a z} (hp : p.IsPath)
    (hpU : ∀ w ∈ p.support, w ∈ H)
    (hia : G.Adj (E.c i) a) (hzi : G.Adj z (E.c (next i))) :
    ∃ m', m < m' ∧ HasCycle G m' := by
  have hm : 3 ≤ m := E.hm
  have hCH : ∀ w ∈ E.verts, w ∉ H := fun w hw hH => Finset.disjoint_left.mp hHC hH hw
  have hciH : E.c i ∉ H := fun h => hCH _ (E.c_mem_verts i) h
  have hcniH : E.c (next i) ∉ H := fun h => hCH _ (E.c_mem_verts _) h
  have hq : (p.append (Walk.cons hzi Walk.nil)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, ?_, ?_⟩
    · show Walk.nil.IsPath
      exact Walk.IsPath.nil
    rw [Walk.support_cons, Walk.support_nil, List.tail_cons, List.disjoint_left]
    intro z hz hz'
    rw [List.mem_singleton] at hz'
    exact hcniH (hz' ▸ (hpU _ hz))
  have hciq : E.c i ∉ (p.append (Walk.cons hzi Walk.nil)).support := by
    rw [Walk.support_append]
    intro h
    rcases List.mem_append.mp h with h1 | h2
    · exact hciH (hpU _ h1)
    · rw [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact next_ne hm i (E.inj h2.symm)
  let p1 : G.Walk (E.c i) (E.c (next i)) := Walk.cons hia (p.append (Walk.cons hzi Walk.nil))
  have hp1 : p1.IsPath := hq.cons hciq (h := hia)
  have hq_end : iterNext (next i) (m - 1) = i := by
    rw [iterNext_eq_iterate,
      show next i = next^[1] i from (iterate_one i).symm,
      ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 1 ≤ m), next_iter_self]
  let p2 : G.Walk (E.c (next i)) (E.c i) :=
    (E.arcWalk (next i) (m - 1)).copy rfl (congrArg E.c hq_end)
  have hp2 : p2.IsPath := by
    dsimp only [p2]
    rw [Walk.isPath_copy]
    exact E.arcWalk_isPath _ (by omega)
  have hp2len : p2.length = m - 1 := by
    dsimp only [p2]
    rw [Walk.length_copy, arcWalk_length]
  have hd : p1.support.tail.Disjoint p2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ H ∨ z = E.c (next i) := by
      have h1 : p1.support.tail = p.support ++ [E.c (next i)] := by
        simp [p1, Walk.support_append, Walk.support_cons, Walk.support_nil]
      rw [h1] at hz1
      rcases List.mem_append.mp hz1 with h | h
      · exact Or.inl (hpU _ h)
      · exact Or.inr (by simpa using h)
    have hz2' : z ∈ E.verts := by
      apply E.arcWalk_support_subset_verts
      have hsub : p2.support.tail ⊆ (E.arcWalk (next i) (m - 1)).support := by
        dsimp only [p2]
        rw [Walk.support_copy]
        exact List.tail_subset _
      exact hsub hz2
    rcases hz1' with h | h
    · exact (Finset.disjoint_left.mp hHC h) hz2'
    · subst h
      have hnd : (E.c (next i) :: p2.support.tail).Nodup := by
        rw [Walk.cons_tail_support]
        exact hp2.support_nodup
      exact (List.nodup_cons.mp hnd).1 hz2
  have hW : (p1.append p2).IsCycle := by
    refine hp1.isCycle_append hp2 hd (Or.inr ?_)
    rw [hp2len]
    omega
  refine ⟨(p1.append p2).length, ?_, hasCycle_of_isCycle hW⟩
  have hp1len : p1.length = p.length + 2 := by
    simp [p1, Walk.length_append]
  rw [Walk.length_append]
  omega

/-- If `c i` and `c j` (`i ≠ j`) both attach to `H` and `c (next i)` is adjacent to
`c (next j)`, the cycle extends. -/
private lemma exists_longer_of_attach_ne_core (E : CyclicEmb G m)
    {H : Finset α} (hHC : Disjoint H E.verts)
    {i j : Fin m} (hij : i.val < j.val) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    (hpU : ∀ w ∈ p.support, w ∈ H)
    (hia : G.Adj (E.c i) a) (hjb : G.Adj (E.c j) b)
    (hij_edge : G.Adj (E.c (next i)) (E.c (next j))) :
    ∃ m', m < m' ∧ HasCycle G m' := by
  have hm : 3 ≤ m := E.hm
  have hCH : ∀ w ∈ E.verts, w ∉ H := fun w hw hH => Finset.disjoint_left.mp hHC hH hw
  have hciH : E.c i ∉ H := fun h => hCH _ (E.c_mem_verts i) h
  have hcjH : E.c j ∉ H := fun h => hCH _ (E.c_mem_verts j) h
  let d1 := fdist (next i) j
  let d2 := fdist (next j) i
  have hd1 : d1 < m := fdist_lt ..
  have hd2 : d2 < m := fdist_lt ..
  have hsum : d1 + d2 = m - 2 := fdist_next_add_fdist hij
  have hAend : iterNext (next i) d1 = j := by
    rw [iterNext_eq_iterate]
    exact next_iter_fdist ..
  have hBend : iterNext (next j) d2 = i := by
    rw [iterNext_eq_iterate]
    exact next_iter_fdist ..
  let arcA : G.Walk (E.c (next i)) (E.c j) :=
    (E.arcWalk (next i) d1).copy rfl (congrArg E.c hAend)
  let arcB : G.Walk (E.c (next j)) (E.c i) :=
    (E.arcWalk (next j) d2).copy rfl (congrArg E.c hBend)
  have hAp : arcA.IsPath := by
    dsimp only [arcA]
    rw [Walk.isPath_copy]
    exact E.arcWalk_isPath _ hd1
  have hAlen : arcA.length = d1 := by
    dsimp only [arcA]
    rw [Walk.length_copy, arcWalk_length]
  have hBlen : arcB.length = d2 := by
    dsimp only [arcB]
    rw [Walk.length_copy, arcWalk_length]
  have hBp : arcB.IsPath := by
    dsimp only [arcB]
    rw [Walk.isPath_copy]
    exact E.arcWalk_isPath _ hd2
  have hAmem : ∀ z ∈ arcA.support, ∃ s ≤ d1, E.c (iterNext (next i) s) = z := by
    intro z hz
    dsimp only [arcA] at hz
    rw [Walk.support_copy] at hz
    exact mem_arcWalk_support_iff.mp hz
  have hBmem : ∀ z ∈ arcB.support, ∃ s ≤ d2, E.c (iterNext (next j) s) = z := by
    intro z hz
    dsimp only [arcB] at hz
    rw [Walk.support_copy] at hz
    exact mem_arcWalk_support_iff.mp hz
  have hAverts : ∀ z ∈ arcA.support, z ∈ E.verts := fun z hz => by
    obtain ⟨s, -, rfl⟩ := hAmem z hz
    exact E.c_mem_verts _
  have hBverts : ∀ z ∈ arcB.support, z ∈ E.verts := fun z hz => by
    obtain ⟨s, -, rfl⟩ := hBmem z hz
    exact E.c_mem_verts _
  have hmem_revA : ∀ {z : α}, z ∈ arcA.reverse.support → z ∈ arcA.support := by
    intro z hz
    rw [Walk.support_reverse] at hz
    exact List.mem_reverse.mp hz
  have hq : (p.append (Walk.cons hjb.symm arcA.reverse)).IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_append]
    have htail : (Walk.cons hjb.symm arcA.reverse).support.tail = arcA.reverse.support := by
      rw [Walk.support_cons]
      rfl
    rw [htail, List.nodup_append']
    refine ⟨hp.support_nodup, hAp.reverse.support_nodup, ?_⟩
    intro z hz1 hz2
    exact (Finset.disjoint_left.mp hHC (hpU _ hz1)) (hAverts _ (hmem_revA hz2))
  have hciq : E.c i ∉ (p.append (Walk.cons hjb.symm arcA.reverse)).support := by
    rw [Walk.support_append]
    intro h
    rcases List.mem_append.mp h with h1 | h2
    · exact hciH (hpU _ h1)
    · have h2' : E.c i ∈ arcA.support := hmem_revA (by
        rwa [Walk.support_cons, List.tail_cons] at h2)
      obtain ⟨s, hs, heq⟩ := hAmem _ h2'
      rw [iterNext_eq_iterate] at heq
      have hidx : (next^[s]) (next i) = i := E.inj heq
      have hv1 := next_iter_next_val_left hij hs
      rw [hidx] at hv1
      omega
  let p1 : G.Walk (E.c i) (E.c (next i)) := Walk.cons hia (p.append (Walk.cons hjb.symm arcA.reverse))
  have hp1 : p1.IsPath := hq.cons hciq (h := hia)
  have hciB : E.c (next i) ∉ arcB.support := by
    intro hz
    obtain ⟨s, hs, heq⟩ := hBmem _ hz
    rw [iterNext_eq_iterate] at heq
    have hidx : (next^[s]) (next j) = next i := E.inj heq
    have hv2 := next_iter_next_val_right hij hs
    rw [hidx] at hv2
    have hv1 : (next i).val = i.val + 1 := next_val_of_lt (by omega)
    omega
  let p2 : G.Walk (E.c (next i)) (E.c i) := Walk.cons hij_edge arcB
  have hp2 : p2.IsPath := hBp.cons hciB (h := hij_edge)
  have hd : p1.support.tail.Disjoint p2.support.tail := by
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ H ∨ z ∈ arcA.support := by
      have h1 : p1.support.tail = p.support ++ arcA.reverse.support := by
        simp [p1, Walk.support_append, Walk.support_cons]
      rw [h1] at hz1
      rcases List.mem_append.mp hz1 with h | h
      · exact Or.inl (hpU _ h)
      · exact Or.inr (hmem_revA h)
    rcases hz1' with h | h
    · exact (Finset.disjoint_left.mp hHC h) (hBverts _ hz2)
    · obtain ⟨s, hs, heq⟩ := hAmem _ h
      obtain ⟨s', hs', heq'⟩ := hBmem _ hz2
      rw [iterNext_eq_iterate] at heq heq'
      have hidx : (next^[s]) (next i) = (next^[s']) (next j) := E.inj (heq.trans heq'.symm)
      have hv1 := next_iter_next_val_left hij hs
      have hv2 := next_iter_next_val_right hij hs'
      have hval : ((next^[s]) (next i)).val = ((next^[s']) (next j)).val := congrArg Fin.val hidx
      have hb := fdist_next_eq hij
      omega
  have hp1len : p1.length = p.length + d1 + 2 := by
    simp [p1, Walk.length_append, hAlen]
    omega
  have hp2len : p2.length = 1 + d2 := by
    dsimp only [p2]
    rw [Walk.length_cons, hBlen]
    omega
  have hW : (p1.append p2).IsCycle := by
    refine hp1.isCycle_append hp2 hd (Or.inl ?_)
    omega
  refine ⟨(p1.append p2).length, ?_, hasCycle_of_isCycle hW⟩
  rw [Walk.length_append, hp1len, hp2len]
  omega

/-- If `c i` and `c j` (`i ≠ j`) both attach to `H` and `c (next i)` is adjacent to
`c (next j)`, the cycle extends. -/
lemma exists_longer_of_attach_ne (E : CyclicEmb G m)
    {H : Finset α} (hHC : Disjoint H E.verts)
    {i j : Fin m} (hij : i ≠ j) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    (hpU : ∀ w ∈ p.support, w ∈ H)
    (hia : G.Adj (E.c i) a) (hjb : G.Adj (E.c j) b)
    (hij_edge : G.Adj (E.c (next i)) (E.c (next j))) :
    ∃ m', m < m' ∧ HasCycle G m' := by
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact exists_longer_of_attach_ne_core E hHC h hp hpU hia hjb hij_edge
  · have hpU' : ∀ w ∈ p.reverse.support, w ∈ H := by
      intro w hw
      rw [Walk.support_reverse] at hw
      exact hpU w (List.mem_reverse.mp hw)
    exact exists_longer_of_attach_ne_core E hHC h hp.reverse hpU' hjb hia hij_edge.symm

end CyclicEmb

lemma HasCycle.le_card {G : SimpleGraph α} {m : ℕ} (h : HasCycle G m) :
    m ≤ Fintype.card α := by
  obtain ⟨E⟩ := h
  simpa using Fintype.card_le_of_injective E.c E.inj

/-- Existence of a cycle with maximal length. -/
lemma exists_maximal_hasCycle {G : SimpleGraph α} (h : ∃ m, HasCycle G m) :
    ∃ m, HasCycle G m ∧ ∀ m', HasCycle G m' → m' ≤ m := by
  let S : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter (HasCycle G)
  have hS : S.Nonempty := by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hm.le_card; omega), hm⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun m' hm' => ?_⟩
  exact Finset.le_max' S m'
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hm'.le_card; omega), hm'⟩)

/-! ## A longest cycle spans

If a cycle of maximum length does not span, a component of the complement attaches
to it and yields an independent set larger than `κ`, contradicting `α ≤ κ`.
-/

lemma spanning_of_maximal {G : SimpleGraph α} (hconn : G.Connected)
    (hακ : G.indepNum ≤ ProofGen.Conjecture199.vertexConnectivity G)
    {m : ℕ} (E : CyclicEmb G m) (hmax : ∀ m', HasCycle G m' → m' ≤ m) :
    m = Fintype.card α := by
  haveI : NeZero m := ⟨by have := E.hm; omega⟩
  by_contra hne
  have hmcard : m ≤ Fintype.card α := by
    have := Fintype.card_le_of_injective E.c E.inj
    simpa using this
  have hmlt : m < Fintype.card α := lt_of_le_of_ne hmcard hne
  -- the non-cycle vertices
  let U : Finset α := Finset.univ \ E.verts
  have hUcard : U.card = Fintype.card α - m := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, E.card_verts]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huU⟩ := hUne
  have huC : u ∉ E.verts := (Finset.mem_sdiff.mp huU).2
  -- the component `H` of `G - C` containing `u`, as reachability inside `U`
  let ReachIn : α → Prop := fun x => ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∈ U
  let H : Finset α := Finset.univ.filter ReachIn
  have hHmem : ∀ {x : α}, x ∈ H ↔ ReachIn x := by
    intro x
    simp [H]
  have huH : u ∈ H := by
    refine hHmem.mpr ⟨Walk.nil, ?_⟩
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact huU
  have hHU : ∀ x ∈ H, x ∈ U := by
    intro x hx
    obtain ⟨q, hq⟩ := hHmem.mp hx
    exact hq x q.end_mem_support
  have hHC : Disjoint H E.verts := by
    rw [Finset.disjoint_left]
    intro z hzH hzC
    exact (Finset.mem_sdiff.mp (hHU z hzH)).2 hzC
  have hCH : ∀ z ∈ E.verts, z ∉ H := fun z hz hzH => Finset.disjoint_left.mp hHC hzH hz
  -- `H` is connected: walks inside `H` between any two of its vertices
  have hHwalk : ∀ x ∈ H, ∀ y ∈ H, ∃ q : G.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z ∈ H := by
    intro x hx y hy
    obtain ⟨qx, hqx⟩ := hHmem.mp hx
    obtain ⟨qy, hqy⟩ := hHmem.mp hy
    have hq : ∀ z ∈ (qx.reverse.append qy).support, z ∈ H := by
      intro z hz
      rw [Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz' | hz'
      · rw [Walk.support_reverse] at hz'
        have hz'' : z ∈ qx.support := List.mem_reverse.mp hz'
        exact hHmem.mpr ⟨qx.takeUntil z hz'', fun w hw =>
          hqx w (Walk.support_takeUntil_subset_support qx hz'' hw)⟩
      · have hz'' : z ∈ qy.support := List.mem_of_mem_tail hz'
        exact hHmem.mpr ⟨qy.takeUntil z hz'', fun w hw =>
          hqy w (Walk.support_takeUntil_subset_support qy hz'' hw)⟩
    exact ⟨_, (qx.reverse.append qy).toPath.property,
      fun z hz => hq z (Walk.support_toPath_subset_support _ hz)⟩
  -- `H` is a connected component: adjacent vertices in `U` stay in `H`
  have hHmax : ∀ x ∈ H, ∀ y ∈ U, G.Adj x y → y ∈ H := by
    intro x hx y hy hxy
    obtain ⟨q, hq⟩ := hHmem.mp hx
    refine hHmem.mpr ⟨q.concat hxy, ?_⟩
    intro z hz
    rw [Walk.support_concat] at hz
    rcases List.mem_append.mp hz with h | h
    · exact hq z h
    · rw [List.mem_singleton] at h
      subst h
      exact hy
  have hHedge : ∀ x ∈ H, ∀ y, G.Adj x y → y ∉ H → y ∉ U := by
    intro x hx y hxy hyH hyU
    exact hyH (hHmax x hx y hyU hxy)
  -- attachment positions on the cycle
  let A : Finset (Fin m) := Finset.univ.filter (fun i => ∃ z ∈ H, G.Adj (E.c i) z)
  have hAmem : ∀ {i : Fin m}, i ∈ A ↔ ∃ z ∈ H, G.Adj (E.c i) z := by
    intro i
    simp [A]
  have hAne : A.Nonempty := by
    have hnotH : E.c (0 : Fin m) ∉ H := hCH _ (E.c_mem_verts 0)
    obtain ⟨x, hxH, y, hyH, hyw, hxy⟩ :=
      exists_adj_of_mem_of_notMem (w := (hconn u (E.c 0)).some) huH hnotH
    have hyU : y ∉ U := hHedge x hxH y hxy hyH
    have hyv : y ∈ E.verts := by
      by_contra hyv
      exact hyU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyv⟩)
    obtain ⟨i, hi⟩ := E.mem_verts.mp hyv
    exact ⟨i, hAmem.mpr ⟨x, hxH, hi ▸ hxy.symm⟩⟩
  -- no two cyclically consecutive attachment points
  have hconsec : ∀ i : Fin m, i ∈ A → next i ∈ A → False := by
    intro i hi hi1
    obtain ⟨a, haH, hia⟩ := hAmem.mp hi
    obtain ⟨b, hbH, hib⟩ := hAmem.mp hi1
    obtain ⟨q, hqp, hq⟩ := hHwalk a haH b hbH
    obtain ⟨m', hlt, hcyc⟩ := E.exists_longer_of_attach_h hHC hqp hq hia hib.symm
    have := hmax m' hcyc
    omega
  have hA_ne_univ : A ≠ Finset.univ := by
    intro h
    exact hconsec 0 (by rw [h]; exact Finset.mem_univ _) (by rw [h]; exact Finset.mem_univ _)
  -- the vertex `u` is not adjacent to any successor of an attachment point
  have hsucc_u : ∀ i ∈ A, ¬G.Adj u (E.c (next i)) := by
    intro i hi hui
    obtain ⟨a, haH, hia⟩ := hAmem.mp hi
    obtain ⟨q, hqp, hq⟩ := hHwalk a haH u huH
    obtain ⟨m', hlt, hcyc⟩ := E.exists_longer_of_attach_h hHC hqp hq hia hui
    have := hmax m' hcyc
    omega
  -- successors of distinct attachment points are non-adjacent
  have hsucc_succ : ∀ i j, i ∈ A → j ∈ A → i ≠ j →
      ¬G.Adj (E.c (next i)) (E.c (next j)) := by
    intro i j hi hj hij hadj
    obtain ⟨a, haH, hia⟩ := hAmem.mp hi
    obtain ⟨b, hbH, hjb⟩ := hAmem.mp hj
    obtain ⟨q, hqp, hq⟩ := hHwalk a haH b hbH
    obtain ⟨m', hlt, hcyc⟩ := E.exists_longer_of_attach_ne hHC hij hqp hq hia hjb hadj
    have := hmax m' hcyc
    omega
  -- hence `A` gives a separator of size `A.card`
  have hAle : ProofGen.Conjecture199.vertexConnectivity G ≤ A.card := by
    have hsep : ¬(G.induce ((A.image (fun i => E.c i) : Finset α) : Set α)ᶜ).Connected := by
      intro hc
      obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ A := by
        by_contra h
        push Not at h
        exact hA_ne_univ (Finset.eq_univ_of_forall h)
      have hu_notin : u ∉ A.image (fun i => E.c i) := by
        rw [Finset.mem_image]
        rintro ⟨i, -, hi⟩
        exact huC (hi ▸ E.c_mem_verts i)
      have hci_notin : E.c i0 ∉ A.image (fun i => E.c i) := by
        rw [Finset.mem_image]
        rintro ⟨i, hiA, hi⟩
        exact hi0 (E.inj hi ▸ hiA)
      have hu_mem : u ∈ ((A.image (fun i => E.c i) : Finset α) : Set α)ᶜ := by
        rw [Set.mem_compl_iff, Finset.mem_coe]
        exact hu_notin
      have hci_mem : E.c i0 ∈ ((A.image (fun i => E.c i) : Finset α) : Set α)ᶜ := by
        rw [Set.mem_compl_iff, Finset.mem_coe]
        exact hci_notin
      obtain ⟨p⟩ := hc.preconnected ⟨u, hu_mem⟩ ⟨E.c i0, hci_mem⟩
      let w : G.Walk u (E.c i0) := p.map ⟨Subtype.val, fun {x y} h => (SimpleGraph.induce_adj).mp h⟩
      have hwsupp : ∀ z ∈ w.support, z ∉ A.image (fun i => E.c i) := by
        intro z hz
        have hw : w.support = p.support.map Subtype.val := Walk.support_map ..
        rw [hw] at hz
        obtain ⟨⟨z', hz'⟩, -, rfl⟩ := List.mem_map.mp hz
        exact hz'
      have hci0H : E.c i0 ∉ H := hCH _ (E.c_mem_verts i0)
      obtain ⟨x, hxH, y, hyH, hyw, hxy⟩ :=
        exists_adj_of_mem_of_notMem w (S := (H : Set α)) huH hci0H
      have hyU : y ∉ U := hHedge x hxH y hxy hyH
      have hyv : y ∈ E.verts := by
        by_contra hyv
        exact hyU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyv⟩)
      obtain ⟨i, hi⟩ := E.mem_verts.mp hyv
      have hiA : i ∈ A := hAmem.mpr ⟨x, hxH, hi ▸ hxy.symm⟩
      exact hwsupp y hyw (Finset.mem_image.mpr ⟨i, hiA, hi⟩)
    have hle := vertexConnectivity_le_card_of_separator hconn (S := A.image (fun i => E.c i)) hsep
    rwa [Finset.card_image_of_injective _ E.inj] at hle
  -- the independent set of successors plus `u`
  let S : Finset α := A.image (fun i => E.c (next i)) ∪ {u}
  have hScard : S.card = A.card + 1 := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun i j h => next_injective (E.inj h)),
        Finset.card_singleton]
    · rw [Finset.disjoint_left]
      intro z hz hzu
      rw [Finset.mem_singleton] at hzu
      subst hzu
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
      exact huC (hi ▸ E.c_mem_verts _)
  have hSindep : G.IsIndepSet (S : Set α) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
      Set.mem_union, Set.mem_image, Set.mem_singleton_iff] at hx hy
    rcases hx with ⟨i, hiA, rfl⟩ | rfl <;> rcases hy with ⟨j, hjA, rfl⟩ | rfl
    · by_cases hij : i = j
      · subst hij
        exact absurd rfl hxy
      · exact hsucc_succ i j hiA hjA hij
    · exact fun hadj => hsucc_u i hiA hadj.symm
    · exact hsucc_u j hjA
    · exact absurd rfl hxy
  have hSle : S.card ≤ G.indepNum := hSindep.card_le_indepNum
  omega

/-! ## Finishing: a spanning cyclic embedding is a Hamiltonian cycle -/

lemma surjective_of_injective_card {β : Type*} [Fintype β] {f : α → β}
    (hf : Function.Injective f) (hcard : Fintype.card α = Fintype.card β) :
    Function.Surjective f := by
  intro y
  have h1 : (Finset.univ.image f).card = Fintype.card β := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcard]
  have h2 : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h1, Finset.card_univ])
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (h2.symm ▸ Finset.mem_univ y)
  exact ⟨i, hi⟩

lemma isHamiltonian_of_spanning {G : SimpleGraph α} {m : ℕ} (E : CyclicEmb G m)
    (hm : m = Fintype.card α) : G.IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card α := by rw [← hm]; exact E.hm
  have hsurj : Function.Surjective E.c :=
    surjective_of_injective_card E.inj (by rw [Fintype.card_fin, hm])
  let e : Fin m ≃ α := Equiv.ofBijective E.c ⟨E.inj, hsurj⟩
  have he : ∀ i, e i = E.c i := fun i => Equiv.ofBijective_apply ..
  let nEquiv : Fin m ≃ Fin m :=
    Equiv.ofBijective next ⟨next_injective,
      surjective_of_injective_card next_injective (by simp)⟩
  have hnE : ∀ i, nEquiv i = next i := fun i => Equiv.ofBijective_apply ..
  let σ : Equiv.Perm α := e.symm.trans (nEquiv.trans e)
  have hσ : ∀ i, σ (E.c i) = E.c (next i) := by
    intro i
    have h1 : e.symm (E.c i) = i := by
      rw [← he i]
      exact e.symm_apply_apply i
    have h2 : e (nEquiv (e.symm (E.c i))) = E.c (next i) := by
      rw [h1, hnE, he]
    exact h2
  have hadj : ∀ v, G.Adj v (σ v) := by
    intro v
    obtain ⟨i, rfl⟩ := hsurj v
    rw [hσ i]
    exact E.adj i
  have hσiter : ∀ (i : Fin m) (t : ℕ), (σ^[t]) (E.c i) = E.c (next^[t] i) := by
    intro i t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hσ, Function.iterate_succ_apply']
  have hσcyc : σ.IsCycleOn ↑(Finset.univ : Finset α) := by
    rw [Finset.coe_univ]
    refine ⟨Set.bijOn_univ.mpr σ.bijective, ?_⟩
    intro x _ y _
    obtain ⟨i, rfl⟩ := hsurj x
    obtain ⟨j, rfl⟩ := hsurj y
    refine ⟨(fdist i j : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, hσiter, next_iter_fdist]
  have hcont : cycleGraph (Finset.univ.card) ⊑ G :=
    cycleGraph_isContained_of_isCycleOn hσcyc hadj
  rw [Finset.card_univ] at hcont
  exact isHamiltonian_iff_cycleGraph_isContained hcard |>.mpr hcont

/-! ## The Chvátal–Erdős theorem -/

theorem hamCycle_of_alpha_le_kappa (G : SimpleGraph α) (hcard : 3 ≤ Fintype.card α)
    (hconn : G.Connected)
    (hακ : G.indepNum ≤ ProofGen.Conjecture199.vertexConnectivity G) : G.IsHamiltonian := by
  by_cases h1 : G.indepNum = 1
  · have htop : G = ⊤ := by
      apply le_antisymm le_top
      intro a b hab
      rw [SimpleGraph.top_adj] at hab
      by_contra hnab
      have hind : G.IsIndepSet ({a, b} : Finset α) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hnab
        · exact fun h => hnab h.symm
        · exact absurd rfl hxy
      have := hind.card_le_indepNum
      rw [show ({a, b} : Finset α).card = 2 from by
        rw [Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton]] at this
      omega
    rw [htop, ← completeGraph_eq_top]
    exact isHamiltonian_top hcard
  · have h2 : 2 ≤ G.indepNum := by
      have hpos : 1 ≤ G.indepNum := by
        obtain ⟨x⟩ := hconn.nonempty
        have hind : G.IsIndepSet ({x} : Finset α) := by
          rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hab
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          subst ha
          subst hb
          exact absurd rfl hab
        have := hind.card_le_indepNum
        simpa using this
      omega
    have hκ2 : 2 ≤ ProofGen.Conjecture199.vertexConnectivity G := le_trans h2 hακ
    obtain ⟨v, C, hC⟩ := exists_isCycle_of_two_le_vertexConnectivity hconn hκ2
    obtain ⟨m, ⟨E⟩, hmax⟩ := exists_maximal_hasCycle ⟨C.length, hasCycle_of_isCycle hC⟩
    exact isHamiltonian_of_spanning E (spanning_of_maximal hconn hακ E hmax)

/-! ## The universal-vertex join

`universalJoin G` is `G` on `Option α` with `none` adjacent to everything. It turns a
Hamiltonian path of `G` into a Hamiltonian cycle, so the cycle form of Chvátal–Erdős
implies the path form.
-/

/-- `G` with a universal vertex `none` adjoined. -/
def universalJoin (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a)
    · exact id
    · exact G.loopless.irrefl a⟩

@[simp] lemma universalJoin_adj_none_some (G : SimpleGraph α) (x : α) :
    (universalJoin G).Adj none (some x) := trivial

@[simp] lemma universalJoin_adj_some_none (G : SimpleGraph α) (x : α) :
    (universalJoin G).Adj (some x) none := trivial

@[simp] lemma universalJoin_adj_some_some {G : SimpleGraph α} {a b : α} :
    (universalJoin G).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

lemma universalJoin_connected {G : SimpleGraph α} (h : G.Connected) :
    (universalJoin G).Connected := by
  refine { preconnected := fun x y => ?_, nonempty := ⟨none⟩ }
  cases x <;> cases y
  · exact Reachable.rfl
  · exact Adj.reachable (universalJoin_adj_none_some G _)
  · exact Adj.reachable (universalJoin_adj_some_none G _)
  · exact (h _ _).map ⟨some, fun h' => h'⟩

lemma one_le_indepNum {G : SimpleGraph α} (h : Nonempty α) : 1 ≤ G.indepNum := by
  obtain ⟨x⟩ := h
  have hind : G.IsIndepSet ({x} : Finset α) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst ha
    subst hb
    exact absurd rfl hab
  have := hind.card_le_indepNum
  simpa using this

lemma universalJoin_indepNum {G : SimpleGraph α} (hα : Nonempty α) :
    (universalJoin G).indepNum = G.indepNum := by
  haveI : Inhabited α := Classical.inhabited_of_nonempty hα
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := universalJoin G)
    have hsind : (universalJoin G).IsIndepSet (s : Set (Option α)) := hs.isIndepSet
    have hscard : s.card = (universalJoin G).indepNum := hs.card_eq
    rw [← hscard]
    by_cases hnone : none ∈ s
    · have hsub : s ⊆ {none} := by
        intro x hx
        rcases x with _ | a
        · simp
        · exfalso
          exact hsind hnone hx (by simp) trivial
      have h1 : s.card ≤ 1 := by
        have := Finset.card_le_card hsub
        simpa using this
      have := one_le_indepNum (G := G) hα
      omega
    · let f : Option α → α := fun o => o.getD default
      have hmap : ∀ x ∈ s, x = some (f x) := by
        intro x hx
        rcases x with _ | a
        · exact absurd hx hnone
        · simp [f]
      let t : Finset α := s.image f
      have htcard : t.card = s.card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy hxy
        rw [hmap x hx, hmap y hy]
        simpa [f] using hxy
      have htind : G.IsIndepSet (t : Set α) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hxy : x ≠ y := by
          rw [hmap x hx, hmap y hy]
          exact fun h => hab (Option.some.inj h)
        have h1 := hsind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
        rwa [hmap x hx, hmap y hy, universalJoin_adj_some_some] at h1
      have := htind.card_le_indepNum
      omega
  · obtain ⟨t, ht⟩ := exists_isNIndepSet_indepNum (G := G)
    have htind : G.IsIndepSet (t : Set α) := ht.isIndepSet
    have htcard : t.card = G.indepNum := ht.card_eq
    have hst : (universalJoin G).IsIndepSet ((t.image some : Finset (Option α)) : Set (Option α)) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [universalJoin_adj_some_some]
      exact htind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (by simpa using hxy)
    have hle := hst.card_le_indepNum
    rw [Finset.card_image_of_injective _ (Option.some_injective α), htcard] at hle
    exact hle

noncomputable section

/-- `unSome` is the inverse of `some` (arbitrary on `none`). -/
def unSome [Nonempty α] (o : Option α) : α := Option.rec (Classical.arbitrary α) id o

@[simp] lemma unSome_some [Nonempty α] (a : α) : unSome (some a) = a := rfl

lemma some_unSome [Nonempty α] {o : Option α} (h : o ≠ none) : some (unSome o) = o := by
  rcases o with _ | b
  · exact absurd rfl h
  · rfl

lemma mem_insert_none_map_some_iff {S : Finset α} {x : Option α} :
    x ∈ insert none (S.image some) ↔ x = none ∨ ∃ a ∈ S, x = some a := by
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨a, ha, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, h.symm⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩

lemma not_mem_insert_none_map_some_iff {S : Finset α} {x : Option α} :
    x ∉ insert none (S.image some) ↔ ∃ a, x = some a ∧ a ∉ S := by
  rw [mem_insert_none_map_some_iff]
  constructor
  · intro h
    rcases x with _ | a
    · exact absurd rfl (h ∘ Or.inl)
    refine ⟨a, rfl, fun ha => h (Or.inr ⟨a, ha, rfl⟩)⟩
  · rintro ⟨a, rfl, ha⟩ (h | ⟨b, hb, h⟩)
    · cases h
    · have hab : a = b := Option.some.inj h
      rw [hab] at ha
      exact ha hb

lemma map_unSome_erase [Nonempty α] (T : Finset (Option α)) :
    ((T.erase none).image unSome).image some = T.erase none := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp hx
    obtain ⟨o, ho, hao⟩ := Finset.mem_image.mp ha
    rw [← hxa, ← hao, some_unSome (Finset.mem_erase.mp ho).1]
    exact ho
  · intro hx
    have hx' : x ≠ none := (Finset.mem_erase.mp hx).1
    exact Finset.mem_image.mpr ⟨unSome x, Finset.mem_image_of_mem _ hx, some_unSome hx'⟩

/-- The adjacency relation is preserved backwards by `unSome` on the complement. -/
lemma compl_adj_iff [Nonempty α] (S : Finset α)
    (x y : ↥(((insert none (S.image some) : Finset (Option α)) : Set (Option α))ᶜ)) :
    G.Adj (unSome x.val) (unSome y.val) ↔ (universalJoin G).Adj x.val y.val := by
  obtain ⟨a, ha, -⟩ := not_mem_insert_none_map_some_iff.mp (by simpa using x.property)
  obtain ⟨b, hb, -⟩ := not_mem_insert_none_map_some_iff.mp (by simpa using y.property)
  have hx' : x.val = some a := ha
  have hy' : y.val = some b := hb
  simp only [hx', hy', unSome_some, universalJoin_adj_some_some]

/-- The complement of a separator containing `none` maps back to the complement in `G`. -/
def complInsertNoneIso [Nonempty α] (G : SimpleGraph α) (S : Finset α) :
    (universalJoin G).induce
        (((insert none (S.image some) : Finset (Option α)) :
          Set (Option α))ᶜ) ≃g
      G.induce (S : Set α)ᶜ where
  toFun x := ⟨unSome x.val, by
    obtain ⟨a, ha, hS⟩ := not_mem_insert_none_map_some_iff.mp (by simpa using x.property)
    have hxa : unSome x.val = a := by
      simp only [ha, unSome_some]
    rw [hxa]
    exact hS⟩
  invFun y := ⟨some y.val, by
    simp only [Set.mem_compl_iff, Finset.mem_coe, mem_insert_none_map_some_iff, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨a, ha, h⟩
    exact y.property (Option.some.inj h ▸ ha)⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨a, ha, -⟩ := not_mem_insert_none_map_some_iff.mp (by simpa using x.property)
    simp only [show x.val = some a from ha, unSome_some]
  right_inv y := by
    apply Subtype.ext
    simp
  map_rel_iff' := by
    intro x y
    exact compl_adj_iff (G := G) S x y

lemma connected_induce_compl_insert_none_iff [Nonempty α] (G : SimpleGraph α) (S : Finset α) :
    ((universalJoin G).induce
      (((insert none (S.image some) : Finset (Option α)) :
        Set (Option α))ᶜ)).Connected ↔
      (G.induce (S : Set α)ᶜ).Connected :=
  (complInsertNoneIso G S).connected_iff

lemma vertexConnectivity_eq_sInf {G : SimpleGraph α} (hconn : G.Connected) :
    ProofGen.Conjecture199.vertexConnectivity G =
      sInf {k : ℕ | ∃ S : Finset α, S.card = k ∧
        (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} := by
  unfold ProofGen.Conjecture199.vertexConnectivity
  rw [ite_eq_left hconn]

lemma vertexConnectivity_universalJoin {G : SimpleGraph α} (hconn : G.Connected) :
    ProofGen.Conjecture199.vertexConnectivity (universalJoin G) =
      ProofGen.Conjecture199.vertexConnectivity G + 1 := by
  have hconn' : (universalJoin G).Connected := universalJoin_connected hconn
  haveI : Nonempty α := hconn.nonempty
  have hne : {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)}.Nonempty := by
    obtain ⟨x⟩ := hconn.nonempty
    exact ⟨_, Finset.univ.erase x, rfl,
      Or.inr (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])⟩
  have hne' : {k : ℕ | ∃ S : Finset (Option α), S.card = k ∧
      (¬ ((universalJoin G).induce (S : Set (Option α))ᶜ).Connected ∨
        S.card = Fintype.card (Option α) - 1)}.Nonempty := by
    refine ⟨_, Finset.univ.erase none, rfl, Or.inr ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ none), Finset.card_univ]
  rw [vertexConnectivity_eq_sInf hconn, vertexConnectivity_eq_sInf hconn']
  apply le_antisymm
  · obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
    have h₁ : sInf {k : ℕ | ∃ S : Finset (Option α), S.card = k ∧
        (¬ ((universalJoin G).induce (S : Set (Option α))ᶜ).Connected ∨
          S.card = Fintype.card (Option α) - 1)} ≤
        (insert none (S.image some)).card := by
      rw [← vertexConnectivity_eq_sInf hconn']
      rcases hS with hS | hS
      · refine vertexConnectivity_le_card_of_separator hconn' ?_
        rw [connected_induce_compl_insert_none_iff]
        exact hS
      · refine vertexConnectivity_le_card_of_card_eq hconn' ?_
        have hcard' : (insert none (S.image some)).card = S.card + 1 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective α)]
        rw [hcard', hS, Fintype.card_option]
        have := Fintype.card_pos_iff.mpr hconn.nonempty
        omega
    rwa [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective α), hScard] at h₁
  · obtain ⟨T, hTcard, hT⟩ := Nat.sInf_mem hne'
    have hTpos : 0 < T.card := by
      rcases Nat.eq_zero_or_pos T.card with h0 | h0
      · exfalso
        rcases hT with hT | hT
        · apply hT
          have hT0 : T = ∅ := Finset.card_eq_zero.mp h0
          subst hT0
          have hiso : (universalJoin G).induce (Set.univ : Set (Option α)) ≃g (universalJoin G) :=
            ⟨Equiv.Set.univ _, by intro a b; rfl⟩
          have h3 : ((universalJoin G).induce (Set.univ : Set (Option α))).Connected :=
            hiso.connected_iff.mpr hconn'
          convert h3 using 2 <;> simp
        · have hc1 : Fintype.card (Option α) ≤ 1 := by omega
          rw [Fintype.card_option] at hc1
          have := Fintype.card_pos_iff.mpr hconn.nonempty
          omega
      · exact h0
    have h₁ : ProofGen.Conjecture199.vertexConnectivity G ≤ T.card - 1 := by
      rcases hT with hT | hT
      · have hnone : none ∈ T := by
          by_contra h
          apply hT
          have hnoneC : none ∈ (T : Set (Option α))ᶜ := by simpa using h
          let mid : ↥(T : Set (Option α))ᶜ := ⟨none, hnoneC⟩
          refine { preconnected := fun x y => ?_, nonempty := ⟨mid⟩ }
          rcases x with ⟨x, hx⟩
          rcases y with ⟨y, hy⟩
          rcases x with _ | a
          · rcases y with _ | b
            · exact Reachable.refl _
            · exact Adj.reachable ((SimpleGraph.induce_adj).mpr trivial)
          · rcases y with _ | b
            · exact Adj.reachable ((SimpleGraph.induce_adj).mpr trivial)
            · refine (Adj.reachable (show ((universalJoin G).induce (T : Set (Option α))ᶜ).Adj
                ⟨some a, hx⟩ mid from (SimpleGraph.induce_adj).mpr
                  (universalJoin_adj_some_none G a))).trans
                (Adj.reachable (show ((universalJoin G).induce (T : Set (Option α))ᶜ).Adj
                  mid ⟨some b, hy⟩ from (SimpleGraph.induce_adj).mpr
                    (universalJoin_adj_none_some G b)))
        have hTset : insert none (((T.erase none).image unSome).image some) = T := by
          rw [map_unSome_erase, Finset.insert_erase hnone]
        have hdis : ¬ (G.induce (((T.erase none).image unSome : Finset α) : Set α)ᶜ).Connected := by
          intro hc
          apply hT
          rw [← hTset]
          exact (connected_induce_compl_insert_none_iff G _).mpr hc
        have hinj : ∀ x ∈ T.erase none, ∀ y ∈ T.erase none, unSome x = unSome y → x = y := by
          intro x hx y hy hxy
          rw [← some_unSome (Finset.mem_erase.mp hx).1, ← some_unSome (Finset.mem_erase.mp hy).1,
            hxy]
        have hcardS : ((T.erase none).image unSome).card = T.card - 1 := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hnone]
        have := vertexConnectivity_le_card_of_separator hconn hdis
        rw [hcardS] at this
        omega
      · have := vertexConnectivity_le_card_sub_one G
        rw [Fintype.card_option] at hT
        omega
    rw [vertexConnectivity_eq_sInf hconn] at h₁
    omega


end

noncomputable section

/-! ## Bridge: from a Hamiltonian cycle of the join to a Hamiltonian path

The cycle form of Chvátal–Erdős applied to `universalJoin G` (where `κ` grows by one and
`α` stays the same) yields a Hamiltonian path of `G`: rotate the Hamiltonian cycle so
that the universal vertex `none` is last, delete it, and project the remaining walk,
which never revisits `none`, back to `G` along the isomorphism
`(universalJoin G) - none ≃ G`. -/

/-- Deleting the universal vertex `none` from `universalJoin G` gives back `G`. -/
def induceComplNoneIso [Nonempty α] (G : SimpleGraph α) :
    (universalJoin G).induce ({none} : Set (Option α))ᶜ ≃g G where
  toFun x := unSome x.val
  invFun a := ⟨some a, by simp⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.val ≠ none := by
      intro h
      exact x.property (by simp [h])
    exact some_unSome hx
  right_inv a := by
    simp
  map_rel_iff' := by
    intro x y
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases x with _ | a
    · exact (hx (by simp)).elim
    rcases y with _ | b
    · exact (hy (by simp)).elim
    · exact Iff.rfl

/-- **Chvátal–Erdős, Hamiltonian-path form**: a connected finite graph with
`α(G) ≤ κ(G) + 1` has a Hamiltonian path. -/
theorem hamPath_of_alpha_le_kappa_add_one (G : SimpleGraph α) (hconn : G.Connected)
    (hακ : G.indepNum ≤ ProofGen.Conjecture199.vertexConnectivity G + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hconn.nonempty
  rcases Nat.lt_or_ge 1 (Fintype.card α) with h1 | h1
  · have hcard2 : 2 ≤ Fintype.card α := h1
    have hα : Nonempty α := hconn.nonempty
    haveI : Nonempty α := hα
    have hcard3 : 3 ≤ Fintype.card (Option α) := by
      rw [Fintype.card_option]
      omega
    have hconn' : (universalJoin G).Connected := universalJoin_connected hconn
    have hακ' : (universalJoin G).indepNum ≤
        ProofGen.Conjecture199.vertexConnectivity (universalJoin G) := by
      rw [universalJoin_indepNum hα, vertexConnectivity_universalJoin hconn]
      exact hακ
    have hHam : (universalJoin G).IsHamiltonian :=
      hamCycle_of_alpha_le_kappa (universalJoin G) hcard3 hconn' hακ'
    haveI : Nontrivial (Option α) := ⟨none, some (Classical.arbitrary α), by simp⟩
    obtain ⟨c, hc⟩ := hHam.exists_isHamiltonianCycle none
    have hc_len : c.length = Fintype.card α + 1 := by
      rw [hc.length_eq, Fintype.card_option]
    have hdrop : c.dropLast.IsHamiltonian := hc.isHamiltonian_dropLast
    have hdrop_nil : ¬ c.dropLast.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_dropLast]
      omega
    have hsupp : none :: (c.dropLast).tail.support = c.dropLast.support :=
      Walk.cons_support_tail hdrop_nil
    have hne_tail : ∀ v ∈ (c.dropLast).tail.support, v ≠ none := by
      intro v hv hvnone
      have hnd := hdrop.isPath.support_nodup
      rw [← hsupp, List.nodup_cons] at hnd
      exact hnd.1 (hvnone ▸ hv)
    let q : (universalJoin G).Walk (c.dropLast).snd c.penultimate := (c.dropLast).tail
    have hq_ne : ∀ v ∈ q.support, v ≠ none := hne_tail
    let s : Set (Option α) := {none}ᶜ
    have hqs : ∀ v ∈ q.support, v ∈ s := by
      intro v hv
      simpa [s, Set.mem_compl_iff] using hq_ne v hv
    let q' : ((universalJoin G).induce s).Walk ⟨(c.dropLast).snd, hqs _ q.start_mem_support⟩
        ⟨c.penultimate, hqs _ q.end_mem_support⟩ := q.induce s hqs
    let e : (universalJoin G).induce s ≃g G := induceComplNoneIso G
    refine ⟨e ⟨(c.dropLast).snd, hqs _ q.start_mem_support⟩,
      e ⟨c.penultimate, hqs _ q.end_mem_support⟩, q'.map e.toHom, ?_⟩
    have hpath : (q'.map e.toHom).IsPath := by
      rw [Walk.isPath_map_iff_of_injective e.toEquiv.injective]
      exact Walk.isPath_induce.mpr (hdrop.isPath.drop 1)
    have hlen : (q'.map e.toHom).length = Fintype.card α - 1 := by
      rw [Walk.length_map]
      have hq'_len : q'.length = q.length := Walk.length_induce hqs
      have hq_len : q.length = (c.dropLast).length - 1 := Walk.length_tail _
      rw [hq'_len, hq_len, Walk.length_dropLast, hc_len]
      omega
    exact Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hpath, hlen⟩
  · have hcard1 : Fintype.card α ≤ 1 := h1
    haveI : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard1
    haveI : Nonempty α := hconn.nonempty
    exact ⟨Classical.arbitrary α, Classical.arbitrary α, Walk.nil,
      Walk.IsHamiltonian.of_subsingleton⟩

/-- **WOWII Conjecture 199 from the Chvátal–Erdős bound**: if `α(G) ≤ κ(G) + 1`, then
Conjecture 199 holds for `G`. -/
theorem conjecture199_of_alpha_le_kappa_add_one (G : SimpleGraph α)
    (hακ : G.indepNum ≤ ProofGen.Conjecture199.vertexConnectivity G + 1) :
    ProofGen.Conjecture199.Conjecture199Statement G := by
  intro hconn _
  exact hamPath_of_alpha_le_kappa_add_one G hconn hακ

end

end ProofGen.Conjecture199
