import ProofGen.Conjecture199.Conjecture199BJArcLemma2
import ProofGen.Conjecture199.Conjecture199BJCompLemma4_6

/-!
# WOWII Conjecture 199 — Bigalke–Jung cycle assembly kit (Module #49)

A small dependent-chain library for assembling simple paths from a finite
sequence of walk pieces (cycle segments, arcs, and `H`-paths).  The main
results are `Chain.toWalk_isPath_of_pairTail` and `Chain.false_of_two_chains`,
which turn a pair of disjointly-tailed piece chains into a longer-cycle
contradiction against `IsLongestCycle`.

Zero `sorry`, zero custom axioms.
-/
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
namespace ProofGen.Conjecture199.BJCompCycleKit
open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2

inductive Chain (V : Type*) (G : SimpleGraph V) : V → V → Type _
| nil (a : V) : Chain V G a a
| cons {a b c : V} (w : G.Walk a b) (rest : Chain V G b c) : Chain V G a c

namespace Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def toWalk : {a b : V} → Chain V G a b → G.Walk a b
| _, _, nil _ => Walk.nil
| _, _, cons w rest => w.append (toWalk rest)

def tails : {a b : V} → Chain V G a b → List (List V)
| _, _, nil _ => []
| _, _, cons w rest => w.support.tail :: tails rest

def totalLength : {a b : V} → Chain V G a b → ℕ
| _, _, nil _ => 0
| _, _, cons w rest => w.length + totalLength rest

def AllPath : {a b : V} → Chain V G a b → Prop
| _, _, nil _ => True
| _, _, cons w rest => w.IsPath ∧ AllPath rest

def PairTail : {a b : V} → Chain V G a b → Prop
| _, _, nil _ => True
| _, _, cons w rest =>
    PairTail rest ∧ ∀ t ∈ tails rest, w.support.tail.Disjoint t

lemma support_tail_toWalk {a b : V} (cs : Chain V G a b) :
    (cs.toWalk).support.tail = cs.tails.flatten := by
  induction cs with
  | nil => rfl
  | cons w rest ih =>
      simp [Chain.toWalk, Chain.tails]
      rw [support_tail_append_walk, ih]

lemma toWalk_length {a b : V} (cs : Chain V G a b) :
    cs.toWalk.length = cs.totalLength := by
  induction cs with
  | nil => rfl
  | cons w rest ih =>
      simp [Chain.toWalk, Chain.totalLength, ih]

def Good : {a b : V} → Chain V G a b → Prop
| _, _, nil _ => True
| _, _, cons w rest => w.IsPath ∧ Good rest ∧ w.support.Disjoint (toWalk rest).support.tail

lemma list_disjoint_flatten {α : Type*} {l : List α} {ls : List (List α)}
    (h : ∀ t ∈ ls, l.Disjoint t) : l.Disjoint ls.flatten := by
  rw [List.disjoint_left]
  intro x hx hmem
  rw [List.mem_flatten] at hmem
  obtain ⟨t, ht, hxt⟩ := hmem
  exact (List.disjoint_left.mp (h t ht)) hx hxt

lemma flatten_disjoint_flatten {α : Type*} {ls1 ls2 : List (List α)}
    (h : ∀ a ∈ ls1, ∀ b ∈ ls2, a.Disjoint b) :
    ls1.flatten.Disjoint ls2.flatten := by
  rw [List.disjoint_left]
  intro x hx hy
  rw [List.mem_flatten] at hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hxb⟩ := hy
  exact (h a ha b hb) hxa hxb

lemma toWalk_isPath_of_pairTail {a b : V} (cs : Chain V G a b)
    (hpath : cs.AllPath) (hpair : cs.PairTail)
    (ha : a ∉ cs.tails.flatten) :
    cs.toWalk.IsPath := by
  induction cs with
  | nil => exact Walk.IsPath.nil
  | cons w rest ih =>
      rename_i x y z
      have hw_path : w.IsPath := hpath.1
      have hrest_path : rest.AllPath := hpath.2
      have hrest_pair : rest.PairTail := hpair.1
      have hw_pair : ∀ t ∈ rest.tails, w.support.tail.Disjoint t := hpair.2
      have hb : y ∉ rest.tails.flatten := by
        by_cases hlen : w.length = 0
        · have hyx : x = y := Walk.eq_of_length_eq_zero hlen
          subst hyx
          intro hm
          exact ha (by simp [Chain.tails, hm])
        · have hpos : 0 < w.length := Nat.pos_of_ne_zero hlen
          have hwnil : ¬ w.Nil := Walk.not_nil_iff_lt_length.mpr hpos
          have hy_tail : y ∈ w.support.tail := w.end_mem_tail_support hwnil
          have hdisj : w.support.tail.Disjoint rest.tails.flatten :=
            list_disjoint_flatten hw_pair
          exact fun hm => (List.disjoint_left.mp hdisj) hy_tail hm
      have hrest_walk_path : (toWalk rest).IsPath := ih hrest_path hrest_pair hb
      have hrest_tail : (toWalk rest).support.tail = rest.tails.flatten :=
        support_tail_toWalk rest
      have hdisj : w.support.tail.Disjoint (toWalk rest).support.tail := by
        rw [hrest_tail]
        exact list_disjoint_flatten hw_pair
      have hx_not : x ∉ (toWalk rest).support.tail := by
        rw [hrest_tail]
        intro hm
        exact ha (by simp [Chain.tails, hm])
      exact isPath_append_of_tail_disjoint hw_path hrest_walk_path hx_not hdisj

lemma false_of_two_chains {L : ℕ} {cyc : Fin L → V}
    (hmax : IsLongestCycle G L cyc) {s t : V}
    (P : Chain V G s t) (Q : Chain V G t s)
    (hPpath : P.AllPath) (hQpath : Q.AllPath)
    (hPpair : P.PairTail) (hQpair : Q.PairTail)
    (hsP : s ∉ P.tails.flatten) (htQ : t ∉ Q.tails.flatten)
    (hcross : ∀ u ∈ P.tails, ∀ v ∈ Q.tails, u.Disjoint v)
    (hlP : 1 < P.totalLength) (hlQ : 1 < Q.totalLength)
    (hlen : L < P.totalLength + Q.totalLength) : False := by
  have hp : P.toWalk.IsPath := toWalk_isPath_of_pairTail P hPpath hPpair hsP
  have hq : Q.toWalk.IsPath := toWalk_isPath_of_pairTail Q hQpath hQpair htQ
  have hdisj : P.toWalk.support.tail.Disjoint Q.toWalk.support.tail := by
    rw [support_tail_toWalk P, support_tail_toWalk Q]
    exact flatten_disjoint_flatten hcross
  have hlen' : L < P.toWalk.length + Q.toWalk.length := by
    rw [toWalk_length P, toWalk_length Q]
    exact hlen
  have hlP' : 1 < P.toWalk.length := by rw [toWalk_length P]; exact hlP
  have hlQ' : 1 < Q.toWalk.length := by rw [toWalk_length Q]; exact hlQ
  exact false_of_two_paths' hmax hp hq hdisj hlP' hlQ' hlen'

end Chain
end ProofGen.Conjecture199.BJCompCycleKit
