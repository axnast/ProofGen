import ProofGen.Conjecture199.Conjecture199BJCompLemma12Prime

/-!
# WOWII Conjecture 199 — Lemma 12 / 12' Discharged Non-Identifications (Module #176)

Eliminates the `hxl` and `hy_ne` hypotheses from Module #81
(`BJCompLemma12Pack.lemma12_packaged`), and symmetrically eliminates `hyl` and
`hy_ne` from Module #82 (`BJCompLemma12Prime.lemma12'_packaged`)!

1. **`hy_ne : y ≠ cPred a`**:
   If `y = cPred a`, then `cyc y ∈ WPred G cyc H` (since `a ∈ AttSet`),
   directly contradicting `hyW : cyc y ∉ WPred G cyc H`!
2. **`l ≠ x`** (for `l` produced by `exists_adj_succ_y_w1`, which satisfies
   `AttIdx G cyc H l`):
   If `l = x`, then `x ∈ AttSet` with `x ≠ a` (since `3 < pos a x`), so
   `Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x))` directly contradicts
   `no_arc_USucc_distinct`!

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJCompLemma12Disch

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompLemma6
open ProofGen.Conjecture199.BJCompLemma12Core
open ProofGen.Conjecture199.BJCompLemma12Pack
open ProofGen.Conjecture199.BJCompLemma12Prime
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bigalke–Jung Lemma 12, discharged form (Module #176):**
Eliminates both `hy_ne` and `hxl` from `lemma12_packaged` (#81). -/
theorem lemma12_disch {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b x y : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cSucc a)) (cyc x))
    (Bx' : Arc G cyc H (cyc (cSucc a)) (cyc (cSucc x)))
    (B'' : Arc G cyc H (cyc (cPred b)) (cyc y))
    (hx_pos : 3 < pos a x) (hy_pos : 3 < pos a y)
    (hyU_succ : cyc (cSucc y) ∉ USucc G cyc H)
    (hyU : cyc y ∉ USucc G cyc H) (hyW : cyc y ∉ WPred G cyc H)
    (hxy : x ≠ y) (hx_ne : x ≠ cPred a) :
    False := by
  classical
  have hy_ne : y ≠ cPred a := fun he =>
    hyW (he ▸ mem_WPred.mpr ⟨a, hnext.att_a, rfl⟩)
  obtain ⟨l, hl_att, hl_pos1, hl_pos2, hadj⟩ :=
    exists_adj_succ_y_w1 hmax hconn hdisj hnext halpha hfdist3 hy_pos B''
      hyU_succ hyU hyW
  have hlx : l ≠ x := by
    intro he
    have hx_att : AttIdx G cyc H x := he ▸ hl_att
    have hax : a ≠ x := by
      intro h; rw [h, pos_self] at hx_pos; omega
    exact no_arc_USucc_distinct hmax hconn hdisj hax hnext.att_a hx_att Bx'
  exact false_of_two_u1_arcs_later_segment hmax hconn hdisj hnext hfdist3
    hl_att Bx Bx' B'' hadj hx_pos hy_pos hl_pos1 hl_pos2
    hlx.symm hxy hy_ne hx_ne

/-- **Bigalke–Jung Lemma 12', discharged form (Module #176):**
Eliminates `hy_ne` from `lemma12'_packaged` (#82) via `hzU`. -/
theorem lemma12'_disch_hy {G : SimpleGraph V} {L : ℕ} {cyc : Fin L → V}
    {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    {a b y z : Fin L}
    (hnext : IsNextAtt G cyc H a b)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hfdist3 : fdist a b = 3)
    (Bx : Arc G cyc H (cyc (cPred b)) (cyc y))
    (Bx' : Arc G cyc H (cyc (cPred b)) (cyc (cPred y)))
    (B'' : Arc G cyc H (cyc (cSucc a)) (cyc z))
    (hy_pos : 3 < fdist y b) (hz_pos : 3 < fdist z b)
    (hzW_succ : cyc (cPred z) ∉ WPred G cyc H)
    (hzW : cyc z ∉ WPred G cyc H) (hzU : cyc z ∉ USucc G cyc H)
    (hyz : y ≠ z) (hy_ne : y ≠ cSucc b)
    (hyl : ∀ l : Fin L, G.Adj (cyc (cPred z)) (cyc (cPred l)) → l ≠ y) :
    False := by
  have hz_ne : z ≠ cSucc b := fun he =>
    hzU (he ▸ mem_USucc.mpr ⟨b, hnext.att_b, rfl⟩)
  exact lemma12'_packaged hmax hconn hdisj hnext halpha hfdist3 Bx Bx' B''
    hy_pos hz_pos hzW_succ hzW hzU hyz hz_ne hy_ne hyl

end ProofGen.Conjecture199.BJCompLemma12Disch
