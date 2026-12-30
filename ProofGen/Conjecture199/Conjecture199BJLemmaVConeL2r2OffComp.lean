import ProofGen.Conjecture199.Conjecture199BJLemmaVConeL2r2OffClassify
import ProofGen.Conjecture199.Conjecture199BJCompArcCompUW

/-!
# WOWII Conjecture 199 — Zero-`hsingle`, ALL `r ≥ 3`, `L = 2r + 2`: Off-Cycle Component Classification (Module #218)

Combines **Module #215** (`cone_L2r2_seg0_off_vertex_dichotomy`) and
**Module #216** (`walk_off_same_U_nbr`, `walk_off_same_W_nbr`) to lift the
vertex-level dichotomy to **entire connected components of `G - (C ∪ H)`** with
**ZERO `hsingle` assumption**, ALL `r ≥ 3`, `L = 2r + 2`:

1. **`cone_L2r2_seg0_walk_type1`**:
   If `y1` is connected to `y2` by a walk avoiding `C ∪ H` and `y1` is adjacent
   to `cyc (cPred a1)` (or `cyc (cSucc aj)`), then `y2` is adjacent to **BOTH**
   `cyc (cPred a1)` AND `cyc (cSucc aj)` and to **NO** vertex in `B ∩ C`!
2. **`cone_L2r2_seg0_walk_type2`**:
   If `y1` is connected to `y2` by a walk avoiding `C ∪ H` and `y1` is adjacent
   to a length-1 vertex `cyc t` (`t ∈ B ∩ C`), then `y2` is adjacent to that
   **exact same** `cyc t`, and to **neither** `cyc (cPred a1)` nor `cyc (cSucc aj)`!
3. **`cone_L2r2_seg0_off_walk_same_type`**:
   Every off-cycle walk keeps both endpoints in the **exact same** Type I / Type II
   class (and, in Type II, attached to the **exact same** `t ∈ B ∩ C`).

Zero `sorry`, zero custom axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

@[expose] public section

namespace ProofGen.Conjecture199.BJLemmaVConeL2r2OffComp

open SimpleGraph ProofGen.Conjecture199
open ProofGen.Conjecture199.BJLemma1
open ProofGen.Conjecture199.BJArc
open ProofGen.Conjecture199.BJArcLemma2
open ProofGen.Conjecture199.BJCompStruct
open ProofGen.Conjecture199.BJCompRegime
open ProofGen.Conjecture199.BJCompSegments
open ProofGen.Conjecture199.BJCompGlobal
open ProofGen.Conjecture199.BJCompArcIndep
open ProofGen.Conjecture199.BJCompArcCompUW
open ProofGen.Conjecture199.BJLemmaVConeL2r2OffClassify
open ProofGen.Conjecture199.BJS0S8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_USucc_of_mem_image {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : Fin L}
    (hx : x ∈ (AttSet G cyc H).image (@cSucc L)) :
    cyc x ∈ USucc G cyc H := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact mem_USucc.mpr ⟨a, mem_AttSet.mp ha, rfl⟩

private lemma mem_WPred_of_mem_image {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V} {x : Fin L}
    (hx : x ∈ (AttSet G cyc H).image (@cPred L)) :
    cyc x ∈ WPred G cyc H := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact mem_WPred.mpr ⟨a, mem_AttSet.mp ha, rfl⟩

/-- **Type I closure along off-cycle walks (Module #218):**
If `y1` is in Type I (adjacent to `cyc w0` and `cyc uj`) and `p` is any walk
from `y1` to `y2` avoiding `C ∪ H`, then `y2` is adjacent to **BOTH**
`cyc w0` and `cyc uj`, and to **NO** length-1 vertex `cyc t` (`t ∈ B ∩ C`). -/
theorem cone_L2r2_seg0_walk_type1 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a1 aj : Fin L}
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    (hy1w : G.Adj y1 (cyc (cPred a1))) (hy1u : G.Adj y1 (cyc (cSucc aj))) :
    G.Adj y2 (cyc (cPred a1)) ∧ G.Adj y2 (cyc (cSucc aj)) ∧
    ∀ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      ¬ G.Adj y2 (cyc t) := by
  have hy2 := hoff y2 (Walk.end_mem_support p)
  have hw0W : cyc (cPred a1) ∈ WPred G cyc H := mem_WPred_of_mem_image (Finset.mem_sdiff.mp hw0).1
  have hujU : cyc (cSucc aj) ∈ USucc G cyc H := mem_USucc_of_mem_image (Finset.mem_sdiff.mp huj).1
  obtain ⟨u2, ⟨hu2U, hy2u⟩, _⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  obtain ⟨w2, ⟨hw2W, hy2w⟩, _⟩ :=
    off_cycle_has_unique_W_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  have heu : cyc (cSucc aj) = u2 :=
    walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff hujU hu2U hy1u hy2u
  have hew : cyc (cPred a1) = w2 :=
    walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff hw0W hw2W hy1w hy2w
  have h2w : G.Adj y2 (cyc (cPred a1)) := hew.symm ▸ hy2w
  have h2u : G.Adj y2 (cyc (cSucc aj)) := heu.symm ▸ hy2u
  refine ⟨h2w, h2u, fun t ht h2t => ?_⟩
  have htU : cyc t ∈ USucc G cyc H := mem_USucc_of_mem_image (Finset.mem_inter.mp ht).1
  have he := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff hujU htU hy1u h2t
  have hteq : t = cSucc aj := hmax.1.2.1 he.symm
  exact (Finset.mem_sdiff.mp huj).2 (hteq ▸ (Finset.mem_inter.mp ht).2)

/-- **Type II closure along off-cycle walks (Module #218):**
If `y1` is in Type II (adjacent to a length-1 vertex `cyc t`, `t ∈ B ∩ C`) and
`p` is any walk from `y1` to `y2` avoiding `C ∪ H`, then `y2` is adjacent to
that **exact same** `cyc t`, and to **neither** `cyc w0` nor `cyc uj`. -/
theorem cone_L2r2_seg0_walk_type2 {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    {a1 aj t : Fin L}
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (ht : t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L))
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H)
    (hy1t : G.Adj y1 (cyc t)) :
    G.Adj y2 (cyc t) ∧ ¬ G.Adj y2 (cyc (cPred a1)) ∧ ¬ G.Adj y2 (cyc (cSucc aj)) := by
  have hy2 := hoff y2 (Walk.end_mem_support p)
  have htU : cyc t ∈ USucc G cyc H := mem_USucc_of_mem_image (Finset.mem_inter.mp ht).1
  have htW : cyc t ∈ WPred G cyc H := mem_WPred_of_mem_image (Finset.mem_inter.mp ht).2
  obtain ⟨u2, ⟨hu2U, hy2u⟩, _⟩ :=
    off_cycle_has_unique_U_nbr hmax hconn hdisj hHno hHne halpha hy2.1 hy2.2
  have heu : cyc t = u2 :=
    walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff htU hu2U hy1t hy2u
  refine ⟨heu.symm ▸ hy2u, fun h2w => ?_, fun h2u => ?_⟩
  · have hw0W : cyc (cPred a1) ∈ WPred G cyc H := mem_WPred_of_mem_image (Finset.mem_sdiff.mp hw0).1
    have he := walk_off_same_W_nbr hmax hconn hdisj hHno hHne halpha p hoff htW hw0W hy1t h2w
    have hteq : t = cPred a1 := hmax.1.2.1 he
    exact (Finset.mem_sdiff.mp hw0).2 (hteq ▸ (Finset.mem_inter.mp ht).1)
  · have hujU : cyc (cSucc aj) ∈ USucc G cyc H := mem_USucc_of_mem_image (Finset.mem_sdiff.mp huj).1
    have he := walk_off_same_U_nbr hmax hconn hdisj hHno hHne halpha p hoff htU hujU hy1t h2u
    have hteq : t = cSucc aj := hmax.1.2.1 he
    exact (Finset.mem_sdiff.mp huj).2 (hteq ▸ (Finset.mem_inter.mp ht).2)

/-- **Zero-`hsingle`, ALL `r ≥ 3`, ALL `L = 2r + 2`:**
Every connected component of `G - (C ∪ H)` is uniformly either **Type I**
(every vertex hits both `cyc w0` and `cyc uj` and no `t ∈ B ∩ C`) or **Type II**
(every vertex hits a single shared `t ∈ B ∩ C` and neither `cyc w0` nor `cyc uj`)
(Module #218). -/
theorem cone_L2r2_seg0_off_walk_same_type {G : SimpleGraph V} {L : ℕ}
    {cyc : Fin L → V} {H : Finset V}
    (hmax : IsLongestCycle G L cyc)
    (hconn : (G.induce (H : Set V)).Connected)
    (hdisj : ∀ x ∈ H, ∀ i : Fin L, x ≠ cyc i)
    (hHno : ∀ x ∈ H, ∀ y : V, y ∉ H → G.Adj x y → ∃ i : Fin L, cyc i = y)
    (hHne : H.Nonempty)
    (hr3 : 3 ≤ (AttSet G cyc H).card)
    (halpha : AlphaLe G ((AttSet G cyc H).card + 1))
    (hshort : ∀ x y : Fin L, IsNextAtt G cyc H x y → fdist x y ≤ 3)
    (hL2r2 : L = 2 * (AttSet G cyc H).card + 2)
    {i0 a1 aj bj : Fin L}
    (huniv : ∀ i : Fin L, i ≠ i0 → G.Adj (cyc i0) (cyc i))
    (hi0A : i0 ∈ AttSet G cyc H)
    (ha1_att : AttIdx G cyc H a1)
    (haj_att : AttIdx G cyc H aj) (hbj_att : AttIdx G cyc H bj)
    (haj_ne : aj ≠ i0) (hbj_ne : bj ≠ i0)
    (hpos_a1 : pos i0 a1 = 3)
    (hf3 : fdist aj bj = 3)
    (hord : pos i0 aj < pos i0 bj)
    (hpos_u0 : 1 < pos i0 aj)
    (hu0 : cSucc i0 ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (huj : cSucc aj ∈ (AttSet G cyc H).image (@cSucc L) \ (AttSet G cyc H).image (@cPred L))
    (hu_ne : cSucc i0 ≠ cSucc aj)
    (hw0 : cPred a1 ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hwj : cPred bj ∈ (AttSet G cyc H).image (@cPred L) \ (AttSet G cyc H).image (@cSucc L))
    (hw_ne : cPred a1 ≠ cPred bj)
    {y1 y2 : V} (p : G.Walk y1 y2)
    (hoff : ∀ z ∈ p.support, ¬ Cmem cyc z ∧ z ∉ H) :
    (G.Adj y1 (cyc (cPred a1)) ∧ G.Adj y1 (cyc (cSucc aj)) ∧
     G.Adj y2 (cyc (cPred a1)) ∧ G.Adj y2 (cyc (cSucc aj)) ∧
     ∀ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
       ¬ G.Adj y2 (cyc t)) ∨
    (∃ t ∈ (AttSet G cyc H).image (@cSucc L) ∩ (AttSet G cyc H).image (@cPred L),
      G.Adj y1 (cyc t) ∧ G.Adj y2 (cyc t) ∧
      ¬ G.Adj y2 (cyc (cPred a1)) ∧ ¬ G.Adj y2 (cyc (cSucc aj))) := by
  have hy1 := hoff y1 (Walk.start_mem_support p)
  rcases cone_L2r2_seg0_off_vertex_dichotomy hmax hconn hdisj hHno hHne hr3 halpha hshort hL2r2
    huniv hi0A ha1_att haj_att hbj_att haj_ne hbj_ne hpos_a1 hf3 hord hpos_u0
    hu0 huj hu_ne hw0 hwj hw_ne hy1.1 hy1.2 with ⟨h1w, h1u⟩ | ⟨t, ht, h1t⟩
  · have h2 := cone_L2r2_seg0_walk_type1 hmax hconn hdisj hHno hHne halpha huj hw0 p hoff h1w h1u
    exact Or.inl ⟨h1w, h1u, h2⟩
  · have h2 := cone_L2r2_seg0_walk_type2 hmax hconn hdisj hHno hHne halpha huj hw0 ht p hoff h1t
    exact Or.inr ⟨t, ht, h1t, h2⟩

end ProofGen.Conjecture199.BJLemmaVConeL2r2OffComp
