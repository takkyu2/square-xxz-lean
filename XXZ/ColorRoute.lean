module

public import XXZ.ColorRadius

/-!
# Certifying all anisotropies between a pair of rational nodes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ} {h : ℕ}

def RowOK (B : Edge) (k : ℕ) :=
  ∀ (D : Index), UnitLabel D → ∀ w, 0 ≤ B.account D w k

theorem row {B : Edge} {r : ℕ} (hh : floorBound (B.row k) 1 34559 r)
    (hle : (r:ℤ) ≤ B.scalar k + B.row k 0) : RowOK B k := by
  intro D h w
  exact covered_row h hh hle w

def Sufficient (B : Edge) := ∀ k < 7, RowOK B k

theorem all_seven {B : Edge} (a : RowOK B 0) (b : RowOK B 1) (c : RowOK B 2)
    (d : RowOK B 3) (e : RowOK B 4) (f : RowOK B 5) (g : RowOK B 6) : Sufficient B := by
  intro k hk
  interval_cases k <;> assumption

variable {B : Edge}

theorem edge_lower (hd : UnitLabel D) (hp : F.eval K ≤ pressureTest w)
    (hs : Endpoints B.start F B.i B.j B.left B.left')
    (ht : Endpoints B.stop F B.i B.j B.right B.right')
    (ha : 0 < unit B.i) (hb : 0 < unit B.j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1) (hm : K=x*unit B.i+y*unit B.j) (hk : 0 < K)
    (hc : Sufficient B) :
    0 ≤ x*B.start.value D w K + y*B.stop.value D w K := by
  have hh := positive (B.account D w) hx hy (fun k h => hc k h _ hd w)
  rw [B.separated,degree_six,balance_eq _ _ _ _ _ _ _ he,balance_eq _ _ _ _ _ _ _ he,← hm] at hh
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (hs.lower ha hb hx hy he hm hk hp) hx)
    (mul_le_mul_of_nonneg_left (ht.lower ha hb hx hy he hm hk hp) hy))
  norm_num [bank] at hh
  linarith only [hh]

def Secured (q : Bool) (i j : ℤ) :=
  ∀ {K : ℝ}, unit i ≤ K → K ≤ unit j → mainAxis q (1/2) K →
    Detected (1/2) K (mainWeight q) (1/2000)

theorem settled (hd : UnitLabel D) (hf : Sound F) (hs : Backed D q B.start)
    (ht : Backed D q B.stop) (hl : Endpoints B.start F B.i B.j B.left B.left')
    (hr : Endpoints B.stop F B.i B.j B.right B.right') (hc : Sufficient B)
    (h1 : 1/3 ≤ unit B.i) (h2 : unit B.j ≤ 2) (h3 : unit B.i < unit B.j) :
    Secured q B.i B.j := by
  intro K ha hb hq
  have he := sub_pos.mpr h3
  have hi : 0 < unit B.i := lt_of_lt_of_le (by norm_num) h1
  have hk := hi.trans_le ha
  let x := (unit B.j-K)/(unit B.j-unit B.i)
  let y := (K-unit B.i)/(unit B.j-unit B.i)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hb) he.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ha) he.le
  have hz : x+y=1 := by unfold x y; rw [← add_div,sub_add_sub_cancel,div_self he.ne']
  have hm : K=x*unit B.i+y*unit B.j := by
    unfold x y
    field_simp
    ring
  apply hs.interpolate ht hk (h1.trans ha) (hb.trans h2) hq hx hy hz
  filter_upwards [hf hk] with w hw hw' hw''
  exact edge_lower hd (hw hw' hw'') hl hr hi (hi.trans h3) hx hy hz hm hk hc

theorem Secured.union (h : Secured q i j) (g : Secured q j z) : Secured q i z := by
  intro K hk hl hq
  rcases le_total K (unit j) with h'|h'
  · exact h hk h' hq
  exact g h' hl hq

end Curves

end XY.Square.Dots.Prism
