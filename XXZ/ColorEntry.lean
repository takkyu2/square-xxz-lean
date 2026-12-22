module

public import XXZ.ColorBook

/-!
# Transforming the longitudinal part of a selected stationary row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {a : Product} {r : ℤ} {p : ℕ → Cell}

def zLine (B : Handbook) (i : ℕ) (e : Equation) :=
  let k := B.label i
  let l := e.terms.map Contact.edge
  let b := Nat.blt i B.size && (tile e.center == zColumn k) && (l == zEdges k) &&
    focus (tile e.center) l
  (Page.mk b (B.list i)).times e.scale

theorem zLine_ok {B : Handbook} (h : CheckedRows D B zNumber) (i e) :
    Valid D (zLine B i e) (fun w _ => source e w) := by
  intro he
  simp only [zLine,Page.times,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at he
  filter_upwards [h _ he.1.1.1] with w hw d
  rw [zLine,Page.times,prod_sum,hw,zNumber,source,ite_eq_left he.2,he.1.1.2,he.1.2]

def zGroup (B : Handbook) (f : Index) : List Equation → ℕ → Page
  | [],_ => none
  | e::l,i =>
    let v := zGroup B f l (Nat.succ i)
    bif Nat.blt (f i) B.size then join (zLine B (f i) e) v else v

def zFee (B : Handbook) (f : Index) : List Equation → ℕ → ℕ
  | [],_ => 0
  | e::l,i =>
    let k := zFee B f l (Nat.succ i)
    bif Nat.blt (f i) B.size then k else Nat.add (price e) k

theorem zGroup_ok {B : Handbook} (h : CheckedRows D B zNumber) (f l i)
    (ha : (zGroup B f l i).ok) :
    ∀ᶠ w in large, ∀ d, |correction l w - suma (zGroup B f l i).items (mon D w d)| ≤
      zFee B f l i := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun w d => by simp [zGroup,none,zFee,correction,suma]
  | cons e l ih =>
    rw [zGroup,cond_eq_ite] at ha
    rw [zGroup,zFee,cond_eq_ite,cond_eq_ite]
    split at ha
    · rename_i hb
      simp only [ite_eq_left hb]
      obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp ha
      filter_upwards [zLine_ok h (f i) e hc,ih _ hd] with w hw hv d
      rw [join,plus_sum,hw,correction,total_cons,add_sub_add_left_eq_sub]
      exact hv d
    rename_i hb
    simp only [ite_eq_right hb,Nat.add_eq,Nat.cast_add]
    filter_upwards [ih _ ha] with w hw d
    rw [correction,total_cons,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add (source_abs w e) (hw d))

end XY.Square.Dots.Prism
