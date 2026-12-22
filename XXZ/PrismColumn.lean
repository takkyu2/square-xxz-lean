module

public import XXZ.PrismPlan

/-!
# Sparse propagation of the longitudinal and transverse moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

def advance (s : Plan) (l : Spins.Terms) : Spins.Terms :=
  l.flatMap fun a => (dispatch s a.1).map fun b => (b.1,Int.mul a.2 b.2)

def fits (s : Plan) (l : Spins.Terms) :=
  l.all fun a => holds s.vertices (both a.1)

theorem travel {s : Plan} (hs : valid s) {l : Spins.Terms}
    (hl : fits s l) (p : Cell) :
    ∀ᶠ w in large, ∀ d,
      (2:ℂ) • gen w d (rowOp w (locate p) d l) =
      rowOp w (locate p) d (advance s l) := by
  induction l with
  | nil => simp [advance,rowOp,lin,gen,adOp]
  | cons a l ih =>
    rw [fits,List.all_cons,Bool.and_eq_true] at hl
    filter_upwards [action hs hl.1 p,ih hl.2] with w ha hb d
    have app (a : ℕ × ℤ) (v) :
        rowOp w (locate p) d (a::v) =
        (a.2:ℂ) • elem w (locate p) d a.1 + rowOp w (locate p) d v := rfl
    have he (A B : Op (Site w.L)) :
        gen w d ((a.2:ℂ) • A+B) = (a.2:ℂ) • gen w d A + gen w d B := by
      rw [gen,gen,gen,ad_linear,ad_smul,smul_add,smul_comm (a.2:ℂ)]
    have hsc : rowOp w (locate p) d ((dispatch s a.1).map fun b => (b.1,Int.mul a.2 b.2)) =
        (a.2:ℂ) • rowOp w (locate p) d (dispatch s a.1) := Spins.scaled_lin (w:=w) _ _ _
    rw [app,he,smul_add,smul_comm (2:ℂ) (a.2:ℂ),ha,hb,advance,advance,List.flatMap_cons,row_append,hsc]

def dye (a : Bool) : Dye := bif a then .z else .x

def pointRow (x : ℕ) (a : Bool) : Spins.Terms :=
  [(unitKey 0 (singleBit x (dye a)),1)]

def Column (x : ℕ) (a : Bool) (n : ℕ) (l : Spins.Terms) : Prop :=
  ∀ p : Cell, ∀ᶠ w in large, ∀ d,
    (2:ℂ)^n • wave w d (p+pixel x) (dye a) n =
      Complex.I • rowOp w (locate p) d l

theorem begin_row (hx : x < 1024) (a : Bool) : Column x a 0 (pointRow x a) := by
  intro p
  apply Eventually.of_forall
  intro w d
  have he : offset (dye a) = 0 := by cases a <;> rfl
  change (2:ℂ)^0 • wave w d (locate p x) (dye a) 0 = _
  rw [wave,single_bit w (locate p) _ hx,he]
  simp only [pow_zero,one_smul,rowOp,pointRow,lin,total_cons,total_nil,add_zero,
    elem_value _ _ _ _ (single_basis hx (dye a)),Int.cast_one]

theorem Column.next {s : Plan} {a : Bool} {l r : Spins.Terms} (ht : Column x a n l)
    (hs : valid s) (hl : fits s l) (hr : Spins.clean (advance s l) = r) :
    Column x a (n+1) r := by
  subst r
  intro p
  filter_upwards [ht p,travel hs hl p] with w hw hb d
  have he (c : ℂ) (A : Op (Site w.L)) : gen w d (c • A) = c • gen w d A := by
    rw [gen,ad_smul,smul_comm]; rfl
  rw [wave,pow_succ',← smul_smul,← he,hw,he,smul_comm (2:ℂ),hb,clean]

end XY.Square.Dots.Prism
