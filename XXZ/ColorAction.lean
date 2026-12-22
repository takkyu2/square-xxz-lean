module

public import XXZ.ColorPhase

/-!
# Binary columns for the right argument of a reduced quadratic form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

def operate (b : Sector) (w : World) (A : Op (Site w.L)) :=
  if b.style.flavor = .gap then gen w (ratio w) A else A

def adjust (b : Sector) (y : Atom) :=
  if b.style.flavor = .mirror then shift wall y else y

def tag (b : Sector) (x : Atom) := if b.style.flavor = .mirror then parity x else false

def weight (b : Sector) (r : Bool) (y : Atom) : ℤ :=
  if b.style.flavor = .mirror then
    (if r = parity y then (if r then -1 else 1) else 0) else 1

theorem pair_z (w : World) (A B : Op (Site w.L)) (s : ℤ) :
    pairVal w A ((s:ℂ) • B) = (s:ℝ) * pairVal w A B := by
  rw [pairVal,pairVal,Matrix.mul_smul,ev_smul,← Complex.ofReal_intCast,Complex.re_ofReal_mul]

theorem op_coeff (b : Sector) (w : World) (A : Op (Site w.L)) (s : ℂ) :
    operate b w (s • A) = s • operate b w A := by
  unfold operate
  split
  · rw [gen,gen,ad_smul,smul_comm]
  rfl

theorem op_add (b : Sector) (w : World) (A B : Op (Site w.L)) :
    operate b w (A + B) = operate b w A + operate b w B := by
  unfold operate
  split
  · rw [gen,gen,gen,ad_linear,smul_add]
  rfl

theorem pair_add (w : World) (A B C : Op (Site w.L)) :
    pairVal w A (B+C) = pairVal w A B + pairVal w A C := by
  rw [pairVal,pairVal,pairVal,Matrix.mul_add,ev_add,Complex.add_re]

theorem pair_action (b : Sector) (w j x y) :
    (weight b (tag b x) y:ℝ) * pairVal w (normalized w j x)
      (operate b w (normalized w j (adjust b y))) = Q b.style w x y := by
  cases he : b.style.flavor <;>
    simp only [weight,tag,he,reduceCtorEq,ite_true,ite_false,
      Int.cast_one,one_mul,operate,adjust,pair_norm,Q,reflected,convert]
  · exact pulse_norm ..

def coded (b : Sector) (j : ℕ) (r : Bool) (v : Atom × ℤ) : ℕ × ℤ :=
  let a := encode j (adjust b v.1)
  (a.1,Int.mul (Int.mul v.2 (weight b r v.1)) a.2)

def raw (b : Sector) (j : ℕ) (r : Bool) (l : List (Atom × ℤ)) := l.map (coded b j r)

theorem raw_eq (b j) (l : List (Atom × ℤ)) (ha : l.all (fun y => encodable j (adjust b y.1)))
    (x) :
    ∀ᶠ w in large, pairVal w (normalized w j x)
      (operate b w (rowOp w home (ratio w) (raw b j (tag b x) l))) = acted l (Q b.style w x) := by
  induction l with
  | nil =>
    apply Eventually.of_forall
    intro w
    simp [raw,rowOp,lin,operate,gen,adOp,pairVal,acted]
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ha
    filter_upwards [encodes ha.1,ih ha.2] with w hw ht
    let s := a.2 * weight b (tag b x) a.1
    have he : raw b j (tag b x) (a::l) =
        Prism.prod s [encode j (adjust b a.1)] ++ raw b j (tag b x) l := rfl
    have hh : rowOp w home (ratio w) (Prism.prod s [encode j (adjust b a.1)]) =
        (s:ℂ) • rowOp w home (ratio w) [encode j (adjust b a.1)] := scaled_lin (w:=w) _ _ _
    rw [he,row_append,hh,hw,op_add,pair_add,ht,op_coeff,pair_z,acted,acted,total_cons]
    rw [show (s:ℝ) = (a.2:ℝ) * weight b (tag b x) a.1 from Int.cast_mul ..,
      mul_assoc,pair_action]

end XY.Square.Dots.SpinForm
