module

public import XXZ.ColorGap

/-!
# Ordinary, excitation and reflected quadratic forms for marked Pauli words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

structure Atom where
  sign : ℤ
  keys : Stroke Cell

inductive Flavor
  | direct
  | gap
  | mirror
  deriving DecidableEq

structure Style where
  flavor : Flavor
  charged : Bool

def shift (f : Cell → Cell) (x : Atom) : Atom :=
  ⟨x.sign,x.keys.map (Prod.map f id)⟩

def signY (x : Atom) := (-1:ℤ)^((x.keys.map Prod.snd).count Dye.y)
def quarter (x : Atom) : Atom :=
  ⟨x.sign * signY x,x.keys.map (Prod.map id Prism.shade)⟩

def fits (p : Style) (x : Atom) :=
  (x.keys.map Prod.fst).Nodup ∧ Dots.charge (x.keys.map Prod.snd) = p.charged ∧
    (p.flavor = .mirror → ∀ t ∈ x.keys, 0 ≤ t.1.1) ∧
    (p.charged = false → signY x * signY (quarter x) = 1)

def matrix (w : World) (x : Atom) :=
  (x.sign:ℂ) • (twist x.keys.length • run w x.keys)

def parity (x : Atom) : Bool := x.keys.length % 2 == 1
def convert (x y : Atom) : ℤ :=
  if parity x = parity y then (if parity x then -1 else 1) else 0

def pairVal (w : World) (A B : Op (Site w.L)) := (ev w.ψ (Aᴴ*B)).re

def regular (w : World) (x y : Atom) := pairVal w (matrix w x) (matrix w y)

def reflected (w : World) (x y : Atom) :=
  (convert x y:ℝ)*regular w x (shift wall y)

def Q (p : Style) (w : World) (x y : Atom) :=
  match p.flavor with
  | .direct => regular w x y
  | .gap => pulse w (matrix w x) (matrix w y)
  | .mirror => reflected w x y

variable {p : Style} {x y : Atom}

theorem regular_sym (w : World) (x y) : regular w x y = regular w y x := by
  have h := congrArg Complex.re (ev_adjoint w.ψ ((matrix w x)ᴴ * matrix w y))
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Complex.conj_re] at h
  exact h.symm

theorem regular_pos (w : World) (l) : 0 ≤ bil l l (regular w) := by
  have h := expand w.ψ l (fun x => (matrix w x)ᴴ) (matrix w)
  rw [← lin_adj,ev_square,Complex.ofReal_re] at h
  exact h ▸ mass_nonneg _

theorem shift_shift (f g x) : shift f (shift g x) = shift (f ∘ g) x := by
  simp [shift,Function.comp_def,Prod.map_def]

theorem shift_twice {f : Cell → Cell} (h : Function.Involutive f) (x : Atom) :
    shift f (shift f x) = x := by
  rw [shift_shift,show f ∘ f = id from funext h]
  simp [shift,Prod.map_def]

theorem parity_shift (f x) : parity (shift f x) = parity x := by simp [parity,shift]

theorem matrix_twins (h : ∀ t ∈ x.keys, 0 ≤ t.1.1) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (matrix w x) (matrix w (shift wall x)) := by
  filter_upwards [twin_run x.keys h] with w hw
  have he := (hw.smul (twist x.keys.length)).smul (x.sign:ℂ)
  rw [map_intCast,smul_smul (conj _),twist_conj] at he
  simp only [matrix,shift,List.length_map]
  exact he

theorem matrix_adjoint (h : (x.keys.map Prod.fst).Nodup) :
    ∀ᶠ w in large, (matrix w x)ᴴ = if parity x then -matrix w x else matrix w x := by
  filter_upwards [run_real x.keys h] with w hw
  rw [matrix,conjTranspose_smul,conjTranspose_smul,Complex.star_def,
    map_intCast,hw]
  rcases Nat.even_or_odd x.keys.length with h|h
  · simp [twist,Nat.even_iff.mp h,parity]
  · simp [twist,Nat.odd_iff.mp h,parity]

end XY.Square.Dots.SpinForm
