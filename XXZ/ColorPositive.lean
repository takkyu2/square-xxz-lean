module

public import XXZ.ColorForm

/-!
# Reflection positivity separated by parity and positivity of all three forms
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

def portion (w : World) (b : Bool) (x : Atom) :=
  if parity x = b then matrix w x else 0

def piece (w : World) (b : Bool) (x y : Atom) :=
  (ev w.ψ (portion w b x * portion w b (shift wall y))).re

theorem piece_ok (h : p.flavor = .mirror) (l : List (Atom × ℤ)) (hl : ∀ a ∈ l, fits p a.1) (b) :
    ∀ᶠ w in large, 0 ≤ bil l l (piece w b) := by
  have he : ∀ᶠ w in large, ∀ x ∈ l, Twins (Mirror.line w.hl false 0)
      (portion w b x.1) (portion w b (shift wall x.1)) := by
    apply all_in
    intro a ha
    filter_upwards [matrix_twins ((hl _ ha).2.2.1 h)] with w hw
    rw [portion,portion,parity_shift]
    split
    · exact hw
    exact Twins.zero _
  filter_upwards [he] with w hw
  have hh := (lin_twins (d:=Mirror.line w.hl false 0) l (portion w b)
    (fun a => portion w b (shift wall a)) hw).pos w.pos
  rw [expand] at hh
  exact hh

theorem reflected_eq (h : fits p x) (y) :
    ∀ᶠ w in large, reflected w x y = piece w false x y + piece w true x y := by
  filter_upwards [matrix_adjoint h.1] with w hw
  cases h1 : parity x <;> cases h2 : parity y <;>
    simp [reflected,piece,regular,pairVal,hw,portion,convert,parity_shift,h1,h2,ev_neg]

theorem positive (p : Style) (l : List (Atom × ℤ)) (hl : ∀ a ∈ l, fits p a.1) :
    ∀ᶠ w in large, 0 ≤ bil l l (Q p w) := by
  cases h : p.flavor with
  | direct => simpa only [bil,Q,h] using Eventually.of_forall (f:=large) fun w => regular_pos w l
  | gap => simpa only [bil,Q,h] using Eventually.of_forall (f:=large) fun w => pulse_bil w l (matrix w)
  | mirror =>
    have he : ∀ᶠ w in large, ∀ a ∈ l, ∀ b ∈ l,
        reflected w a.1 b.1 = piece w false a.1 b.1 + piece w true a.1 b.1 :=
      all_in fun a ha => all_in fun b _ => reflected_eq (hl a ha) b.1
    filter_upwards [he,piece_ok h l hl false,piece_ok h l hl true] with w hw hu hv
    have hh := add_nonneg hu hv
    rw [← bil_add] at hh
    refine hh.trans_eq ?_
    exact total_eq fun a ha => total_eq fun b hb =>
      congrArg _ (by simpa only [Q,h] using (hw a ha b hb).symm)

end XY.Square.Dots.SpinForm
