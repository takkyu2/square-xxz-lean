module

public import XXZ.PrismSingle

/-!
# Screening skew terms and reading the remaining tickets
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

variable {D : Index}

def line (τ : Tickets D) (a : ℕ × ℤ) (f : Index) : Spins.Terms → ℕ → Page
  | [],_ => none
  | b::l,n =>
    bif skew (targetPair a.1 b.1) then line τ a f l n else
      join (fare τ a b (f n)) (line τ a f l (Nat.succ n))

theorem line_ok (τ : Tickets D) (a : ℕ × ℤ) (f : Index) (l : Spins.Terms) (n) :
    Valid D (line τ a f l n) (fun w d => Dots.total l (score w d a)) := by
  induction l generalizing n with
  | nil => exact Valid.none _
  | cons b l ih =>
    rw [line,cond_eq_ite]
    split
    · rename_i hh
      intro he
      filter_upwards [ih n he,skip hh] with w hw hz d
      rw [hw,total_cons,hz,zero_add]
    exact (fare_ok τ a b _).join (ih _)

def table (τ : Tickets D) (f g : Index) (r : Spins.Terms) : Spins.Terms → ℕ → Page
  | [],_ => none
  | a::l,n => join (line τ a f r (g n)) (table τ f g r l (Nat.succ n))

theorem table_ok (τ : Tickets D) (f g : Index) (r l : Spins.Terms) (n) :
    Valid D (table τ f g r l n) (fun w d =>
      Dots.total l fun a => Dots.total r (score w d a)) := by
  induction l generalizing n with
  | nil => exact Valid.none _
  | cons a l ih => exact (line_ok τ a f r _).join (ih _)

def cross (w : World) (d : ℝ) (l r : Spins.Terms) :=
  (ev w.ψ ((rowOp w home d l)ᴴ * rowOp w home d r)).re

theorem cross_eq (w d l r) :
    cross w d l r = Dots.total l fun a => Dots.total r (score w d a) := by
  rw [cross,rowOp,rowOp,lin_adj,lin_left]
  apply total_eq
  intro a _
  rw [lin_right,← total_mul]
  apply total_eq
  intro b _
  rw [score,mul_assoc]
  rfl

def Compiled (D : Index) (l r : Spins.Terms) (z : Spins.Terms) :=
  ∀ᶠ w in large, ∀ d, suma z (mon D w d) = cross w d l r

def close (a : Page) (z : Spins.Terms) := a.ok && Spins.clean a.items == z

theorem tabulate (τ : Tickets D) (f g : Index) (l r : Spins.Terms) (n z)
    (h : close (table τ f g r l n) z) : Compiled D l r z := by
  simp only [close,Bool.and_eq_true,beq_iff_eq] at h
  filter_upwards [table_ok τ f g r l n h.1] with w hw d
  rw [← h.2,clean_sum,hw,cross_eq]

end XY.Square.Dots.Prism
