module

public import XXZ.ColorToken

/-!
# Rectangular blocks of the symmetry reduced quadratic form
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

open Cohort

variable {D E : Index} {a a' : Report} {p q r : List Row} {u v : Row} {i j m n : ℕ}

structure Hints (D : Index) where
  motions : Tickets D
  terms : Index
  heads : Index

def cell (n : ℕ) (G : Table) (b : Sector) (j : ℕ) (h : Hints D) (E : Index)
    (u v : Row) (k : ℕ) :=
  collect n h.motions E (price G u v n) (left j u) h.terms (right b u v) (h.heads k)

theorem cell_ok (hi : i < n) (G : Table) (h : Hints D) (E k)
    (ha : u.OK b j) (hb : v.OK b j) :
    Proves n i D E (cell n G b j h E u v k) (fun w => weighted b (G i) w u v) := by
  have hz := collect_ok (price_ok G u v hi) h.motions E (left j u) h.terms (right b u v) (h.heads k)
  filter_upwards [hz,entry ha hb] with w hw he
  rw [Prism.cross_eq,total_cons,total_nil,add_zero] at he
  rw [he] at hw
  exact hw

def across (n : ℕ) (G : Table) (b : Sector) (j : ℕ) (h : Hints D) (E : Index) (u : Row) :
    List Row → ℕ → Report
  | [],_ => blank
  | v::l,k => sumR (cell n G b j h E u v k) (across n G b j h E u l (Nat.succ k))

theorem across_ok (hi : i < n) (G : Table) (h : Hints D) (E k)
    (ha : u.OK b j) (hq : Basic b j q) :
    Proves n i D E (across n G b j h E u q k)
      (fun w => Dots.total q (weighted b (G i) w u)) := by
  induction q generalizing k with
  | nil => exact Proves.zero ..
  | cons v l ih =>
    exact (cell_ok hi G h E k ha (hq v List.mem_cons_self)).add
      (ih _ fun x hx => hq _ (List.mem_cons_of_mem _ hx))

def panel (n : ℕ) (G : Table) (b : Sector) (j : ℕ) (h : Hints D) (E : Index) (q : List Row) :
    List Row → ℕ → Report
  | [],_ => blank
  | u::p,k => sumR (across n G b j h E u q k) (panel n G b j h E q p (Nat.add k q.length))

theorem panel_ok (hi : i < n) (G : Table) (h : Hints D) (E k)
    (hp : Basic b j p) (hq : Basic b j q) :
    Proves n i D E (panel n G b j h E q p k) (fun w => form b (G i) w p q) := by
  induction p generalizing k with
  | nil => exact Proves.zero ..
  | cons v l ih =>
    exact (across_ok hi G h E k (hp v List.mem_cons_self) hq).add
      (ih _ fun x hx => hp _ (List.mem_cons_of_mem _ hx))

end XY.Square.Dots.SpinForm
