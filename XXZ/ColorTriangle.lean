module

public import XXZ.ColorPanel

/-!
# Using each off-diagonal block exactly twice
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

def triangle (n : ℕ) (G : Table) (b : Sector) (j : ℕ) (h : Hints D) (E : Index) :
    List Row → ℕ → Report
  | [],_ => blank
  | u::l,k =>
    sumR (sumR (cell n G b j h E u u k) (mulR 2 (across n G b j h E u l (Nat.succ k))))
      (triangle n G b j h E l (Nat.add k (Nat.succ l.length)))

theorem triangle_ok (hi : i < n) (G : Table) (h : Hints D) (E k)
    (hp : Basic b j p) :
    Proves n i D E (triangle n G b j h E p k) (fun w => form b (G i) w p p) := by
  induction p generalizing k with
  | nil => exact Proves.zero ..
  | cons u l ih =>
    have ht : Basic b j l := fun x hx => hp _ (List.mem_cons_of_mem _ hx)
    have hu := hp u List.mem_cons_self
    have hh := ((cell_ok hi G h E k hu hu).add ((across_ok hi G h E k.succ hu ht).mul 2)).add
      (ih (k+l.length.succ) ht)
    filter_upwards [hh] with w hw
    have he : form b (G i) w (u::l) (u::l) =
        weighted b (G i) w u u + ((2:ℤ):ℝ) * Dots.total l (weighted b (G i) w u) +
          form b (G i) w l l := by
      simp only [form,total_cons,total_add]
      rw [show Dots.total l (fun v => weighted b (G i) w v u) =
          Dots.total l (weighted b (G i) w u) from
        total_eq fun v hv => weighted_sym (ht v hv) hu (G i) w]
      push_cast
      ring
    rw [he]
    exact hw

theorem split_left (b G w p q r) :
    form b G w (p++q) r = form b G w p r + form b G w q r := total_append ..

theorem split_right (b G w p q r) :
    form b G w p (q++r) = form b G w p q + form b G w p r := by
  simp only [form,total_append,total_add]

theorem transpose (G w) (hp : Basic b j p) (hq : Basic b j q) :
    form b G w p q = form b G w q p := by
  rw [form,form,total_comm]
  exact total_eq fun y hy => total_eq fun x hx => weighted_sym (hp x hx) (hq y hy) G w

end XY.Square.Dots.SpinForm
