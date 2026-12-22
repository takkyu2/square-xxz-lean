module

public import XXZ.ColorRows

/-!
# Conservative extension of the spin dictionary for all directional tests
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

def augment (D E : Index) (n : ℕ) (k : ℕ) :=
  bif Nat.blt k n then D k else E (Nat.sub k n)

def inside (n : ℕ) (l : Terms) := l.all fun a => Nat.blt (idOf a.1) n
def Item.inside (n : ℕ) (x : Item) := Prism.inside n x.plane && Prism.inside n x.axis

theorem Expanded.augment {b : Bool} {v : Cell} {l : Terms} (h : Expanded D b m v l)
    (hs : inside n l) (E) : Expanded (Prism.augment D E n) b m v l := by
  filter_upwards [h] with w hw d
  rw [← hw,suma,suma]
  apply total_eq
  intro x hx
  have he := List.all_eq_true.mp hs x hx
  simp only [mon,face,Prism.augment,show Nat.blt (idOf x.1) n = true from he,Bool.cond_true]

theorem Library.include_more {l : List Item} (h : Library D l) (hs : l.all (Item.inside n))
    (E) : Library (augment D E n) l := by
  intro t ht
  obtain ⟨b,c,g,q,v,u,r⟩ := h t ht
  have z := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs t ht)
  exact ⟨b,c,g,q.augment z.1 E,v.augment z.2 E,u,r⟩

end XY.Square.Dots.Prism
