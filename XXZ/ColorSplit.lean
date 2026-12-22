module

public import XXZ.ColorRegister

/-!
# Partitioning long anisotropy polynomials into local identities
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

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

theorem normalized.split (n : ℕ) (h : normalized m (l.take n) P)
    (g : normalized m (l.drop n) Q) :
    normalized m l (Atlas.join P Q) := by
  have he := h.add g
  rwa [List.take_append_drop] at he

def Shifted (m : ℕ) (l : Terms) (P : Pages) := normalized m (bend l) P

theorem bend_at (l : Terms) (f : ℕ → ℝ) :
    suma (bend l) f = suma l f - suma l (fun j => f (Nat.add j 1048576)) := by
  rw [bend,plus_sum,prod_sum,elevate,suma,suma,total_map]
  push_cast
  rw [neg_one_mul,← sub_eq_add_neg]
  rfl

theorem Shifted.add (h : Shifted m l P) (g : Shifted m r Q) :
    Shifted m (l++r) (Atlas.join P Q) := by
  intro f
  have hh := (h f).add (g f)
  simpa only [bend_at,plus_sum,add_sub_add_comm] using hh

theorem Shifted.mul (h : Shifted m l P) (e : ℤ) :
    Shifted m (prod e l) (Atlas.times e P) := by
  intro f
  have hh := (h f).mul e
  rw [bend_at,prod_sum,prod_sum,← mul_sub,← bend_at]
  exact hh

theorem Shifted.split (n : ℕ) (h : Shifted m (l.take n) P)
    (g : Shifted m (l.drop n) Q) :
    Shifted m l (Atlas.join P Q) := by
  have he := h.add g
  rwa [List.take_append_drop] at he

theorem directed_split {u : List Item} (n : ℕ)
    (h : normalized m (A.directed (u.take n)) P)
    (g : normalized m (A.directed (u.drop n)) Q) :
    normalized m (A.directed u) (Atlas.join P Q) := by
  have hh := h.add g
  unfold Test.directed totalChange at *
  rwa [← List.flatMap_append,List.take_append_drop] at hh

theorem postTerms_ok {P Q R : Pages}
    (h : Shifted m r P) (hp : Shifted m (firstTerm n e) Q) (g : normalized m l R) :
    normalized m (postTerms n e r l)
      (Atlas.join (Atlas.join (Atlas.times 27 P) Q) (Atlas.times (-1) R)) :=
  normalized.add ((h.mul 27).add hp) (g.mul (-1))

end XY.Square.Dots.Prism
