module

public import XXZ.LoomWindow

/-!
# Reading three fixed bits in a window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)


abbrev Letter (u : ℤ) := {x : α // b x k = u}

abbrev Port (w : Wing ℤ) := Letter b k w.1 × Letter b k w.2.1 × Letter b k w.2.2

variable {b k}

def spread {w : Wing ℤ} (a : Port b k w) : Wing α := (a.1.1,a.2.1.1,a.2.2.1)

def paintWing (b : α → ℕ → ℤ) (k : ℕ) (a : Wing α) : Wing ℤ :=
  (b a.1 k,b a.2.1 k,b a.2.2 k)

omit [Fintype α] in
theorem paint_spread {w : Wing ℤ} (a : Port b k w) : paintWing b k (spread a) = w := by
  simp [paintWing,spread,a.1.2,a.2.1.2,a.2.2.2]

omit [Fintype α] in
theorem spread_inj {w : Wing ℤ} : Function.Injective (spread (b:=b) (k:=k) (w:=w)) := by
  intro s t h
  simpa [spread,Prod.ext_iff,Subtype.ext_iff] using h

omit [Fintype α] in
theorem spread_exists {w : Wing ℤ} {a : Wing α} (h : paintWing b k a = w) :
    ∃ c : Port b k w, spread c = a := by
  subst w
  exact ⟨(⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩),rfl⟩

omit [Fintype α] in
theorem readV (l r : Wing α) (x : α) :
    rowAt b k (rowV l r x) = rowV (paintWing b k l) (paintWing b k r) (b x k) := by
  funext i; fin_cases i <;> rfl

omit [Fintype α] in
theorem readH (l r : Wing α) (x y : α) :
    rowAt b k (rowH l r x y) = rowH (paintWing b k l) (paintWing b k r) (b x k) (b y k) := by
  funext i; fin_cases i <;> rfl

omit [Fintype α] in
theorem rowV_inj {a b c d : Wing α} {x y : α} (h : rowV a b x = rowV c d y) :
    x = y ∧ a = c ∧ b = d := by
  simpa only [Prod.mk.injEq] using
    (railsV.injective (a₁:=(x,a,b)) (a₂:=(y,c,d)) h)

omit [Fintype α] in
theorem rowH_inj {a b c d : Wing α} {x y z w : α} (h : rowH a b x y = rowH c d z w) :
    (x = z ∧ y = w) ∧ a = c ∧ b = d := by
  simpa only [Prod.mk.injEq] using
    (railsH.injective (a₁:=((x,y),a,b)) (a₂:=((z,w),c,d)) h)

end XY.Square.Weld.Loom
