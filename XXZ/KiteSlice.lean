module

public import XXZ.KiteLink

/-!
# Reflected time slices and component counts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def sheet (p : Layout L N) (k : Fin p.t.width) (z : Gale.Plot p) : p.Inner := (k,z)

def choice (p : Layout L N) (k : Fin p.t.width) (b : Bool) :=
  sheet p (if b then k.rev else k)

omit [NeZero N] in
theorem sym (p : Layout L N) (k : Fin p.t.width) (a : ℝ) :
    p.Symmetric (fails (choice p k) a) := by
  have hx : Function.Involutive (fun z : Gale.Plot p => (z.1.rev,z.2)) := by
    intro z; simp
  have hy : Function.Involutive (fun z : Gale.Plot p => (z.1,z.2.rev)) := by
    intro z; simp
  constructor
  · apply reflect p.warpx (fun j => by simp [Layout.warpx])
    exact fun b => ⟨b,hx.toPerm,rfl⟩
  · apply reflect p.warpy (fun j => by simp [Layout.warpy])
    exact fun b => ⟨b,hy.toPerm,rfl⟩
  apply reflect p.warpt (fun j => by simp [Layout.warpt])
  intro b
  refine ⟨!b,Equiv.refl _,?_⟩
  funext z
  cases b <;> simp [choice,sheet,Layout.warpt]

def slice (p : Layout L N) (u : Story L N) (r : Component u) (j : p.Blocks) (k : Fin p.t.width) :=
  Facet.fraction (p.assignment u j ∘ sheet p k) r

theorem slice_le (k : Fin p.t.width) (r : Component u) (j : p.Blocks)
    (h : ¬oddity p (choice p k) a j u) :
    share p u r j ≤ slice p u r j k + a := by
  have hh : |slice p u r j k - share p u r j| ≤ a :=
    le_of_not_gt fun h' => h ⟨false,r,h'⟩
  linarith [(abs_le.mp hh).1]

end XY.Square.Kite
