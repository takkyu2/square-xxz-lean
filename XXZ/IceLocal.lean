module

public import XXZ.IceDyadic

/-!
# Spatial fractions and neighbor agreement in actual block coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {m e : ℝ} {B n : ℕ} [NeZero B] [NeZero n] {p : Layout L N}

def chosen (n B : ℕ) [NeZero n] [NeZero B] (e : ℝ) (p : Layout L N) (u : Story L N)
    (i : p.Blocks) := major n B e u (pin p i)

theorem agree (hp : Fits p n B) (u : Story L N) (i : p.Blocks)
    (h : ¬trouble n B m e p i u) (a : Dir) :
    chosen n B e p u i = chosen n B e p u (i+arrow p a) := by
  rw [chosen,chosen,pin_sum,pin_arrow hp]
  exact (not_not.mp h).next a

omit [NeZero B] [NeZero n] in
theorem fraction_pin (hp : Fits p n B) (u : Story L N) (i : p.Blocks) (r : Component u) :
    Facet.fraction (p.assignment u i) r = part (n*B) B u r (pin p i) := by
  have he : p.assignment u i = (fun j => atMark u (pin p i+span L N j)) := by
    simp_rw [pin_add]
    rfl
  rw [he]
  unfold Layout.Inner
  rw [hp.time,hp.x,hp.y]
  rfl

theorem share_control (hp : Fits p n B) (u : Story L N) (i : p.Blocks)
    (h : ¬trouble n B m e p i u) :
    |Facet.fraction (p.assignment u i) (chosen n B e p u i)-m| ≤ e ∧
      ∀ r ≠ chosen n B e p u i, Facet.fraction (p.assignment u i) r ≤ e := by
  have hg : Clear n B m e (pin p i) u := not_not.mp h
  simp only [fraction_pin hp u i]
  exact ⟨hg.good.almost,hg.good.small⟩

end XY.Square.Ice
