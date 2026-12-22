module

public import XXZ.TideRadii

/-!
# Injective starting cells for the subpassages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l i b m : ℕ}

theorem Run.distinct (hp : Sleet.Fits p n R) (hw : Wide L N n B) (hb : R ≤ B)
    (h : Run n b ho u z l) (h' : Run n m ho u z i) (ht : b+R ≤ m) (hl : m ≤ B) :
    loc p (visit ho u z l) ≠ loc p (visit ho u z i) := by
  have hh := reaches_between (h.stay le_rfl) (h'.flee.mono ht)
  have hd := ((h'.stay le_rfl).mono hl).sub ((h.stay le_rfl).mono (by omega))
  have he := apart hp hw hb hd hh (visit ho u z l)
  rwa [← shifted ho u z l,shift_add,show drift ho u z l+(drift ho u z i-drift ho u z l) = drift ho u z i by abel,shifted,shifted] at he

theorem spaced (hp : Sleet.Fits p n R) (hw : Wide L N n (b*R))
    {f : ℕ → ℕ} (hh : ∀ j ≤ b, Run n (j*R) ho u z (f j)) :
    Function.Injective fun i : Fin b => loc p (visit ho u z (f i.val)) := by
  have hs (x y : Fin b) (h : x.val < y.val) :
      loc p (visit ho u z (f x.val)) ≠ loc p (visit ho u z (f y.val)) := by
    have hb := Nat.le_mul_of_pos_left R (show 0 < b by have := x.isLt; omega)
    have he := Nat.mul_le_mul_right R (show x.val+1 ≤ y.val from h)
    rw [Nat.add_mul,one_mul] at he
    exact (hh x.val x.isLt.le).distinct hp hw hb (hh y.val y.isLt.le) he
      (Nat.mul_le_mul_right R y.isLt.le)
  intro x y he
  rcases lt_trichotomy x.val y.val with hl|hl|hl
  · exact (hs x y hl he).elim
  · exact Fin.ext hl
  exact (hs y x hl he.symm).elim

end XY.Square.Tide
