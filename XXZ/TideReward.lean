module

public import XXZ.TideLoss

/-!
# An additive recursion with precisely one loss per defective cell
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

variable {l i b m : ℕ} {F : Mark L N → ℝ}

theorem reward (hp : Sleet.Fits p n R) (hw : Wide L N n (b*R))
    (h : Run n (b*R) ho u z l) (hf : ∀ x, 0 ≤ F x)
    (S : Finset p.Blocks) (ha : 0 ≤ a)
    (hs : ∀ i ≤ l, loc p (visit ho u z i) ∉ S →
      ∀ j, i+j ≤ l → Run n R ho u (visit ho u z i) j → a ≤ value ho u (visit ho u z i) j F) :
    ((b:ℝ)-S.card)*a ≤ value ho u z l F := by
  obtain ⟨f,hh⟩ := h.times
  let x := fun i => loc p (visit ho u z (f i))
  refine (loss x (spaced hp hw hh) S ha).trans (pieces h hh hf _ ?_)
  intro j hj i hi' hi
  split
  · exact value_nn _ _ _ _ hf
  rename_i hn
  exact hs _ ((hh j hj.le).ends h (Nat.mul_le_mul_right _ hj.le)) hn _ hi' hi

end XY.Square.Tide
