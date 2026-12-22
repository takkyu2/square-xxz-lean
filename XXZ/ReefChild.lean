module

public import XXZ.DikeMoment

/-!
# Dyadic children form an exact product with the eight corner bits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

def chart (h : Split p q) : q.Blocks × Bit ≃ p.Blocks := by
  let a := slot h.t.count
  let b := slot h.x.count
  let c := slot h.y.count
  exact {
    toFun := fun z => (a (z.1.1,z.2.1),b (z.1.2.1,z.2.2.1),c (z.1.2.2,z.2.2.2))
    invFun := fun z => (((a.symm z.1).1,(b.symm z.2.1).1,(c.symm z.2.2).1),
      (a.symm z.1).2,(b.symm z.2.1).2,(c.symm z.2.2).2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }

theorem at_child (h : Split p q) (i : q.Blocks) (b : Bit) :
    chart h (i,b) = h.down i b := rfl

theorem children (h : Split p q) {M : Type} [AddCommMonoid M] (f : p.Blocks → M) :
    ∑ x, f x = ∑ b, ∑ y, f (h.down y b) := by
  rw [← Equiv.sum_comp (chart h) f,Fintype.sum_prod_type,sum_comm]
  rfl

theorem bit_count : Fintype.card Bit = 8 := by simp [Bit,Facet.Grid]

theorem inflated (h : Split p q) (f : q.Blocks → ℕ) :
    ∑ x, f (h.up x) = 8 * ∑ y, f y := by
  rw [children h]
  simp only [Split.up_down,sum_const,card_univ,bit_count,smul_eq_mul]

end XY.Square.Reef
