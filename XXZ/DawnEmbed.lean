module

public import XXZ.DawnBranch

/-!
# A child's contribution to the parent component fraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

namespace Split

def embed (h : Split p q) : Bit × p.Inner ≃ q.Inner :=
  let a := slot (show q.t.width = 2*p.t.width from h.t)
  let b := slot (show q.x.width = 2*p.x.width from h.x)
  let c := slot (show q.y.width = 2*p.y.width from h.y)
  { toFun := fun z => (a (z.1.1,z.2.1),b (z.1.2.1,z.2.2.1),c (z.1.2.2,z.2.2.2))
    invFun := fun z => (((a.symm z.1).1,(b.symm z.2.1).1,(c.symm z.2.2).1),
      ((a.symm z.1).2,(b.symm z.2.1).2,(c.symm z.2.2).2))
    left_inv := fun z => by simp only [Equiv.symm_apply_apply,Prod.mk.eta]
    right_inv := fun z => by simp only [Prod.mk.eta,Equiv.apply_symm_apply] }

theorem pos (h : Split p q) (i : q.Blocks) (a : Bit) (j : p.Inner) :
    q.pos i (h.embed (a,j)) = p.pos (h.down i a) j :=
  (Prod.ext (h.t.comp ..) (Prod.ext (h.x.comp ..) (h.y.comp ..))).symm

theorem bound (h : Split p q) (u : Story L N) (r : Component u) (i : p.Blocks) :
    Facet.fraction (p.assignment u i) r ≤ 8 * Facet.fraction (q.assignment u (h.up i)) r := by
  obtain ⟨a,ha⟩ := h.all_down i
  have he : Facet.fraction (q.assignment u (h.up i)) r =
      uniform (fun b : Bit => Facet.fraction (p.assignment u (h.down (h.up i) b)) r) := by
    unfold Facet.fraction
    rw [share_eq,via h.embed]
    simp only [Layout.assignment,h.pos,share_eq]
    apply congrArg uniform
    funext b
    apply congrArg uniform
    funext j
    split <;> rfl
  rw [he,uniform]
  have hb : Fintype.card Bit = 8 := by simp [Bit,Facet.Grid]
  rw [hb,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  simpa only [ha] using single_le_sum
    (f:=fun b : Bit => Facet.fraction (p.assignment u (h.down (h.up i) b)) r)
    (fun b _ => share_nn _) (mem_univ a)

end Split

end XY.Square.Dawn
