module

public import XXZ.CompletionC

/-!
# Factoring a matrix through a possibly singular ground representative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} {F G : Matrix ι ι ℂ → Matrix ι ι ℂ}

theorem factor {Y : Matrix ι ι ℂ} (h : ∀ v, P *ᵥ v = 0 → Y *ᵥ v = 0) :
    ∃ C, Y = C * P := by
  let T := P.mulVecLin
  obtain ⟨s,hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨p,hp⟩ := T.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.range.subtype_injective)
  let U := s ∘ₗ p
  have hg (v) : P *ᵥ U (P *ᵥ v) = P *ᵥ v := by
    change (T.rangeRestrict (s (p (T.range.subtype (T.rangeRestrict v))))).val =
      (T.rangeRestrict v).val
    rw [← LinearMap.comp_apply (g:=T.range.subtype) (f:=p),hp,LinearMap.id_apply,
      ← LinearMap.comp_apply,hs,LinearMap.id_apply]
  refine ⟨Y * Matrix.toLin'.symm U,?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hz := h (v - U (P *ᵥ v)) (by rw [mulVec_sub,hg,sub_self])
  rw [mulVec_sub,sub_eq_zero] at hz
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,LinearEquiv.apply_symm_apply]
  exact hz

def ideal (P : Matrix ι ι ℂ) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∃ C, X = C * P}
  add_mem' := by
    rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    exact ⟨X+Y,(Matrix.add_mul ..).symm⟩
  zero_mem' := ⟨0,(Matrix.zero_mul _).symm⟩
  smul_mem' := by
    rintro a _ ⟨X,rfl⟩
    exact ⟨a • X,(Matrix.smul_mul ..).symm⟩

theorem inverse_invariant {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : Submodule ℂ V) (T : V →ₗ[ℂ] V) (h : ∀ v ∈ U, T v ∈ U)
    (hi : Function.Injective T) {x : V} (hx : T x ∈ U) : x ∈ U := by
  have hu : Function.Injective (T.restrict h) :=
    fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hu ⟨T x,hx⟩
  exact hi (show T y.val = T x from congrArg Subtype.val hy) ▸ y.property

end XY.Square.Poles
