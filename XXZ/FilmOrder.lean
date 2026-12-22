module

public import XXZ.Sheet.Bath.Certified

/-!
# Row indices in the reflected double
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


abbrev Span (n : ℕ) := Fin (n-1)
def fromIx (i : Span n) : Fin n := ⟨i, by have : i.val < n-1 := i.isLt; omega⟩
def toIx (i : Span n) : Fin n := ⟨i.val+1, by have : i.val < n-1 := i.isLt; omega⟩
theorem from_ne_to (i : Span n) : fromIx i ≠ toIx i := by
  intro e
  simpa [fromIx,toIx] using congrArg Fin.val e

def west (i : Fin n) : Fin (n+n) := Fin.castAdd n i.rev
def east (i : Fin n) : Fin (n+n) := Fin.natAdd n i

def unfoldRow (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

theorem unfold_west (i : Fin n) : unfoldRow n (.inl i) = west i := rfl
theorem unfold_east (i : Fin n) : unfoldRow n (.inr i) = east i := rfl

theorem sum_rows {M : Type} [AddCommMonoid M] (f : Fin (n+n) → M) :
    ∑ i, f i = ∑ i, f (west i) + ∑ i, f (east i) := by
  rw [← Equiv.sum_comp (unfoldRow n),Fintype.sum_sum_type]
  rfl

def mid [NeZero n] : Span (n+n) := ⟨n-1,by have := NeZero.pos n; omega⟩
def inWest (i : Span n) : Span (n+n) :=
  ⟨n-2-i.val,by have : i.val < n-1 := i.isLt; omega⟩
def inEast (i : Span n) : Span (n+n) :=
  ⟨n+i.val,by have : i.val < n-1 := i.isLt; omega⟩

theorem span_west (i : Span n) :
    fromIx (inWest i) = west (toIx i) ∧ toIx (inWest i) = west (fromIx i) := by
  have : i.val < n-1 := i.isLt
  constructor <;> apply Fin.ext <;> simp [fromIx,toIx,west,inWest,Fin.val_rev] <;> omega

theorem span_east (i : Span n) :
    fromIx (inEast i) = east (fromIx i) ∧ toIx (inEast i) = east (toIx i) := by
  constructor <;> apply Fin.ext <;> simp [fromIx,toIx,east,inEast] <;> omega

theorem span_mid [NeZero n] :
    fromIx (mid (n := n)) = west (0 : Fin n) ∧ toIx (mid (n := n)) = east (0 : Fin n) := by
  have := NeZero.pos n
  constructor <;> apply Fin.ext <;> simp [fromIx,toIx,west,east,mid,Fin.val_rev]; omega

def unfoldSpan (n : ℕ) [NeZero n] : (Span n ⊕ Span n) ⊕ Unit ≃ Span (n+n) :=
  Equiv.ofBijective (Sum.elim (Sum.elim inWest inEast) (fun _ => mid)) (by
    have := NeZero.pos n
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp only [Span,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega⟩
    rintro ((i|i)|⟨⟩) ((j|j)|⟨⟩) he <;>
      simp only [Sum.elim_inl,Sum.elim_inr,inWest,inEast,mid,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Fin.ext_iff] at he ⊢ <;>
      unfold Span at * <;> omega)

theorem sum_span [NeZero n] {M : Type} [AddCommMonoid M] (f : Span (n+n) → M) :
    ∑ i, f i = (∑ i, f (inWest i)) + (∑ i, f (inEast i)) + f mid := by
  rw [← Equiv.sum_comp (unfoldSpan n),Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  rfl

end SquareBand.Film
