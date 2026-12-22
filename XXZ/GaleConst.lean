module

public import XXZ.GaleClear

/-!
# A sequence with at most one jump and equal ends is constant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {d : ℕ}

omit [Fintype X] in
theorem const_from (f : ℕ → X) {a b : ℕ} (hab : a ≤ b)
    (hs : ∀ i, a ≤ i → i < b → f i = f (i+1)) : f a = f b := by
  induction b with
  | zero =>
    rw [show a=0 by omega]
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h (fun i ha hi => hs i ha (by omega))).trans (hs b h (by omega))
    rw [show a=b+1 by omega]

omit [Fintype X] in
theorem fin_from [NeZero d] (f : Fin d → X)
    (hs : ∀ i j : Fin d, j.val=i.val+1 → f i = f j) (i : Fin d) :
    f 0 = f i := by
  let g : ℕ → X := fun j => if h : j < d then f ⟨j,h⟩ else f 0
  have hh : g 0 = g i.val := by
    apply const_from g (Nat.zero_le _)
    intro n _ hn
    simp only [g,dite_eq_left (show n < d by omega),dite_eq_left (show n+1 < d by omega)]
    exact hs _ _ rfl
  simpa [g,NeZero.pos d,i.isLt] using hh

omit [Fintype X] in
theorem return_same (f : ℕ → X) {a : ℕ} (h : f 0 = f d)
    (hs : ∀ i < d, ∀ j < d, f i ≠ f (i+1) → f j ≠ f (j+1) → i=j)
    (ha : a ≤ d) : f 0 = f a := by
  by_contra hh
  have h₁ := mt (const_from f (Nat.zero_le a)) hh
  have h₂ := mt (const_from f ha) (show f a ≠ f d from fun he => hh (h.trans he.symm))
  push Not at h₁ h₂
  obtain ⟨i,_,hi,hx⟩ := h₁
  obtain ⟨j,hj,hd,hy⟩ := h₂
  exact (ne_of_lt (hi.trans_le hj)) (hs i (hi.trans_le ha) j hd hx hy)

end XY.Square.Gale
