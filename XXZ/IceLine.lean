module

public import XXZ.IceMerge

/-!
# Continuation of a major component to the next full block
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

variable {B n q r : ℕ} [NeZero B] [NeZero n] [NeZero q] {m e : ℝ}

structure Clear (n B : ℕ) [NeZero n] [NeZero B] (m e : ℝ) (z : Mark L N) (u : Story L N) : Prop where
  good : Dominant m e (box (n*B) B u z)
  next : ∀ a, major n B e u z = major n B e u (z+B • jump L N n a)

def test (L N n r q : ℕ) [NeZero N] (j : Dir × Fin (q+1)) :=
  j.2.val • (r • jump L N n j.1)

theorem succession (h : B = q*r) (hp : 1/(q:ℝ)+2*e < m)
    (z : Mark L N) (u : Story L N)
    (hs : ∀ j : Dir × Fin (q+1), Dominant m e (box (n*B) B u (z+test L N n r q j))) :
    Clear n B m e z u := by
  have hv (a : Dir) (i : ℕ) (hi : i ≤ q) :
      Dominant m e (box (n*B) B u (z+i • (r • jump L N n a))) := hs (a,⟨i,by omega⟩)
  refine ⟨by simpa using hv none 0 (Nat.zero_le _),fun a => ?_⟩
  have hi (i : ℕ) (hi : i ≤ q) : major n B e u z =
      major n B e u (z+i • (r • jump L N n a)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hu := hv a (i+1) hi
      rw [succ_nsmul,← add_assoc] at hu ⊢
      exact (ih (by omega)).trans (linked h hp a _ _ (hv a i (by omega)) hu)
  simpa only [← mul_smul,← h] using hi q le_rfl

end XY.Square.Ice
