module

public import XXZ.StrandDerivative

/-!
# Ordered products with a counted number of local insertions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def Letter (U A : Op X) := A = U ∨ A = Uᴴ

omit [Fintype X] in
theorem Letter.adj (h : Letter U A) : Letter U Aᴴ := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  exact Or.inl (conjTranspose_conjTranspose _)

inductive Run (U : Op X) : ℕ → Op X → Prop where
  | one : Run U 0 1
  | step {n : ℕ} {A B : Op X} (ha : Letter U A) (hb : Run U n B) : Run U (n+1) (A*B)

theorem Run.right (h : Run U n A) (hb : Letter U B) : Run U (n+1) (A*B) := by
  induction h with
  | one => rw [one_mul]; simpa only [mul_one] using Run.step hb Run.one
  | step ha _ ih => rw [mul_assoc]; exact .step ha ih

theorem Run.adj (h : Run U n A) : Run U n Aᴴ := by
  induction h with
  | one => rw [conjTranspose_one]; exact .one
  | step ha _ ih => rw [conjTranspose_mul]; exact ih.right ha.adj

theorem Run.power (U : Op X) (n : ℕ) : Run U n (U^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.right (Or.inl rfl)

inductive Trail (U : Op X) : ℕ → ℕ → ℝ → Op X → Prop where
  | one : Trail U 0 0 1 1
  | zero (n r : ℕ) : Trail U n r 0 0
  | step {n r : ℕ} {a : ℝ} {A B : Op X} (h : Letter U A) (g : Trail U n r a B) :
      Trail U (n+1) r a (A*B)
  | put {n r t : ℕ} {a b : ℝ} {A B : Op X} (h : Pack X t a A) (g : Trail U n r b B) :
      Trail U n (t+r) (a*b) (A*B)
  | add {n r : ℕ} {a b : ℝ} {A B : Op X} (h : Trail U n r a A) (g : Trail U n r b B) :
      Trail U n r (a+b) (A+B)
  | bound {n r : ℕ} {a b : ℝ} {A : Op X} (h : Trail U n r a A) (ha : a ≤ b) :
      Trail U n r b A

theorem Trail.nn (h : Trail U n k a A) : 0 ≤ a := by
  induction h with
  | one => exact zero_le_one
  | zero => exact le_rfl
  | step _ _ ih => exact ih
  | put ha _ ih => exact mul_nonneg ha.nn ih
  | add _ _ ih ig => exact add_nonneg ih ig
  | bound _ ha ih => exact ih.trans ha

theorem Run.trail (h : Run U n A) : Trail U n 0 1 A := by
  induction h with
  | one => exact .one
  | step ha _ ih => exact .step ha ih

theorem Pack.trail (h : Pack X k a A) (U : Op X) : Trail U 0 k a A := by
  simpa using Trail.put h (Trail.one (U:=U))

theorem Letter.trail (h : Letter U A) : Trail U 1 0 1 A := by
  simpa using Trail.step h Trail.one

theorem Trail.mul (h : Trail U n k a A) (g : Trail U m l b B) :
    Trail U (n+m) (k+l) (a*b) (A*B) := by
  induction h with
  | one => simpa
  | zero => rw [zero_mul,zero_mul]; exact .zero ..
  | step ha _ ih => rw [mul_assoc,Nat.succ_add]; exact .step ha ih
  | put ha _ ih => rw [mul_assoc,mul_assoc,add_assoc]; exact .put ha ih
  | add _ _ ih ig => rw [add_mul,add_mul]; exact ih.add ig
  | bound _ ha ih => exact ih.bound (mul_le_mul_of_nonneg_right ha g.nn)

theorem Trail.adj (h : Trail U n k a A) : Trail U n k a Aᴴ := by
  induction h with
  | one => rw [conjTranspose_one]; exact .one
  | zero => rw [conjTranspose_zero]; exact .zero ..
  | step ha _ ih => rw [conjTranspose_mul]; simpa using ih.mul ha.adj.trail
  | put ha _ ih =>
    rw [conjTranspose_mul,add_comm,mul_comm]
    simpa using ih.mul (ha.adj.trail U)
  | add _ _ ih ig => rw [conjTranspose_add]; exact ih.add ig
  | bound _ ha ih => exact ih.bound ha

theorem Trail.pad (h : Trail U n k a A) (h₁ : k ≤ l) : Trail U n l a A := by
  simpa [Nat.sub_add_cancel h₁] using Trail.put (Pack.one (l-k)) h

end XY.Square.Strand
