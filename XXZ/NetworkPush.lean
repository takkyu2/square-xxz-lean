module

public import XXZ.NetworkGraph

/-!
# Moving profiles along arbitrary maps of marked sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def push (f : τ → κ) (A : τ → ℝ) (i : κ) := ∑ j, if f j = i then A j else 0

theorem push_sum (f : τ → κ) (A : τ → ℝ) : ∑ i, push f A i = ∑ j, A j := by
  unfold push
  rw [sum_comm]
  simp

theorem push_mul (f : τ → κ) (A : τ → ℝ) (V : κ → ℝ) :
    ∑ i, push f A i * V i = ∑ j, A j * V (f j) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype κ] in
theorem push_smul (f : τ → κ) (A : τ → ℝ) (t : ℝ) :
    push f (t • A) = t • push f A := by
  ext
  simp [push,mul_sum,mul_ite]

theorem push_reward (f : τ → κ) (A B : τ → ℝ) (V : κ → ℝ) :
    reward (push f A) (push f B) V = reward A B (V ∘ f) := by
  simp only [reward,mul_assoc,sum_sub_distrib,← mul_sum,Function.comp_apply]
  rw [push_mul f B V,push_mul f A (fun i => (V i)^2)]

omit [Fintype κ] in
theorem push_nonneg (f : τ → κ) {A : τ → ℝ} (hA : Interior A) (i : κ) :
    0 ≤ push f A i := by
  exact sum_nonneg fun j _ => by split; exact (hA j).le; exact le_rfl

theorem push_profile {L : ℕ} (P : κ → Site L) (f : τ → κ) (A B : τ → ℝ) :
    profile P (push f A) (push f B) 1 = profile (P ∘ f) A B 1 := by
  simp only [profile,push,localField,mul_one,Complex.ofReal_sum,sum_smul,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (f j)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

theorem push_price (d : Regime U p) (J : Marks d κ) (f : τ → κ) (A B : τ → ℝ) :
    Sources.price d J (push f A) (push f B) = Sources.price d (fun i => J i ∘ f) A B := by
  have he : billAt d J (push f A) (push f B) = billAt d (fun i => J i ∘ f) A B := by
    funext i
    simp only [billAt,Sources.score,Sources.generator,Sources.drive,push_profile]
  rw [Sources.price,Sources.price,he]

end XY.Square.Network
