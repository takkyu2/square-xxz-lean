module

public import XXZ.TetherShell

/-!
# Uniform commutator bounds along an exchange route
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}

theorem step_bound (ha : Near.magnitude z.1 z.2.1 z.2.2 ≤ a)
    (hf : Size F 1 1) (e : Edge L) :
    Bound (Perron.bracket (perm (stepAt e)) (base z L + F)) 6 (6*(8*a+1)) := by
  have hh : Perron.bracket (perm (stepAt e)) (base z L + F) =
      Perron.bracket (perm (stepAt e)) (core z e + F) := by
    have hu (X Y Z : Rop L) : Perron.bracket X (Y+Z) = Perron.bracket X Y + Perron.bracket X Z := by
      unfold Perron.bracket
      noncomm_ring
    rw [hu,hu,bracket_core]
  rw [hh,show (6:ℝ)=2*3 by norm_num]
  exact (size_step e).abs.comm (((core_bound z e).mono le_rfl
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 8))).add
      (hf.abs.mono (by decide : 1 ≤ 4) le_rfl))

def expense (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 3*expense a n + a*3^n

theorem expense_nn (ha : 0 ≤ a) (n : ℕ) : 0 ≤ expense a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [expense]
    positivity

theorem bracket_seq (A B F : Rop L) :
    Perron.bracket (A*B) F = A * Perron.bracket B F + Perron.bracket A F * B := by
  unfold Perron.bracket
  noncomm_ring

theorem route_bound (ha : 0 ≤ a) (hb : ∀ e : Edge L, Bound (Perron.bracket (perm (stepAt e)) A) 6 a)
    (hq : Route n q) : Bound (Perron.bracket (perm q) A) (2*n+4) (expense a n) := by
  unfold Route at hq
  induction hq with
  | stay n =>
    rw [perm_id,Perron.bracket,one_mul,mul_one,sub_self]
    exact (size_zero L _).abs.mono le_rfl (expense_nn ha n)
  | @put n i d _ hd ih =>
    rw [perm_trans,bracket_seq,expense]
    exact (((size_step i).abs.mul ih).mono (by omega : 2+(2*n+4) ≤ 2*(n+1)+4) le_rfl).add
      (((hb i).mul (Route.size hd).abs).mono (by omega) le_rfl)

theorem field_metzler (ht : 0 ≤ z.1) (hf : NN F) : Metzler (base z L + F) :=
  fun i j h => add_nonneg (base_metzler ht L i j h) (hf i j)

theorem field_bond (ht : 0 ≤ z.1) (hf : NN F) (e : Edge L) :
    bondBound (base z L + F) (stepAt e) z.1 :=
  fun i h => le_add_of_le_of_nonneg (base_bond ht e i h) (hf i _)

end XY.Square.Tether
