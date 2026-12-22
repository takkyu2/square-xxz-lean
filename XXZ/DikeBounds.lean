module

public import XXZ.DikeVolts

/-!
# Uniform Lipschitz bounds for the time and space increments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (S : Finset p.Blocks) [NeZero n]

theorem at_tick (hp : Sleet.Fits p n (8*r)) (ht : Sleet.Tempo β N n) (ha : 0 ≤ a)
    (i : Fin N) (x : Site L) :
    |field p S n r a i x - field p S n r a (i+1) x| ≤ a*(dt N * β) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he : |weight p S n r (i,x) - weight p S n r (i+1,x)| ≤ 1 :=
    (displacement p S n r _ _).trans (by exact_mod_cast count_time hp (i,x))
  rw [field,field,voltage,voltage,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a/n)]
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  rw [dt,div_le_iff₀ hn]
  have hs : 1 ≤ (N:ℝ)⁻¹ * (β*n) := by rw [le_inv_mul_iff₀ hN,mul_one]; exact ht.low
  simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left hs ha

theorem at_bond (hp : Sleet.Fits p n (8*r)) (ha : 0 ≤ a) (i : Fin N) (e : Edge L) :
    |field p S n r a i e.1 - field p S n r a i (tip e)| ≤ a := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he : |weight p S n r (i,e.1) - weight p S n r (i,tip e)| ≤ n :=
    (displacement p S n r _ _).trans (by exact_mod_cast count_space hp e.2 (i,e.1))
  rw [field,field,voltage,voltage,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a/n)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a/n)).trans_eq
    (div_mul_cancel₀ a hn.ne')

end XY.Square.Dike
