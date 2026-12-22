module

public import XXZ.ShoalJump

/-!
# A lower bound for the measured flux from the number of traversing loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (u : Story L N) (T : Mark L N → Option Bool)

theorem crossing (ha : 0 ≤ a) (F : Mark L N → ℝ)
    (h : ∀ z b, T z = some b → F z = if b then a else 0) :
    2*a*(marked u T).card ≤
      ∑ z, value (guide ho u T) z * (F z - F (Coil.forward ho u z)) := by
  have hn : (↑(marked u T).card:ℝ) ≤ ↑(rises ho u T).card := by exact_mod_cast count ho u T
  apply le_trans (mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*a by positivity))
  apply le_of_eq
  symm
  simp only [mul_sub,sum_sub_distrib]
  rw [← Coil.sum_next ho u (fun z => value (guide ho u T) z * F z),
    ← sum_sub_distrib]
  simp only [← sub_mul,jump ho u T F h,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,mul_comm (↑(rises ho u T).card:ℝ)]

end XY.Square.Shoal
